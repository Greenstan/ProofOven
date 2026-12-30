# ProofOven Spec 17 External Soundness Audit — Gate `G-A`

- **Auditor Model:** Gemini Carbon
- **Gate:** `G-A` (End of Phase A — 5-Round Exploration & Severity Calibration)
- **Branch / Commit Audited:** `spec17-verified-reliability` at `65f8ea3` (base codebase commit `488acf9`, `oven 0.5.1`)
- **Date:** 2026-12-29
- **Independence Attestation:** Conducted strictly read-only against the codebase and CLI binary (`compiler/target/release/oven`) without reading `specs/17-verified-reliability/exploration/`, `models/`, `literature/`, `red_team/`, or any other file in `auditor/`. Every finding below was filtered against `specs/17-verified-reliability/reports/gate-G-A.md` §4 and Specs 14–16 to exclude already-known open defects unless materially broader in scope or impact (explicitly noted where applicable).

---

## 1. Summary Table & Multi-Round Convergence

### 1.1 Multi-Round Audit Convergence Curve

| Audit Round | Primary Scope & New Question Families | `CRITICAL` | `HIGH` | `MED` | `LOW` | Round Total |
|---|---|---:|---:|---:|---:|---:|
| **Round 1** | Broad & deep 14-crate + Lean 4 kernel sweep (V3 bridges Slices 1–4, `CoreV3Correct` branching, `TreeForking`/`Agm`/`PRHL`, `BoundExpr::check_le`, `estimator.rs` numerators & DDH/BDH, `mq.rs`, `cvp_exact`, `proto_falsify`, `zk_detectors` `if`/`else`, `freshness.rs` `OnHandler`, `adequacy.rs`, `std.linalg`, `stub`, `AdaptorSig`) | 9 | 11 | 1 | 0 | 21 |
| **Round 2** | Deep V3 kernel/bridge linearity & argument binding (`K.encaps` / `D.encrypt`), `CoreV3Correct` cross-width `Bits(n)` vs runtime `Byte`/`Bytes` semantics, Stage 3 circular/non-lemma/unrelated-lemma citation smuggling, Pratt parser precedence/associativity (`0C`), and RFC/FIPS stdlib KATs & `GF(2^n)` polynomial folding | 3 | 1 | 0 | 0 | 4 |
| **Round 3** | Convergence sweep across `proofoven-solver` (`sat`/`lrat`/`bv`/`qf_ff`/`uf_lia` — `0C`), non-SSA variable reassignment in both ZK circuit verifiers (`bake.rs` AC4 + `zk_detectors.rs`), `keyspace.rs` / `assumption_resolve.rs` key-entropy accounting, `sd.rs` BJMM vs Stern ISD monotonicity, and CLI verdict contracts | 2 | 1 | 0 | 0 | 3 |
| **Round 4** | CLI `estimate --scheme` prefix-wildcard & `estimate_symmetric` fail-open catalog lookup (`ES-08` residual gap), `freshness.rs` / `flow.rs` / `BRK-25` One-Time-Mask vs RFC 8446 §5.3 AEAD per-record nonce schedule & dead-branch `SC-04` deterministic-encryption bypass, and `CHK-07` `try_values_equal` `None` (`Value::Unit`) crash on authenticated/CCA2 decryption wrappers | 2 | 1 | 0 | 0 | 3 |
| **Round 5** | Full-convergence verification sweep across residual Lean 4 modules (`Measure.lean`, `Quantum.lean`, `CostExpr.lean`, `Cert.lean`, `Indiff.lean`, `EcosystemBridges.lean`), `proofoven-certcheck` (`rat.rs`, `lrat.rs`, `core_v3_{mac,sim,hybrid}.rs`), `bundled.rs` (`CaDiCaL`/`HiGHS`/FBBT), `lll`/`bkz`/`hnp`/`dlog`/`boneh_durfee`/`rsa_audit`/`structure.rs`, `engine.rs`, and live `BLS12_381`/`P384`/`RSA_OAEP`/`RSA_PSS`/`Paillier`/`GF(2^64)`/`Matrix(Z(p))` differential batteries | 0 | 0 | 0 | 0 | 0 |
| **Round 6** | Creative cross-feature exhaustion check (`sqrt(c * Adv)` / `by forking` root-loss & theorem-wide `has_forking` poisoning, `CoreV3Correct` `Exhaustive`-first Rust↔Lean `whnf` heartbeat divergence on 1-byte ciphers, `AES_CTR` $2^{128}$-wrap / `AES_CFB` / `AES_OFB` / RFC 4231 `HMAC_SHA256`, `GoldwasserMicali` / `LatticeTLP`, and `ABE` collusion / `BroadcastEnc` revocation / `PuncturedPRF` / `TraitorTracing` / `PathORAM` batteries) | 1 | 1 | 0 | 0 | 2 |
| **Round 7** | Literature-guided e-graph & Picus/Circomspect ZK pitfall sweep (`CryptoAnalysis::merge_data` domain erasure + De Bruijn `alpha_normalize` `$t$`-suffix leak + `Z(q)`/`Z_q`/`ZMod(q)` dialect split-brain falsely burning valid zero-TVD `by egg` OTP proofs, `UnderConstrainedCircuitDetector` incidence-blind `non_range_eq_count < num_private` falsely burning 2-to-1 Poseidon2 note commitments while missing public-padded bilinear witness malleability, and `CoreV3Hybrid` negative-term bound cancellation check) | 1 | 1 | 0 | 0 | 2 |
| **Round 8** | `lattice-estimator` & Project Wycheproof pitfall sweep (custom `LWE(...)` / `refine estimators:` silently discarding sample count `m` and binary/ternary `secret_sigma` on `< 116.5 b` FHE parameters, notion-blind symmetric/hash catalog scoring certifying `CR(HMAC_SHA256)` at `128.0 b` quantum while falsely burning 256-bit keyed `PRF(BLAKE3)` and `OWF(SHA256)` at `85.0 b`, and `ElGamal` missing identity-PK & Ristretto255 prime-subgroup validation vs `BLS12_381.verify` clean `0_G2` rejection) | 1 | 2 | 0 | 0 | 3 |
| **Consolidated Total** | **All Core Subsystems Audited Across 8 Rounds (`9C → 3C → 2C → 2C → 0C → 1C → 1C → 1C`)** | **19** | **18** | **1** | **0** | **38** |

### 1.2 Master Findings Table

| ID | Class(es) | Severity | One-Line Description | Status |
|---|---|---|---|---|
| `AUD-KRN-01` | `SOUND-FP`, `SOUND-FN`, `TYPE-ERASURE` | `CRITICAL` | V3 semantic certificate bridges (Slices 1, 2, 4) ignore call-site named arguments and `@roles(...)`, certifying key-encrypting MACs, IND-CPA-broken PKEs, and secret-leaking Hybrid PKEs via live Lean 4 (`✓ BAKED`) while falsely rejecting honest named/`@roles` implementations | `confirmed` |
| `AUD-KRN-02` | `SOUND-FP`, `TYPE-ERASURE` | `CRITICAL` | Slice 2 `CoreV3Mac` falls back to `keygen()`'s key bit-width when `tag()` returns a non-`Bits(n)` type (`Z_2`, `Byte`, `Bool`, `Z(q)`), certifying a 1-bit forgeable MAC at 124-bit classical security (`✓ BAKED`, `Dual-Certified: Rust + Lean 4`) | `confirmed` |
| `AUD-KRN-03` | `SOUND-FP`, `INCOMPLETE-SILENT` | `CRITICAL` | Slice 2 `CoreV3Mac` never lowers `reduction R_Mac` and treats any syntactic `not (_ in _)` (e.g. `return not (0 in {})`) as a valid EUF-CMA freshness guard, certifying an empty/broken reduction via live Lean 4 (`✓ BAKED`) | `confirmed` |
| `AUD-KRN-04` | `SOUND-FP` | `CRITICAL` | Slice 3 `CoreV3Sim` stores protocol assignments in a flat `all_assigns` map that overwrites earlier rounds, certifying a protocol that transmits raw unmasked plaintext `ct = msg` over the network as `TVD = 0` (`✓ BAKED`, `∞ (IT) b`) when `ct` is reassigned after `SendArrow` | `confirmed` |
| `AUD-KRN-05` | `SOUND-FP`, `INCOMPLETE-SILENT` | `CRITICAL` | *(Materially broader than §4.5)* Slice 1 `CoreV3` omits `decrypt` from AST lowering, `core_blake3`, L3 `scheme_correct`, and `verify-cert --source`, certifying non-decrypting ElGamal (`✓ BAKED`, `Gaps: none`) and accepting an honest ElGamal V3 certificate against a broken-`decrypt` source file | `confirmed` |
| `AUD-KRN-06` | `SOUND-FP` | `CRITICAL` | L3 `CoreV3Correct` discards `pre_t`/`pre_e` precondition accumulators across `Stmt::If` branches, proving unconditional round-trip correctness in live Lean 4 (`✓ proved`) for a `SymEnc` scheme whose `decrypt` aborts on 100% of inputs at runtime | `confirmed` |
| `AUD-KRN-07` | `SOUND-FP` | `HIGH` | `TreeForking.lean` accepts impossible `branching = challengeSize + 1` (violating Pigeonhole Principle with vacuous `exactTreeError = 1`), omits the random-oracle query factor `(Q + 1)` from Fiat–Shamir tree-forking (AFK22), and allows `accProb > 1` in `bellare_neven_forking_rat` | `(read-only)` |
| `AUD-KRN-08` | `SOUND-FP` | `HIGH` | `Agm.lean` (`bls_multisig_agm_sound`) claims zero rogue-key cancellation gap for plain aggregate `pk_agg = pk_honest * pk*`, which is broken in the AGM by `pk* = g * pk_honest^-1` (`coeffs = [1, -1]`; Boneh–Drijvers–Neven EUROCRYPT 2018) | `(read-only)` |
| `AUD-KRN-09` | `SOUND-FP`, `INCOMPLETE-SILENT` | `HIGH` | `PRHL.lean` (`prhl_identical_until_bad`) omits equal-mass/losslessness over sub-distributions (`FinSPMF`), and `CoreV3Hybrid.lean` omits `len(m_0) == len(m_1)` equal-length checks and length-parameterized `DemScheme.idealCipher` | `(read-only)` |
| `AUD-KRN-10` | `SOUND-FP`, `INCOMPLETE-SILENT` | `CRITICAL` | Slice 4 `CoreV3Hybrid` ignores `K.encaps(...)` arguments and allows multiple `K.encaps`/`D.encrypt` calls, certifying plaintext-leaking `K.encaps(m)` and Two-Time reuse of a One-Time `OT_IND(D)` DEM key `ss` (dropping `c_kem`) in live Lean 4 (`✓ BAKED`, `128 bits classical`) | `confirmed` |
| `AUD-KRN-11` | `SOUND-FP`, `TYPE-ERASURE` | `CRITICAL` | L3 `CoreV3Correct` erases `Bits(n)` widths to `Nat(2^n)` / `AnyNat` and ignores `ct_domain`, dual-certifying in live Lean 4 (`✓ ACCEPTED`, `XorScalar`) cross-width `Bits(128) xor Bits(8)`/`Bits(16)` schemes that crash on 100% of runtime inputs | `confirmed` |
| `AUD-KRN-12` | `SOUND-FN`, `ROBUSTNESS` | `HIGH` | L3 `CoreV3Correct` (`infer_proof_method`) prioritizes `CorrectProof::Exhaustive` (`<= 100,000` pairs) ahead of symbolic `XorScalar`/`AddModScalar`, causing Rust↔Lean 4 divergence and a deterministic ~28s Lean 4 `whnf` 200k-heartbeat timeout (`sorryAx`, `◔ UNDERBAKED`) on every hand-written 1-byte `(Bits(8), Bits(8))`/`(Byte, Byte)` cipher | `confirmed` |
| `AUD-PRV-01` | `SOUND-FP` | `CRITICAL` | `BoundExpr::check_le` fails to consume matched claimed terms and uses set-inclusion without multiplicity in `numer_dominated_by`, accepting `3 * Adv(DDH(G)) <= Adv(DDH(G))` in Stage 3 and `16 * q_H^2 / 2^lambda <= (q_H + 1)^2 / 2^lambda` across both Stage 3 and `proofoven-certcheck` | `confirmed` |
| `AUD-PRV-02` | `SOUND-FP`, `FAIL-OPEN` | `CRITICAL` | Stage 3 `known_decls` accepts non-lemmas (`protocol`, `game`, `module`, `scheme`) and circular self-citations (`theorem T ... by egg(T)`) while discarding `lemma` claim endpoints, certifying a plaintext-leaking protocol (`P1 -> P2: declassify(secret)`) as `◌ PROOFED` (`Provable: ∞ (IT) b`, `0` admits) | `confirmed` |
| `AUD-PRV-03` | `SOUND-FP`, `SOUND-FN` | `CRITICAL` | `parse_bound_ast` leaves coefficients un-square-rooted inside `sqrt(c * Adv(X))` (`L3` `check_bound 1048576 * sqrt(Adv) <= sqrt(1048576 * Adv)` bakes to `◌ PROOFED`, `exit 0`; `sqrt(q_H * Adv)` double-charges `log2(q_H)`), `"forking"` accepts linear `loss: Adv(...)` without `sqrt` (`128.0 b ✓ OK` via lemma), and theorem-wide `has_forking` halves unrelated linear `PRF(AES128)` bounds (`128 b -> 64 b`) | `confirmed` |
| `AUD-PRV-04` | `SOUND-FN`, `TYPE-ERASURE` | `CRITICAL` | `CryptoAnalysis::merge_data` erases `BitVec(n)` domains on identity rewrites (`m xor 0 -> m`), `alpha_normalize` leaks `$t$` type tags onto De Bruijn binders, and `Z(q)`/`Z_q`/`ZMod(q)` split-brain makes modular OTP unprovable, falsely burning valid zero-TVD `level L3` `by egg` game identities (`🔥 BURNT [E_PROVER_REWRITE_FAIL]`, `exit 5`) | `confirmed` |
| `AUD-EST-01` | `SOUND-FP`, `FAIL-OPEN` | `CRITICAL` | `estimator.rs` (`split_base_pow` / `eval_numer_expr`) truncates multi-factor statistical numerators at the rightmost `^`, rating a 0-bit broken bound `(q_H^2 * delta * UNBOUND_GHOST_VAR) / 2^lambda` (true advantage `>= 4`) at `98.0 b ✓ OK` and dropping undefined symbols | `confirmed` |
| `AUD-EST-02` | `SOUND-FP` | `CRITICAL` | `estimator.rs` treats 2048-bit finite-field `DDH(2048)` as a 2048-bit generic prime-order group (`1024.0 b` Pollard-rho instead of `110.1 b` GNFS, +914 bits) and certifies bilinear `BDH(Curve.P256)` at `128.0 b ✓ OK` on non-pairing NIST curves | `confirmed` |
| `AUD-EST-03` | `SOUND-FP` | `HIGH` | `proofoven-estimators/src/mq.rs` penalizes free variables in underdetermined ($m < n$) Multivariate Quadratic systems instead of fixing $n - m$ variables for free (Kipnis–Patarin–Goubin 1999 / Thomae–Wolf 2012), inflating security estimates by hundreds of bits | `(read-only)` |
| `AUD-EST-04` | `SOUND-FP`, `TYPE-ERASURE` | `CRITICAL` | `keyspace.rs` & `assumption_resolve.rs` rate 0-bit self-XOR keys (`k xor k`), 8-bit sliced keys (`concat(k[0..1], 0:120)`), 8-bit repeated-byte keys (`concat(b, ..., b)`), and 8-bit-`sk` PKE `(pk: Bits(248), sk: Bits(8))` tuples at `128.0 b ✓ OK` (+120 to +128 bits inflation) | `confirmed` |
| `AUD-EST-05` | `SOUND-FP` | `HIGH` | `proofoven-estimators/src/sd.rs` (`bjmm_attack`) violates algorithmic monotonicity (`BJMM > Stern` by `+12.6 b` classical / `+18.2 b` quantum on `hqc-128`, even exceeding Prange 1962 quantumly by `+13.2 b`) due to asymmetric `log2(n)` overhead and unsplit base lists | `confirmed` |
| `AUD-EST-06` | `SOUND-FP`, `NAME-BASED`, `FAIL-OPEN` | `CRITICAL` | *(Incomplete Spec 16 `ES-08` fix)* `oven estimate --scheme` matches prefixes `aes*`/`sha*`/`chacha*`/`ascon*`/`present*` and falls back to `GenericSymmetric/Grover` (`128.0 b ✓ MEETS TARGET`, `exit 0`), certifying broken `sha-0` ($2^{33.6}$ collisions), 80-bit `present-80`, and 112-bit `sha224`/`sha3-224` as 128-bit secure | `confirmed` |
| `AUD-EST-07` | `SOUND-FP`, `INCOMPLETE-SILENT` | `CRITICAL` | `eval_estimator_directive` and `estimate_lwe_params_core_svp` silently discard sample count `m` and binary/ternary `secret_sigma` (`secret_sigma = 0.5`) in `LWE(...)`, disabling Bai–Galbraith rebalancing and certifying `< 116.5 b` binary-secret FHE parameters at `132.3 b ✓ OK` (`exit 0`) | `confirmed` |
| `AUD-EST-08` | `SOUND-FP`, `SOUND-FN` | `HIGH` | Notion-blind symmetric/hash catalog scoring (`estimate_catalogued_symmetric`) certifies `CR(HMAC_SHA256)` at `128.0 b ✓ OK` quantum security (`exit 0`, exceeding the $256/3 \approx 85.3\text{ b}$ BHT collision bound) while falsely burning 256-bit keyed `PRF(BLAKE3)` and preimage `OWF(SHA256)` at `85.0 b ⚠ BURNT (WEAK)` (`exit 4`) | `confirmed` |
| `AUD-LAT-01` | `SOUND-FN`, `INCOMPLETE-SILENT` | `HIGH` | `Lattice.cvp_exact` and `Lattice.cvp` normalize GSO norms by total `norm_sq(t - babai)` including components orthogonal to $\text{span}(L)$ ($m < d$), underflowing `rel_norm_sq <= 1e-300` and silently returning the wrong closest vector with zero warnings | `confirmed` |
| `AUD-CA-01` | `SOUND-FP`, `SOUND-FN` | `HIGH` | Stage 2 cipher falsifier (`proto_falsify.rs`) attacks internal non-cipher helper functions inside `scheme` blocks (`cand.method_role() == None` -> false `🔥 BURNT [BRK-21]`/`[BRK-ECB]` on AES schemes) while skipping all 3+-parameter nonce-based `encrypt(key, nonce, pt)` ciphers (1-bit-key `SymEnc` -> `NO WITNESS`) | `confirmed` |
| `AUD-CA-02` | `SOUND-FP`, `HARDCODED` | `HIGH` | `UnderConstrainedCircuitDetector` (`zk_detectors.rs`) unconditionally flattens mutually exclusive `if`/`else` branches into conjunctive linear equations over `F_65537`, emitting false re-executed `E_ZK_OVERCONSTRAINED_INCONSISTENT` (`0 == 10 mod 65537`) on satisfiable selector circuits | `confirmed` |
| `AUD-CA-03` | `SOUND-FP`, `SOUND-FN` | `CRITICAL` | Non-SSA variable reassignment (`acc = wit_w1; acc = acc + wit_w2` / `x = x + 1`) causes algebraic self-cancellation (`acc - (acc + wit_w2) = -wit_w2 = 0`) in `bake.rs` AC4 and cycle overwrite in `zk_detectors.rs`, certifying 65,537-collision split circuits as `✓ unique witness` (`exit 0`) while burning valid circuits as `OVER-CONSTRAINED UNSAT` (`exit 5`) | `confirmed` |
| `AUD-CA-04` | `SOUND-FP`, `SOUND-FN` | `HIGH` | `UnderConstrainedCircuitDetector` incidence-blind equation-count heuristic (`non_range_eq_count < num_private`) falsely burns valid 2-to-1 `commitment == Poseidon2(secret, nullifier)` ZK note commitments (`exit 5`) while missing 65,536-witness bilinear `wit_x * wit_y == pub_prod` circuits padded with a public-only check across both `attack` and `bake` (`exit 0`) | `confirmed` |
| `AUD-IR-01` | `SOUND-FN` | `HIGH` | Interprocedural freshness checker (`freshness.rs`) discards `henv` after `ProtoStmt::OnHandler` and `GamePatch::OnHandler` at `loop_depth = 0` (and skips `TopDecl::Stmt`), missing Two-Time-Pad and AEAD nonce reuse across oracle queries in `oven check` and `oven attack` | `confirmed` |
| `AUD-IR-02` | `SOUND-FP`, `FAIL-OPEN` | `HIGH` | Adequacy Gate 4 (`adequacy.rs` `assump_matches`) strips assumption arguments (`assuming PRF(AES256)` silently authorizes `by reduce PRF(DES)`), and `protocol_check.rs` (`is_precondition_expr`) skips unknown-assumption checks on compound `requires FakeAssump(G) and 1 == 1` clauses | `confirmed` |
| `AUD-IR-03` | `SOUND-FN`, `SOUND-FP` | `CRITICAL` | `freshness.rs`, `flow.rs`, and `BRK-25` treat every `xor`/`xor_bytes`/`+`/`-` on a `<-$` sample as Vernam OTP encryption (`OneTimeMask`), falsely burning RFC 8446 §5.3 / SP 800-38D §8.2.1 per-record AEAD nonce derivation (`🔥 BURNT`, `exit 5`) across `check`/`attack`/`bake`, while `flow.rs` dead-branch `Stmt::If` union bypasses `SC-04` (`W_SCHEME_DETERMINISTIC_ENCRYPT`) | `confirmed` |
| `AUD-EVAL-01` | `TYPE-ERASURE`, `SOUND-FN`, `INCOMPLETE-SILENT` | `HIGH` | `std.linalg.{inv, rref, mat_mul}` erase `Matrix(GF(2^n), ...)` and `Matrix(Z(p), ...)` domains via `read_matrix_big` (inverting singular `GF(2^8)` matrices modulo the 254-bit BN254 prime) and silently drop named arguments (`p = 17`, `dst = ...`) across `math.rs`/`crypto.rs` | `confirmed` |
| `AUD-EVAL-02` | `TYPE-ERASURE`, `SOUND-FN` | `HIGH` | Runtime `stub` evaluator (`RO:<key>`) ignores non-`Bits(n)` return types (`Byte`, `Bool`, `Int`, `Z_q`) and `>32`-byte widths, always returning `<=32`-byte `Value::Bytes` and falsely burning valid schemes (`E_SCHEME_ROUNDTRIP_FAILED`) | `confirmed` |
| `AUD-EVAL-03` | `SOUND-FP` | `MED` | `AdaptorSig.extract(pre_sig, sig)` discards adaptor statement `T` and nonce points `(R, R_sig)`, returning bogus scalars from unrelated signatures instead of failing | `confirmed` |
| `AUD-EVAL-04` | `TYPE-ERASURE`, `INCOMPLETE-SILENT` | `HIGH` | `GF(2^n, poly)` silently accepts wrong-degree ($< n$) polynomials (`GF(2^4, X + 1)` invents implied $X^4$), while parser-only `fold_gf2_poly` caps exponents at `0..=63` (`GF(2^64, x^64 + ...)` fails `E_NAME_UNDEFINED`) and diverges from `std.math.GF` | `confirmed` |
| `AUD-EVAL-05` | `SOUND-FN` | `HIGH` | *(Incomplete `CHK-07` fix)* `try_values_equal` (`stdlib/mod.rs`) omits cross-type `Value::Unit` inequality arms (`Ok(false)`), causing `pt != None` / `pt == None` to crash on every non-`None` return from `Ascon.decrypt`/`RSA_OAEP.decrypt`/`ABE.decrypt` and falsely burning honest AEAD wrappers in `oven bake` (`🔥 BURNT [E_SCHEME_ROUNDTRIP_FAILED]`) | `confirmed` |
| `AUD-EVAL-06` | `STDLIB-KAT`, `SOUND-FP` | `HIGH` | `ElGamal.encrypt` and `ElGamal.decrypt` omit identity-key rejection (`pk != O`) and curve/prime-subgroup validation (`is_on_curve`), allowing `sk = 0` passive plaintext recovery on `P256.identity()`/`Ristretto255.identity()` and 1-query Lim–Lee small-subgroup `sk mod 2` key-recovery oracles on Ristretto255 | `confirmed` |


### 1.3 Consolidated Subsystem Breakdown & Architectural Root-Cause Synthesis

| Subsystem | Findings (`AUD-*`) | `CRITICAL` | `HIGH` | `MED` | `LOW` | Total |
|---|---|---:|---:|---:|---:|---:|
| **Certified Kernel & V3 Bridges** (`lean/`, `proofoven-lean-bridge`, `proofoven-certcheck`) | `AUD-KRN-01` .. `AUD-KRN-12` | 8 | 4 | 0 | 0 | 12 |
| **Stage 3 Game-Hop Prover, E-Graph & Bound Algebra** (`proofoven-prover`, `proofoven-rewrite`) | `AUD-PRV-01` .. `AUD-PRV-04` | 4 | 0 | 0 | 0 | 4 |
| **Bit-Security Estimators & Keyspace Accounting** (`estimator.rs`, `keyspace.rs`, `proofoven-estimators`, `estimate.rs`) | `AUD-EST-01` .. `AUD-EST-08` | 5 | 3 | 0 | 0 | 8 |
| **Lattice Algorithms** (`proofoven-lattice/src/enum_svp.rs`) | `AUD-LAT-01` | 0 | 1 | 0 | 0 | 1 |
| **Cryptanalysis & ZK Circuit Verifiers** (`proofoven-cryptanalysis`, `bake.rs` AC4) | `AUD-CA-01` .. `AUD-CA-04` | 1 | 3 | 0 | 0 | 4 |
| **Static IR, Freshness/Flow & Adequacy** (`proofoven-ir/src/{freshness, flow, adequacy, protocol_check}.rs`) | `AUD-IR-01` .. `AUD-IR-03` | 1 | 2 | 0 | 0 | 3 |
| **Runtime Evaluator & Cryptographic Stdlib** (`proofoven-eval`, `proofoven-syntax`) | `AUD-EVAL-01` .. `AUD-EVAL-06` | 0 | 5 | 1 | 0 | 6 |
| **Total** | **38 Independent Findings (`34 confirmed`, `4 (read-only)`)** | **19** | **18** | **1** | **0** | **38** |

Across all eight audit rounds, 36 of the 38 findings trace to **four structural root causes** that should be remediated holistically rather than via per-symptom patches:

1. **Syntax-Directed Positional & Non-Linear AST Lowering in Certified V3 Bridges & Game Lowering** (`AUD-KRN-01`, `AUD-KRN-02`, `AUD-KRN-03`, `AUD-KRN-05`, `AUD-KRN-06`, `AUD-KRN-10`, `AUD-KRN-11`, `AUD-KRN-12`, `AUD-PRV-04`): Slices 1–4, `CoreV3Correct`, and `game_lower` lower surface ASTs directly instead of canonicalized `TypedIr`, ignoring call-site named arguments (`key = ..., pt = ...`), `@roles(...)` parameter bindings, `decrypt` methods (omitted from both lowering and `core_blake3`), `Stmt::If` path preconditions (`pre_t`/`pre_e`), `K.encaps`/`D.encrypt` call linearity, `reduction` bodies, exact `Bits(n)` widths, symbolic-before-exhaustive proof selection (`CORRECT_MAX_EXHAUSTIVE = 100_000` exceeding Lean 4's `whnf` heartbeat budget on 1-byte ciphers), and canonical `Z(q)` / `Z_q` ring types (`game_lower` only recognizing `ZMod(q)` while the runtime evaluator only defines `Z(q)`).
2. **Non-SSA Mutable Variable Overwrite & E-Class Semilattice Erasure Across Verifiers** (`AUD-KRN-04`, `AUD-KRN-10`, `AUD-PRV-04`, `AUD-CA-03`): Storing sequential variable reassignments in flat identifier-keyed maps or raw constraint symbols without SSA versioning allows later assignments to overwrite earlier protocol messages (`ct = msg` erased in `CoreV3Sim`), overwrite repeated KEM/DEM bindings (`CoreV3Hybrid`), and algebraically self-cancel linear constraints (`acc - (acc + wit_w2) = -wit_w2 = 0` in `bake.rs` AC4 and cycle overwrite in `zk_detectors.rs`); similarly, intersecting `Some(DomainType)` with `None` in `CryptoAnalysis::merge_data` permanently destroys e-class bit-width metadata on identity rewrites (`m xor 0 -> m`) while `alpha_normalize` leaks incidental `$t$` variable tags onto De Bruijn binders.
3. **Unconsumed Multiplicity, Root-Loss/Forking Algebra, Unchecked Citations & Notion/Parameter-Blind Estimator Lookups** (`AUD-PRV-01`, `AUD-PRV-02`, `AUD-PRV-03`, `AUD-EST-01`, `AUD-EST-02`, `AUD-EST-03`, `AUD-EST-04`, `AUD-EST-05`, `AUD-EST-06`, `AUD-EST-07`, `AUD-EST-08`, `AUD-IR-02`): Stage 3 `BoundExpr::check_le` checks term domination without consuming matched terms (`3 * Adv <= Adv`, `16 * q_H^2 <= (q_H + 1)^2`), `parse_bound_ast` leaves coefficients un-square-rooted inside `sqrt(c * Adv)` while `"forking"` accepts linear `loss: Adv(...)` and theorem-wide `has_forking` halves unrelated linear assumptions, `known_decls` accepts non-lemmas and circular self-citations while discarding `lemma` claim endpoints, Adequacy Gate 4 strips assumption arguments (`PRF(AES256)` matching `PRF(DES)`), `keyspace.rs` inflates 0-bit/8-bit derived keys and `(pk, sk)` tuples to 128 bits, and `estimator.rs` / `estimate.rs` drop custom LWE `m` and `secret_sigma` parameters (overestimating binary-secret FHE by `+16 b`), collapse `CR` vs `OWF`/`PRF` hash/MAC notions to a single bit pair (`CR(HMAC_SHA256)` rated `128 b` quantum while `PRF(BLAKE3)`/`OWF(SHA256)` burn at `85 b`), and fail open on multi-factor `^` numerators, finite-field `DDH(2048)` / non-pairing `BDH(P256)`, and prefix-matched uncatalogued names (`sha-0`, `present-80`, `sha224`).
4. **Type/Domain Erasure, Incidence/Role-Blind Dataflow & Missing Curve/Kernel Preconditions** (`AUD-KRN-07`, `AUD-KRN-08`, `AUD-KRN-09`, `AUD-LAT-01`, `AUD-CA-01`, `AUD-CA-02`, `AUD-CA-04`, `AUD-IR-01`, `AUD-IR-03`, `AUD-EVAL-01`, `AUD-EVAL-02`, `AUD-EVAL-03`, `AUD-EVAL-04`, `AUD-EVAL-05`, `AUD-EVAL-06`): Dropping algebraic/width/optionality/subgroup domains across boundaries (`ElGamal.encrypt`/`decrypt` accepting `identity()` and order-2 Ristretto255 torsion points without `is_on_curve`, `Matrix(GF(2^8))` / `Matrix(Z(p))` coerced to BN254 in `std.linalg`, `GF(2^n, poly)` inventing implied $X^n$ terms, `stub` returning `Bytes` for `Byte`/`Bool`/`Int`, `try_values_equal` crashing on `Bytes != None`, `cvp_exact` normalizing by orthogonal norm components), counting ZK equations without variable-incidence or dual-witness checks (`ValidNoteCommit` burned while public-padded `wit_x * wit_y == pub_prod` passes), conflating public RFC 8446 §5.3 AEAD per-record nonce XOR/addition with Vernam OTP encryption (`OneTimeMask`) while dropping `OnHandler` freshness state and unioning dead `if false` randomness branches, flattening mutually exclusive `if`/`else` ZK branches conjunctively, and omitting domain preconditions in Lean (`branching <= challengeSize` & `(Q+1)` in `TreeForking.lean`, rogue-key `1 + a_i != 0` in `Agm.lean`, equal-mass `FinSPMF` in `PRHL.lean`).

---

## 2. Detailed Findings

### `AUD-KRN-01` — V3 Semantic Certificate Bridges Ignore Call-Site Named Arguments and `@roles(...)` Across Slices 1, 2, and 4

- **Class(es):** `SOUND-FP`, `SOUND-FN`, `TYPE-ERASURE`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `✓ BAKED`)
- **Location:**
  - Slice 2: `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:497-513` and `:843-863`
  - Slice 4: `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:2006-2011` and `:2022-2030`
  - Slice 1: `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:780-795` and `:953-965`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:497-512
  if is_prf_callee && args.len() == 2 {
      let k_arg = lower_mac_expr_ast(
          &args[0].value.node,
          key_param,
          msg_param,
          tag_param,
          locals,
      );
      let m_arg = lower_mac_expr_ast(
          &args[1].value.node,
          key_param,
          msg_param,
          tag_param,
          locals,
      );
      MacExpr::PrfEval(Box::new(k_arg), Box::new(m_arg))
  ```
- **Observed vs. Expected:**
  - **Expected:** ProofOven's Step 8b stdlib API (`compiler/crates/proofoven-ir/src/stdlib_api.rs:45-50`) *mandates* named arguments on `AES128.encrypt(key = ..., pt = ...)` (`ArgOrderMode::AmbiguousPositional`) and resolves `CallArg.name` regardless of call-site order; similarly, `compiler/crates/proofoven-ir/src/schemes.rs` supports `@roles(msg = "m", pk = "pk")` to map scheme method parameters by cryptographic role rather than positional index. Under Bellare–Kiliany–Rogaway PRF-to-MAC security (CRYPTO 1994) and Cramer–Shoup KEM/DEM hybrid PKE security (CRYPTO 2003), swapping `key` and `pt` in `AES128.encrypt(pt = k, key = m)` or `D.encrypt(pt = ss, key = m)` encrypts the **secret key** under the **adversary-chosen message**, yielding a 1-query total key-recovery attack (`k = AES128.decrypt(key = m, ct = tag)`, advantage `1.0`). Similarly, swapping `pk` and `m` in ElGamal `encrypt` (`(g^r, pk * m^r)`) yields deterministic `c_2 = pk * 1_G^r = pk` whenever `m_0 = 1_G`, breaking IND-CPA in 0 queries with advantage `1 - 1/|G|`.
  - **Observed:** All three V3 bridges ignore `args[i].name` and `@roles(...)`, binding `args[0]` to `key`/`pk` and `args[1]` to `msg`/`pt` purely by syntactic slice index:
    1. In Slice 2, `AES128.encrypt(pt = k, key = m)` places `pt = k` at `args[0]` and `key = m` at `args[1]`, so `lower_mac_expr_ast` lowers this key-leaking call to `MacExpr::PrfEval(KeyVar, MsgArg)` and certifies it as **`✓ BAKED` (`Dual-Certified (Rust + Lean 4)`, `124 bits classical`, `exit 0`)**, while **falsely rejecting** the honest `AES128.encrypt(pt = m, key = k)` as `◔ UNDERBAKED` (`Tag oracle leaks secret key 'key' outside 'prfEval(key, msg)'`).
    2. In Slice 1, `@roles(msg = "m", pk = "pk")` on `encrypt(m: G.Elem, pk: G.Elem)` with broken body `(G.g ^ r, pk * m ^ r)` bakes to **`✓ BAKED` (`Dual-Certified (Rust + Lean 4)`, `128 bits classical`)**, while the honest body `(G.g ^ r, m * pk ^ r)` is **falsely rejected** (`◔ UNDERBAKED`).
    3. In Slice 4, `D.encrypt(pt = ss, key = m)` (encrypting the KEM shared secret `ss` under plaintext `m`) bakes to **`✓ BAKED` (`Dual-Certified (Rust + Lean 4)`, `128 bits classical`)**.
- **Reproduction (Slice 2 Key-Encrypting MAC):**
  ```oven
  level L3
  import std.notions.EUF_CMA
  import std.assump.PRF

  module SwappedArgMacDemo(secparam lambda = 128):
    stub F: (Bits(128), Bits(128)) -> Bits(128)

    scheme KeyEncryptingMac is MAC:
      keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      tag(k: Bits(128), m: Bits(128)) -> Bits(128):
        return AES128.encrypt(pt=k, key=m)
      verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
        return t == AES128.encrypt(pt=k, key=m)

    reduction R_Mac(A) for PRF(F):
      distinguish(f):
        Q = {}
        m_q <- A.query()
        Q = Q union {m_q}
        t_q = f(m_q)
        (m, t) <- A.forge(t_q)
        return t == f(m) and not (m in Q)

    theorem swapped_mac_euf_cma
      assuming PRF(F)
      threat chosen-message adversary (PPT)
      claim: KeyEncryptingMac is EUF_CMA
      bound: Adv(PRF(F)) + q_V / 2^128
    proof:
      by reduce PRF(F) using R_Mac
      by bad_event(forge_guess) | loss: q_V / 2^128

    refine swapped_mac_euf_cma:
      profile: q_T = 16, q_V = 16
      target: classical 124 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn01_mac_repro.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Bake [✓ BAKED [712ms]] ==
      • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (axioms: [Quot.sound, propext])
      Proved        : ∀A. Adv_EUF_CMA(KeyEncryptingMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
      Concrete bits : 124 bits classical
    ```
- **Control (1-delta: honest `AES128.encrypt(pt=m, key=k)`):**
  - Replace `AES128.encrypt(pt=k, key=m)` with `AES128.encrypt(pt=m, key=k)` in `tag` and `verify`.
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn01_mac_ctl.oven`
  - **Output (`exit 3` — false negative on honest MAC):**
    ```text
    == ProofOven Bake [◔ UNDERBAKED [268ms]] ==
    [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `honest_mac_euf_cma`: Tag oracle leaks secret key `key` outside `prfEval(key, msg)`; counterexample: finite T=16 EUF-CMA counterexample (MultiVerifyGuessForger): 256/256 forgery wins (1.0000)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:688, 726-730, 780-795, 953-965`
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:497-513, 843-863, 1351-1356, 2006-2011, 2022-2030`
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:658-702`
- **General Fix:** Normalize every call site against its resolved callee signature (`StdlibArgOrderSpec` for stdlib calls and `FnSig`/functor parameter metadata for user/functor calls) *before* V3 lowering, and resolve scheme method parameters via `TypedIr.schemes` (`SchemeInfo` inferred/explicit `@roles`) rather than assuming `params[0]` is `key`/`pk` and `params[1]` is `msg`/`pt`. Fail closed (`WrongMacOp`/`WrongHybridOp`/lowering error) whenever an unresolved callee receives named arguments.

---

### `AUD-KRN-02` — Slice 2 `CoreV3Mac` Steals `keygen()`'s Key Width When `tag()` Returns a Non-`Bits(n)` Type (`tag -> Z_2` 1-Bit MAC Certified at `124 bits`)

- **Class(es):** `SOUND-FP`, `TYPE-ERASURE`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `✓ BAKED`)
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:527-535` and `:843-853`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:843-853
  let (tag_expr, tag_bits) = match tag_fn {
      Some((params, ret, body)) => {
          let k_name = params.first().map(|p| p.name.as_str()).unwrap_or("k");
          let m_name = params.get(1).map(|p| p.name.as_str()).unwrap_or("m");
          let expr = lower_mac_method_body(body, k_name, m_name, None);
          let bits = extract_bits_width(ret, &decls)
              .or_else(|| extract_bits_width(keygen_ret, &decls))
              .or_else(|| find_secparam_value(&decls, "lambda"))
              .unwrap_or(128);
          (expr, bits)
      }
  ```
- **Observed vs. Expected:**
  - **Expected:** In the PRF-to-MAC EUF-CMA theorem (Bellare–Kiliany–Rogaway 1994; Katz–Lindell *Introduction to Modern Cryptography*, 3rd ed., Theorem 4.6), `Adv_EUF_CMA(MAC, A) <= Adv_PRF(F, B) + q_V / |TagSpace|`. The guessing term depends on the **tag domain cardinality** `|TagSpace|` (e.g., `|Z_2| = 2^1`, giving forgery probability `1/2` per query and `1` in `q_V >= 2` queries), **never** on the secret key domain `|KeySpace|` (`keygen() -> Bits(128)`). If the tag return type's exact cardinality cannot be proven, V3 certificate synthesis must fail closed.
  - **Observed:** `extract_bits_width` only matches `TypeExpr::Bits(Some(...))`, returning `None` for `Z_2`, `Z(q)`, `Bool`, `Byte`, `Byte[1]`, `F(p)`, or an omitted return annotation. The `.or_else(|| extract_bits_width(keygen_ret, &decls))` fallback then substitutes `keygen()`'s **128-bit key width** as `tagLen` in `MacCertV3`, so Lean 4 (`ProofOven.Kernel.CoreV3Mac`) proves `q_V / 2^128` for a **1-bit MAC** (`tag(...) -> Z_2`) with an completely honest reduction `R_Mac`, awarding `✓ BAKED` at `124.0 b`.
- **Reproduction:**
  ```oven
  level L3
  import std.notions.EUF_CMA
  import std.assump.PRF

  module OneBitMacDemo(secparam lambda = 128):
    fn F1Bit(k: Bits(128), m: Bytes) -> Z_2:
      raw = AES128.encrypt(key = k, pt = (m || hex"00000000000000000000000000000000")[0..16])
      return raw[0] % 2

    scheme OneBitMac is MAC:
      keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      tag(k: Bits(128), m: Bytes) -> Z_2:
        return F1Bit(k, m)
      verify(k: Bits(128), m: Bytes, t: Z_2) -> Bool:
        return t == F1Bit(k, m)

    reduction R_Mac(A) for PRF(F1Bit):
      distinguish(f):
        Q = {}
        m_q <- A.query()
        Q = Q union {m_q}
        t_q = f(m_q)
        (m, t) <- A.forge(t_q)
        return t == f(m) and not (m in Q)

    theorem one_bit_mac_euf_cma
      assuming PRF(F1Bit)
      threat chosen-message adversary (PPT)
      claim: OneBitMac is EUF_CMA
      bound: Adv(PRF(F1Bit)) + q_V / 2^128
    proof:
      by reduce PRF(F1Bit) using R_Mac
      by bad_event(forge_guess) | loss: q_V / 2^128

    refine one_bit_mac_euf_cma:
      profile: q_T = 16, q_V = 16
      estimators:
        PRF(F1Bit) = Grover(128)
      target: classical 124 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn02_repro.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Bake [✓ BAKED [799ms]] ==
      Proved        : ∀A. Adv_EUF_CMA(OneBitMac, A) ≤ Adv_PRF(F1Bit)(R_Mac(A)) + 16 / 2^128
      Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Mac); .oven -> CoreV3Mac lowering (blake3:789bc3ba5b2d7de498001b11309936c1190a0864526020fbb1791e1df22b16a9)
      Concrete bits : 124 bits classical
      Provable: 124.0 b  ·  Target: 124.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: LinearStat/q_V / 2^128
    ```
- **Control (1-delta: `tag(...) -> Bits(1)` instead of `Z_2`):**
  - Replace `Z_2` with `Bits(1)` on `F1Bit`, `tag`, and `verify`.
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn02_ctl.oven`
  - **Output (`exit 3`):**
    ```text
    == ProofOven Bake [◔ UNDERBAKED [262ms]] ==
    [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `one_bit_mac_euf_cma`: claimed guessing bound 16/340282366920938463463374607431768211456 is smaller than required q_v / 2^tag_bits = 16 / 2^1; counterexample: finite T=16 EUF-CMA counterexample (MultiVerifyGuessForger): 256/256 forgery wins (1.0000)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:527-535, 847-853` (`tag_bits` falling back to `keygen_ret`, `lambda`, and literal `128`)
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:2125-2142` (Slice 4 KEM/DEM parameter defaults)
- **General Fix:** Delete the `.or_else(|| extract_bits_width(keygen_ret)).or_else(|| find_secparam_value(...)).unwrap_or(128)` fallback completely. Compute exact finite domain cardinality `|TagSpace|` from the canonicalized `tag` return `CanonType` (`Bits(n) -> 2^n`, `Bool -> 2`, `Byte -> 2^8`, `ZMod(q) -> q`, `Array(Byte, k) -> 2^(8k)`), pass exact `tagSpaceSize : Nat` (not just a power-of-two exponent) to `CoreV3Mac`, and reject certificate synthesis whenever `tag`'s return type is omitted or infinite/unbounded (`Bytes`, `Int`).

---

### `AUD-KRN-03` — Slice 2 `CoreV3Mac` Never Lowers `reduction R_Mac` and Certifies Any Vacuous `not (_ in _)` Expression (`return not (0 in {})`)

- **Class(es):** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `✓ BAKED`)
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:582-642`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:584-590
  Expr::Unary {
      op: UnaryOp::Not,
      expr: inner,
  } => matches!(
      inner.node,
      Expr::Binary { op: BinOp::In, .. }
  ) || expr_contains_fresh_msg_guard(&inner.node, fresh_vars),
  ```
- **Observed vs. Expected:**
  - **Expected:** At L3 V3 semantic certification (`Proved: ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128`), the prover claims that the *specific user-written reduction `R_Mac`* reduces EUF-CMA forgery of `PrfMac` to PRF distinguishing of `F` (simulating `A`'s tag queries via `f`, recording queried messages in `Q`, verifying `t == f(m)`, and checking `not (m in Q)`). An empty reduction `distinguish(f): return not (0 in {})` never invokes `A`, never queries `f`, and outputs `true` with probability `1` in both `PRF_Real` and `PRF_Ideal`, so `Adv_PRF(F)(R_Mac(A)) = |1 - 1| = 0`, falsifying `Adv_EUF_CMA(PrfMac, A) <= 0 + 16 / 2^128` for any PRF distinguisher embedded into a MAC forger.
  - **Observed:** `synthesize_v3_mac_for_theorem` never lowers `R_Mac` into `MacCertV3` (`MacCertV3` has no reduction AST field at all, only a boolean `checks_fresh_msg : Bool`, which actually models the EUF-CMA *experiment's* freshness predicate rather than the reduction!). Worse, `reduction_checks_fresh_msg` sets `checks_fresh_msg = true` whenever the return expression contains *any* `UnaryOp::Not` around *any* `BinOp::In` (`not (0 in {})`), certifying the vacuous reduction via live Lean 4 as `✓ BAKED`.
- **Reproduction:**
  ```oven
  level L3
  import std.notions.EUF_CMA
  import std.assump.PRF

  module PrfMacVacuousRed(secparam lambda = 128):
    stub F: (Bits(128), Bytes) -> Bits(128)

    scheme PrfMac is MAC:
      keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      tag(k: Bits(128), m: Bytes) -> Bits(128):
        return F(k, m)
      verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
        return t == F(k, m)

    reduction R_Mac(A) for PRF(F):
      distinguish(f):
        return not (0 in {})

    theorem prf_mac_euf_cma
      assuming PRF(F)
      threat chosen-message adversary (PPT)
      claim: PrfMac is EUF_CMA
      bound: Adv(PRF(F)) + q_V / 2^128
    proof:
      by reduce PRF(F) using R_Mac
      by bad_event(forge_guess) | loss: q_V / 2^128

    refine prf_mac_euf_cma:
      profile: q_T = 16, q_V = 16
      target: classical 124 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn03_repro.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Bake [✓ BAKED [707ms]] ==
      Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
      Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Mac); .oven -> CoreV3Mac lowering (blake3:15b76bb1bbabf0189e7b7c8b962ed2178b4e4ad400d627c27294903a0f32f018)
      Concrete bits : 124 bits classical
    ```
- **Control (1-delta: `return true` instead of `return not (0 in {})`):**
  - Replace `return not (0 in {})` with `return true`.
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn03_ctl.oven`
  - **Output (`exit 3`):**
    ```text
    == ProofOven Bake [◔ UNDERBAKED [265ms]] ==
    [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `prf_mac_euf_cma`: EUF-CMA forgery check missing freshness guard `not (m in Q)` (`checks_fresh_msg = false`); counterexample: finite T=16 EUF-CMA counterexample (ReplayForger): 256/256 forgery wins (1.0000)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:582-642` (`reduction_checks_fresh_msg` / `expr_contains_fresh_msg_guard`)
  - `lean/ProofOven/Kernel/CoreV3Mac.lean:645-735` (`MacCertV3` hardcoding a canonical kernel-internal reduction instead of checking the lowered user `R_Mac` AST)
- **General Fix:** Lower `reduction R_Mac(A)` into an explicit oracle-reduction AST in `CoreV3Mac.lean` (just as Slice 1 lowers `R(A)` into `ddhRealComposed`/`ddhIdealComposed`, with both endpoints checked against the EUF-CMA real game and the ideal random-function MAC game) and include the lowered reduction in `core_blake3`.

---

### `AUD-KRN-04` — Slice 3 `CoreV3Sim` Flat `all_assigns` Map Overwrite Certifies Plaintext-Sending Protocol (`ct = msg; Sender -> Receiver: ct`) as `TVD = 0` (`✓ BAKED`, `∞ (IT) b`)

- **Class(es):** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `✓ BAKED`)
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1161-1182` and `:1340-1348`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1161-1171
  Stmt::Assign {
      pattern: Pattern::Ident(v),
      value,
      ..
  } => {
      info.party_assigns
          .entry(party.clone())
          .or_default()
          .push((v.clone(), value.node.clone()));
      info.all_assigns.insert(v.clone(), value.node.clone());
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** Under standalone/UC semi-honest simulation security (Canetti 2000; Goldreich *Foundations of Cryptography*, Vol. 2, §7.2), a corrupted `Receiver`'s real view includes the *exact value of `ct` at the program point where `Sender -> Receiver: ct` executes*. If `Sender` assigns `ct = msg` in Round 1 and transmits `Sender -> Receiver: ct`, the corrupted `Receiver` observes the raw unmasked secret `msg` directly (`TVD(Real_View, Sim_View) = 1 - 1/257 ≈ 0.9961`), regardless of whether `Sender` later reassigns local variable `ct` in Round 2.
  - **Observed:** `collect_proto_view_info` walks all rounds before lowering any `SendArrow` and inserts every assignment into a flat `BTreeMap<String, Expr>` (`info.all_assigns`), overwriting Round 1's `ct = msg` with Round 2's dead local assignment `ct = (msg + pad) % 257`. `lower_real_sim_expr` then resolves the transmitted `Expr::Ident("ct")` from `info.all_assigns` post-execution, lowering the leaked plaintext transmission as if `(msg + pad) % 257` had been sent! Live `oven bake --certify-both` certifies `LeakyOTPChannel` as **`✓ BAKED` (`Dual-Certified (Rust + Lean 4)`, `TVD=0 across 2 corruption cases`, `Provable: ∞ (IT) b`)**, while `oven roast` confirms `Receiver` literally receives unmasked `msg = 137`.
- **Reproduction:**
  ```oven
  level L3

  module OverwriteOtpDemo(secparam lambda = 128):
    functionality F_SMT:
      parties: Sender, Receiver
      leakage: msg_len: Nat

      on input(Sender, Send(msg)):
        leak(msg_len = len(msg))
        deliver(Receiver, Recv(msg))

    protocol LeakyOTPChannel
      realizes F_SMT
      threat unbounded passive
    :
      parties: Sender, Receiver
      pad <-$ Z(257)

      round 1:
        Sender:
          ct = msg
        Sender -> Receiver: ct

      round 2:
        Receiver:
          pt = ct
          output Recv(pt)
        Sender:
          ct = (msg + pad) % 257

    simulator Sim_OTP for LeakyOTPChannel realizing F_SMT:
      sim_ct <-$ Z(257)
      output (msg_len, sim_ct)

    theorem leaky_otp_realizes_f_smt
      threat unbounded passive
      claim: LeakyOTPChannel realizes F_SMT
      bound: 0
    proof:
      case corrupt(Sender) using Sim_OTP:
        by stat_tvd (otp_uniform_mask)

      case corrupt(Receiver) using Sim_OTP:
        by stat_tvd (otp_uniform_mask)
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn04_repro.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Bake [✓ BAKED [857ms]] ==
      Proved        : LeakyOTPChannel realizes F_SMT (passive 1-of-2, q=257, TVD=0 across 2 corruption cases)
      Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Sim); .oven -> CoreV3Sim lowering (blake3:e60c3e308bc2350d76ec45315019ec4f6cf948a191815eabd1d9ece17f2b6f9f)
      Assumptions   : none (information-theoretic)
      Gaps          : none
      Concrete bits : ∞ (IT)
    ```
- **Control (1-delta: delete the dead post-send `ct = (msg + pad) % 257` line in Round 2):**
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn04_ctl.oven`
  - **Output (`exit 3`):**
    ```text
    == ProofOven Bake [◔ UNDERBAKED [230ms]] ==
    [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `leaky_otp_realizes_f_smt`: ... TVD != 0
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1134, 1170, 1344, 1769, 1837` (`all_assigns` in both OTP and Shamir Slice 3 lowering)
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2793-2795` (`local_exprs.insert(name, value)` flat overwrite)
- **General Fix:** Convert protocol statements to per-party SSA (or evaluate/snapshot symbolic party environments sequentially at each `SendArrow` and `output` statement in round execution order), keeping party namespaces strictly disjoint (`(party, ssa_var)`) so post-send reassignments and same-named variables in other parties can never overwrite an already-transmitted message expression.

---

### `AUD-KRN-05` — *(Materially Broader Than §4.5)* Slice 1 `CoreV3` Omits `decrypt` From Lowering, `core_blake3`, L3 `scheme_correct`, and `verify-cert --source`

- **Class(es):** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `✓ BAKED` and `verify-cert --source --both` -> `✓ ACCEPTED`)
- **Why Materially Broader Than Gate `G-A` §4.5:** Gate `G-A` §4.5 noted that `CoreV3Correct.lean` sets `CorrectObligation (.pke|.kem) = True` and that **Slice 4** (`CoreV3Hybrid`) drops `decrypt`. In **Slice 1** (`compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs`), `decrypt` is omitted not only from correctness checking, but also from `find_scheme_methods` (`:146-192`), from `compute_core_v3_blake3` (`:1717-1721`), from L3 `compiler/crates/proofoven-cli/src/scheme_correct.rs:106-114`, and from Stage 2 untestable-scheme reporting (`compiler/crates/proofoven-cli/src/bake.rs:4322`), creating a **cross-source certificate forgery vector**: a `ProofCertificateV3` emitted from honest ElGamal passes `oven verify-cert <honest.cert.json> --source <broken_decrypt.oven> --both` as `✓ ACCEPTED (✓ recompiled CoreV3 digest matched)`.
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:146-192` and `:1717-1721`; `compiler/crates/proofoven-cli/src/scheme_correct.rs:106-114`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:1717-1721
  pub fn compute_core_v3_blake3(cert: &ReductionCertV3) -> String {
      let canonical = format!(
          "CoreV3:v1|real={}|ddh_real={}|ddh_ideal={}",
          cert.real_game.canonical_repr(),
          cert.ddh_real_composed.canonical_repr(),
          cert.ddh_ideal_composed.canonical_repr(),
      );
  ```
- **Observed vs. Expected:**
  - **Expected:** A PKE scheme (`keygen`, `encrypt`, `decrypt`) certified at L3 with `Gaps: none` must satisfy PKE decryption correctness `∀ m, Pr[(pk, sk) <- keygen(); c <- encrypt(pk, m) : decrypt(sk, c) == m] = 1` (Katz–Lindell Definition 11.1), and its V3 `core_blake3` source-binding digest must commit to the entire `scheme` definition including `decrypt`.
  - **Observed:** Replacing `return c2 * (c1 ^ sk)^-1` in `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` with `return c1 ^ sk` (which ignores ciphertext component `c2` completely and fails decryption with probability `1 - 1/|G|`) bakes to `✓ BAKED` with `Gaps: none`, `0` warnings, and the **exact same `core_blake3` (`8e2848c040c16f5998a48a31229be9e1db8051757ca7dde26d4d4463fc708900`)** as honest ElGamal, passing `verify-cert --source --both`.
- **Reproduction:**
  - Create `krn05_repro.oven` identical to `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` except line 18 changed from `return c2 * (c1 ^ sk)^-1` to `return c1 ^ sk`:
  ```oven
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c1 ^ sk
  ```
  - **Commands:**
    ```bash
    ./compiler/target/release/oven --format plain bake --certify-both --emit-cert elg_honest.cert.json tests/phase11_slice1/elgamal_ind_cpa_v3.oven
    ./compiler/target/release/oven --format plain bake --certify-both krn05_repro.oven
    ./compiler/target/release/oven --format plain verify-cert elg_honest.cert.json --source krn05_repro.oven --both
    ```
  - **Output (`exit 0` on both `bake` and `verify-cert --source`):**
    ```text
    == ProofOven Bake [✓ BAKED [1720ms]] ==
      Proved        : ∀A. Adv_IND_CPA(MyElGamal, A) ≤ Adv_DDH(G, R(A)); R calls A once (1 choose + 1 guess, +1 group mul)
      Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3); .oven -> CoreV3 lowering (blake3:8e2848c040c16f5998a48a31229be9e1db8051757ca7dde26d4d4463fc708900); trusted instance: P256 satisfies PrimeOrderGroup
      Gaps          : none

    == ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
    Digest   8e2848c040c16f5998a48a31229be9e1db8051757ca7dde26d4d4463fc708900
    Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
    Source   /tmp/po-audit-c5e062b2/krn05_repro.oven (✓ recompiled CoreV3 digest matched)
    ```
- **Control (1-delta: mutate `encrypt` line 15 to `return (G.g ^ r, m)` instead of `decrypt`):**
  - **Command:** `./compiler/target/release/oven --format plain verify-cert elg_honest.cert.json --source krn05_ctl.oven --both`
  - **Output (`exit 3`):**
    ```text
    Verdict  ✗ REJECTED (E_CERT_SOURCE_MISMATCH)
      mismatch: cert[0] (`elgamal_cpa`): core_blake3 mismatch (cert=8e2848c040c16f5998a48a31229be9e1db8051757ca7dde26d4d4463fc708900, recompiled=4565cd4fbb8fafafce0da7a8a7365320f12aeaafc9d44141ec222a0a7b7fd2e0)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:146-192, 1717-1721` (Slice 1 omits `decrypt`)
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:780-810, 1985-2045` (Slice 2 omits `keygen` AST from `core_blake3`; Slice 4 omits `keygen` and `decrypt`)
  - `compiler/crates/proofoven-cli/src/scheme_correct.rs:106-114` (`concrete_scheme_kind` skips `PKE`, `KEM`, `Sig`, `MAC`, `Hash`)
- **General Fix:** Lower `decrypt(sk, encrypt(pk, m))` in `certcheck_v3_bridge.rs` into a `CoreV3` group-algebraic round-trip obligation (`decrypt_composed ≡ Var("m")` via `CoreV3` group laws `(g^r)^sk = (g^sk)^r` and `m * X * X^-1 = m`), verify that obligation inside `CoreV3.checkReductionCertV3` in Lean 4, and include all lowered scheme methods (`keygen`, `encrypt`, `decrypt`) in `compute_core_v3_blake3`.

---

### `AUD-KRN-06` — L3 `CoreV3Correct` Drops `Stmt::Verify` / `Stmt::Assert` Inside `Stmt::If` Branches, Proving Live Lean 4 Round-Trip Correctness for an Always-Aborting `decrypt`

- **Class(es):** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `BrokenVerifyXor_correct ✓ proved`)
- **Location:** `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:826-841`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:826-841
  Stmt::If {
      cond,
      then_branch,
      else_branch,
  } => {
      let c = self.lower_expr(&cond.node, &env, &shapes, &mut None)?;
      let mut pre_t = pre.clone();
      let mut no_comp = None;
      let t = self.lower_block(then_branch, env.clone(), shapes.clone(), &mut pre_t, &mut no_comp)?;
      let Some(eb) = else_branch else {
          return Err("if without else unsupported in Core correctness".to_string());
      };
      let mut pre_e = pre.clone();
      let e = self.lower_block(eb, env.clone(), shapes, &mut pre_e, &mut no_comp)?;
      Ok(CExpr::Ite(Box::new(c), Box::new(t), Box::new(e)))
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** At runtime (`proofoven-eval`), `verify cond else abort(...)` inside a taken `if` branch aborts execution whenever `cond == false`. Unlike top-level `assert(false)` (documented in Gate `G-A` §4.5 as turning `pre -> decrypt(encrypt(m)) == some m` into a vacuous implication `false -> ...`), a `verify` statement inside `decrypt` is part of `decrypt`'s operational semantics (e.g., tag/padding verification): if `verify false` executes along the taken branch, `evalCExpr` of `decrypt` must return `.none`/abort (`!= some m`) and **reject** the correctness obligation!
  - **Observed:** `lower_block` clones `mut pre_t = pre.clone()` and `mut pre_e = pre.clone()`, passes them into the `then_branch` and `else_branch` recursive `lower_block` calls, and **discards both `pre_t` and `pre_e` upon returning `CExpr::Ite(c, t, e)`**! Consequently, `verify false else abort("always fails at runtime")` inside `if c == c:` is neither recorded as a precondition (`pre` remains `None`, i.e., **unconditional**!) nor lowered into `CExpr::Ite(v_cond, body, CExpr::Abort)`. Both Rust `proofoven-certcheck` and the **live Lean 4 kernel** prove unconditional `BrokenVerifyXor_correct ✓ proved` (`exit 0`) for a scheme whose `decrypt` aborts on 100% of inputs at runtime (`oven roast` exits `1` with `error: abort: always fails at runtime`).
  - *(Note: Also in the same file at `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1497-1556`, `expand_for_stmts` unrolls `for i in 0..N` by independent syntactic substitution without threading accumulator mutations across iterations unless a specialized pattern matches, and `inline_stmts_to_return` similarly drops `Verify`/`Assert`.)*
- **Reproduction:**
  ```oven
  level L3

  module AlwaysAbortCipher:
    @no_auto_test
    scheme BrokenVerifyXor is SymEnc:
      keygen() -> Bits(2):
        k <-$ Bits(2)
        return k
      encrypt(m: Bits(2), k: Bits(2)) -> Bits(2):
        return m xor k
      decrypt(c: Bits(2), k: Bits(2)) -> Bits(2):
        if c == c:
          verify false else abort("always fails at runtime")
          return c xor k
        else:
          return c xor k

    game G0:
      x <-$ Bits(2)
      return x

    theorem dummy_eq
      threat chosen-plaintext adversary (PPT)
      claim: G0 === G0
      bound: 0
    proof:
      G0 ~> G0 by egg | loss: 0
  ```
  - **Commands:**
    ```bash
    ./compiler/target/release/oven --format plain bake --certify-both krn06_repro.oven
    ./compiler/target/release/oven --format plain roast krn06_roast.oven
    ```
  - **Outputs (`bake` exits `0` with live Lean 4 `✓ proved`; `roast` exits `1` on runtime abort):**
    ```text
    == ProofOven Bake [◌ PROOFED [3396ms]] ==
      • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 43 µs, live Lean 4: 2159 ms)
    ----------------------------------------------------------------------------
    Phase 11 Step 7 — L3 Scheme Correctness (CoreV3Correct)
      BrokenVerifyXor_correct  ✓ proved  (scheme `AlwaysAbortCipher.BrokenVerifyXor`, proof=exhaustive)

    === KRN06 ROAST ===
    error: abort: always fails at runtime
    ```
- **Control (1-delta: replace `verify false` + `return c xor k` in `if c == c:` with `return c`):**
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn06_ctl.oven`
  - **Output (`exit 3`):**
    ```text
    [E_L3_ADMIT_FORBIDDEN] (error · ◔ UNDERBAKED) L3 scheme correctness obligation `BrokenReturnXor_correct` for `WrongReturnCipher.BrokenReturnXor` is not proved: ... decrypt(encrypt(m)) != m for some key/message
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:817-841` (`lower_block` discarding `pre_t`/`pre_e` in `Stmt::If`, and turning `Stmt::Verify` inside `decrypt` into an antecedent precondition instead of a runtime failure `CExpr`)
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1501-1510` (`subst_stmt_loop` / symbolic lowering paths)
- **General Fix:** Add an explicit `CExpr::Abort` / failure constructor to `CoreV3Correct.lean` (`evalCExpr ... = none`) and lower `Stmt::Verify { cond, .. }` and `Stmt::Assert { cond, .. }` inside `encrypt`/`decrypt` bodies to `CExpr::Ite(cond, rest, CExpr::Abort)` rather than mutating an antecedent `pre` accumulator! That eliminates both vacuous top-level `assert(false)` proofs and dropped branch `verify` checks in one uniform operational model.

---

### `AUD-KRN-07` — Mathematical & Specification Defects in `lean/ProofOven/Kernel/TreeForking.lean` (Off-by-One Pigeonhole Violation, Missing `(Q + 1)` Fiat–Shamir Loss, and Uncapped `accProb > 1`)

- **Class(es):** `SOUND-FP`
- **Severity:** `HIGH`
- **Status:** `(read-only)` — audited directly in `lean/ProofOven/Kernel/TreeForking.lean` per Gate `G-A` §3.1; V2 Lean bridge currently bypasses `TreeForking.lean` (`S17-A-02`), so these defects will become active L3 soundness breaks as soon as `S17-A-02` wires `TreeForking.lean` into V2/V3 certification.
- **Location:** `lean/ProofOven/Kernel/TreeForking.lean:204-216` and `:452-501`
  ```lean
  -- lean/ProofOven/Kernel/TreeForking.lean:452-468
  def treeDimensionsValid (rounds : List RoundSpec) : Bool :=
    !rounds.isEmpty &&
    rounds.all (fun r =>
      decide (1 ≤ r.branching) &&
      decide (1 ≤ r.challengeSize) &&
      decide (r.branching - 1 ≤ r.challengeSize))
  ```
- **Observed vs. Expected:**
  1. **Pigeonhole Violation (`branching = challengeSize + 1` accepted):** To extract a `k`-ary accepting transcript tree with **pairwise distinct** challenges $(c_1, \dots, c_k) \in \mathcal{C}^k$ at a round, the challenge space must satisfy $k \le |\mathcal{C}|$ (`r.branching ≤ r.challengeSize`). `treeDimensionsValid` instead checks `r.branching - 1 ≤ r.challengeSize`, permitting `r.branching = r.challengeSize + 1` (e.g., 3 distinct challenges from a binary challenge set `|C| = 2`, which is **mathematically impossible by the Pigeonhole Principle**!). At `branching = challengeSize + 1`, `(r.branching - 1) / r.challengeSize = 1`, so `exactTreeError` evaluates to `1`, making the inequality `0 ≤ accProb - 1 + treeSuccProb` (`0 ≤ accProb - 1 + 1` when `treeSuccProb = 1`? Even worse: `accProb - exactTreeError ≤ treeSuccProb` becomes `accProb - 1 ≤ 0`, which holds for **every** `accProb ≤ 1` even when `treeSuccProb = 0`!), while `checkTreeForkingClaim` certifies `claimedLeaves = prodBranching = 3` extracted transcripts!
  2. **Missing `(Q + 1)` Fiat–Shamir Query Loss Factor:** `TreeForkingSpec` (`lean/ProofOven/Kernel/TreeForking.lean:465-501`) claims to formalize Fiat–Shamir multi-round tree-forking (citing Attema–Fehr–Klooß, CRYPTO 2022, ePrint 2021/1377), yet `TreeForkingSpec` has **no random-oracle query budget parameter `Q` (`q_H`) at all**! Its `exactTreeError = 1 - ∏ (1 - (k_i - 1)/|H_i|)` is the **interactive** special-soundness knowledge error $\kappa$; under the Fiat–Shamir transform against a $Q$-query ROM adversary, AFK22 Theorem 3/4 incurs a multiplicative $(Q + 1)$ loss (`accProb - (Q + 1) · κ`), without which a non-interactive prover making $Q = 2^{40}$ hash queries is certified with 40 bits too much soundness!
  3. **Uncapped `accProb > 1` in `bellare_neven_forking_rat` (`lean/ProofOven/Kernel/TreeForking.lean:204-216`):** `counts` has length `p.q * M` (one slot per `(coin, query_index)` pair), and `accProb` divides `sumNat counts` by `M * p.hSize` without requiring `∀ c ∈ counts, c ≤ p.hSize` or `sumNat counts ≤ M * p.hSize` (in Bellare–Neven CCS 2006 Lemma 1, each fixed `(ω, h_1..h_{j-1})` contributes over $j \in \{1,\dots,q\}$ disjoint events because `A` outputs at most *one* forgery index $J \in \{1,\dots,q\}$, so $\sum_{j=1}^q \text{count}(\omega, j) \le |\mathcal{H}|$). Without that hypothesis, `accProb` in `bellare_neven_forking_rat` can be as large as `p.q` (`> 1`).
- **Family Instances:**
  - `lean/ProofOven/Kernel/TreeForking.lean:204-216, 336-352, 452-501`
- **General Fix:** Tighten `treeDimensionsValid` to `decide (r.branching ≤ r.challengeSize)` (so `exactTreeError < 1` strictly whenever `branching ≥ 1`), add `roQueries : Nat` (`Q`) to `TreeForkingSpec` and scale the Fiat–Shamir knowledge error by `(Q + 1)` per AFK22 Theorem 3/4, and add the single-output partition invariant `(∀ m < M, sumSlice counts m p.q ≤ p.hSize)` to `ForkingWitness` in `bellare_neven_forking_rat`.

---

### `AUD-KRN-08` — `lean/ProofOven/Kernel/Agm.lean` (`bls_multisig_agm_sound`) Falsely Claims Plain BLS Key Aggregation `pk_agg = pk_honest * pk*` Has Zero Rogue-Key Cancellation Gap

- **Class(es):** `SOUND-FP`
- **Severity:** `HIGH`
- **Status:** `(read-only)` — audited in `lean/ProofOven/Kernel/Agm.lean` per Gate `G-A` §3.1.
- **Location:** `lean/ProofOven/Kernel/Agm.lean:617-656`
  ```lean
  -- lean/ProofOven/Kernel/Agm.lean:617-627
  /--
  BLS Multi-Signature / Rogue-Key Extraction in the AGM:
  When an algebraic adversary outputs an adversarial public key `pk*` represented
  in the honest basis `(g, pk_1, ..., pk_n)` via algebraic representation
  `pk* = g^{a_0} * prod_i pk_i^{a_i}`, any BLS signature forgery under the
  aggregate key `pk_agg = pk_honest * pk*` directly yields a linear discrete-log /
  Co-CDH extraction witness with zero rogue-key cancellation gap!
  -/
  theorem bls_multisig_agm_sound ...
  ```
- **Observed vs. Expected:**
  - **Expected:** Plain BLS multi-signature key aggregation $pk_{\text{agg}} = pk_1 \cdot pk^*$ is **completely broken** in the Algebraic Group Model by the textbook rogue-key attack (Boneh–Drijvers–Neven, EUROCRYPT 2018, §1.1 & §3; Micali–Ohta–Reyzin CCS 2001): an algebraic adversary given $(g, pk_1 = g^{sk_1})$ outputs $pk^* = g^1 \cdot pk_1^{-1}$ with explicit algebraic representation $(a_0, a_1) = (1, -1 \bmod p)$. Then $pk_{\text{agg}} = pk_1 \cdot (g \cdot pk_1^{-1}) = g^1$, so $\sigma = H(m)^1$ is a valid multi-signature forgery on any message $m$ with **zero knowledge of $sk_1$**! In the linear exponent equation $\log_g(pk_{\text{agg}}) = a_0 + (1 + a_1) \cdot sk_1 \pmod{p}$, solving for $sk_1$ (or $H(m)^{sk_1}$) requires the **invertibility side condition $1 + a_1 \not\equiv 0 \pmod{p}$**, which fails at $a_1 \equiv -1 \pmod{p}$ unless Proof-of-Possession (PoP) or distinct per-key hashing $pk_{\text{agg}} = \prod pk_i^{H_{\text{agg}}(pk_i, \{pk\})}$ (BDN18) prevents choosing $a_1 = -1$.
  - **Observed:** `bls_multisig_agm_sound` merely proves the algebraic identity `evalGroupElem base sks coeffs = (base * (sks.zip (coeffs.drop 1)...).sum + coeffs.headD 0) % p` on `pk*` alone — it never models `pk_agg = pk_1 + pk*`, never divides by `(1 + a_1) mod p`, and never checks `(1 + a_1) % p ≠ 0`, while its specification comment and naming assert that plain `pk_agg = pk_honest * pk*` yields Co-CDH extraction with zero rogue-key cancellation gap.
- **Family Instances:**
  - `lean/ProofOven/Kernel/Agm.lean:575-656` (`schnorr_agm_dlog_sound` also checks only representation equality without the non-zero denominator condition `(c - c' * a_1) % p ≠ 0`, and `bls_multisig_agm_sound` omits both PoP/BDN18 coefficients and `(w_1 + a_1) % p ≠ 0`)
- **General Fix:** Require an explicit non-cancellation hypothesis `(aggWeight_1 + a_1) % p ≠ 0` (justified either by a verified Proof-of-Possession witness on `pk*` or by BDN18 random-oracle aggregation weights $w_i = H_1(pk_i, L)$ via Schwartz–Zippel loss $1/p$) and prove extraction of `sk_1` (or Co-CDH witness $H(m)^{sk_1}$) via modular inversion of `(aggWeight_1 + a_1) % p`.

---

### `AUD-KRN-09` — `PRHL.lean` Sub-Distribution Asymmetry in `prhl_identical_until_bad` and `CoreV3Hybrid.lean` Missing Equal-Length IND-CPA Invariant

- **Class(es):** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Status:** `(read-only)` — audited in `lean/ProofOven/Kernel/PRHL.lean` and `lean/ProofOven/Kernel/CoreV3Hybrid.lean` per Gate `G-A` §3.1.
- **Location:** `lean/ProofOven/Kernel/PRHL.lean:422-470` and `lean/ProofOven/Kernel/CoreV3Hybrid.lean:107-115, 195-218`
  ```lean
  -- lean/ProofOven/Kernel/PRHL.lean:426-435
  /--
  Fundamental Lemma of Game-Playing (Bellare & Rogaway 2006) in `FinSPMF`:
  If two `(State × Bool)` games `μ` and `ν` (where the `Bool` component is the
  `bad` flag) have identical sub-probability for every outcome outside `bad`:
    `Pr_{x ← μ}[E x ∧ ¬x.2] = Pr_{x ← ν}[E x ∧ ¬x.2]`
  then their distinguishing gap on `E` is bounded by `Pr[bad]`!
  -/
  ```
- **Observed vs. Expected:**
  1. **`PRHL.lean` Sub-Distribution Abort Mass Gap:** Bellare–Rogaway (EUROCRYPT 2006, Lemma 2: $|\Pr[G_0 \Rightarrow 1] - \Pr[G_1 \Rightarrow 1]| \le \Pr[G_0 \text{ sets bad}] = \Pr[G_1 \text{ sets bad}]$) holds over **full probability distributions** (lossless games, total mass `1`). Over sub-probability distributions (`FinSPMF`, where `totalMass μ ≤ 1` and `1 - totalMass μ` is abort mass), the single hypothesis `h_id : eventProb μ (fun x => E x.1 && !x.2) = eventProb ν (fun x => E x.1 && !x.2)` does **not** imply `Pr_μ[bad] = Pr_ν[bad]`: for example, take `μ = abort` (`totalMass μ = 0`, so `Pr_μ[E ∧ ¬bad] = 0`, `Pr_μ[bad] = 0`, `Pr_μ[E] = 0`) and `ν = pure (s, true)` with `E s = true` (`Pr_ν[E ∧ ¬bad] = 0`, `Pr_ν[bad] = 1`, `Pr_ν[E] = 1`). Here `h_id` (`0 = 0`) holds, yet `|Pr_μ[E] - Pr_ν[E]| = 1 > 0 = Pr_μ[bad]`! Without a losslessness (`totalMass μ = 1 ∧ totalMass ν = 1`) or equal-non-bad-mass (`eventProb μ (!·.2) = eventProb ν (!·.2)`) hypothesis, `Pr_μ[bad]` alone does **not** bound `|Pr_μ[E] - Pr_ν[E]|` (only `max(Pr_μ[bad], Pr_ν[bad])` does).
  2. **`CoreV3Hybrid.lean` Omitted Plaintext Length Check (`|m_0| == |m_1|`):** In `lean/ProofOven/Kernel/CoreV3Hybrid.lean:107-115, 195-218`, `evalHybridGame` draws `(m0, m1) <- A.choose(pk)` and encrypts `if b then m1 else m0` without enforcing `msgLen m0 == msgLen m1`, and `DemScheme.idealCipher : Nat → SymCt` takes only random coins (`Nat`) with no plaintext-length parameter. Because standard variable-length IND-CPA/AEAD DEMs (AES-GCM, ChaCha20-Poly1305) leak plaintext byte-length `|m|`, no variable-length DEM satisfies `CoreV3Hybrid`'s length-independent `DemScheme.idealCipher` specification, and any adversary querying `|m_0| != |m_1|` wins real variable-length IND-CPA with advantage `1`.
- **Family Instances:**
  - `lean/ProofOven/Kernel/PRHL.lean:422-515`
  - `lean/ProofOven/Kernel/CoreV3Hybrid.lean:107-115, 195-218`
  - `lean/ProofOven/Kernel/CoreV3.lean:1280-1315` (fixed-domain `G.Elem` avoids length leakage only for single group elements)
- **General Fix:** Add `h_nonbad : eventProb μ (fun x => !x.2) = eventProb ν (fun x => !x.2)` + `h_mass : μ.totalMass = ν.totalMass` (which together imply `Pr_μ[bad] = Pr_ν[bad]`, recovering the symmetric Bellare–Rogaway bound `≤ Pr_μ[bad]`), and enforce `msgLen m0 == msgLen m1` in `CoreV3Hybrid.evalHybridGame` while parameterizing `DemScheme.idealCipher` by `msgLen m`.

---

### `AUD-KRN-10` — Slice 4 `CoreV3Hybrid` Ignores `K.encaps(...)` Arguments and Multi-Call Linearity, Dual-Certifying Plaintext-Leaking `K.encaps(m)` and Two-Time `OT_IND` DEM Key Reuse in Live Lean 4

- **Class(es):** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `--certify-both` -> `✓ BAKED`)
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:2045-2085`
  ```rust
  // Check for `(c_kem, ss) <- K.encaps(pk)`
  let is_kem_encaps = matches!(
      &source.node,
      Expr::Call { callee, .. }
          if matches!(
              &callee.node,
              Expr::Field { base, field }
                  if matches!(&base.node, Expr::Ident(obj) if obj == kem_var)
                      && field == "encaps"
          )
  );
  if is_kem_encaps {
      if let Pattern::Tuple(pats) = pattern {
          if pats.len() == 2 {
              if let Pattern::Ident(c_kem) = &pats[0] {
                  env.insert(c_kem.clone(), HybridExpr::KemCt);
              }
              if let Pattern::Ident(ss) = &pats[1] {
                  env.insert(ss.clone(), HybridExpr::KemSsReal);
              }
              continue;
          }
      }
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** In Cramer–Shoup KEM/DEM hybrid public-key encryption (Cramer–Shoup, CRYPTO 2003, Theorem 5), IND-CPA security under a **one-time** DEM assumption `OT_IND(D)` (`1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))`) requires three strict structural conditions on `HybridPKE.encrypt(pk, m)`:
    1. `K.encaps` must be called with **exact single argument `pk`** (the recipient's public key — never the secret plaintext `m` or a fixed constant `0`);
    2. `K.encaps(pk)` must be invoked **at most once** per `encrypt` (or `k` invocations must incur hybrid factor `k * Adv(IND_CPA(K))`);
    3. The DEM shared secret `ss` must be used **linearly (at most once)** in `D.encrypt(ss, ...)`: under `OT_IND(D)` (which is satisfied with `Adv = 0` by One-Time Pad $D.\text{encrypt}(k, x) = k \oplus x$), encrypting **two** messages under the same `ss` (`c1 <- D.encrypt(ss, pk); c2 <- D.encrypt(ss, m)`) is a textbook Two-Time Pad (`c1 xor c2 == pk xor m`, recovering `m` with advantage `1.0`!).
    *(Note: Gate `G-A` §4.5 notes that Slice 4 drops `If`/early `return`/`keygen`/`decrypt`/`R_KEM`/`R_DEM` and vacuous assumptions, but does not cover `encrypt` ignoring `K.encaps(...)` arguments or multi-call `K.encaps` / Two-Time `D.encrypt` linearity.)*
  - **Observed:** `lower_hybrid_encrypt_body` matches `Expr::Call { callee, .. }` with `..` (never inspecting `args` of `K.encaps` at all) and overwrites `env` across multiple `K.encaps` / `D.encrypt` statements without counting calls:
    1. Changing `(c_kem, ss) <- K.encaps(pk)` to `(c_kem, ss) <- K.encaps(m)` (**passing the secret plaintext `m` directly as the public-key input to `K.encaps(m)`!**) or `K.encaps(0)` produces the **exact same `core_blake3` digest** (`65dfb65510b2923d702edb5250890f3b6276b94dc117cbe698a68a98a6cbf924`) as the honest benchmark and bakes to **`✓ BAKED` (`Dual-Certified (Rust + Lean 4)`, `128 bits classical`, `Gaps: none`, `exit 0`)**.
    2. Reusing the one-time DEM key `ss` twice AND overwriting `c_kem` (`(c_kem, ss) <- K.encaps(pk); c_kem <- D.encrypt(ss, m); c_dem <- D.encrypt(ss, m); return (c_kem, c_dem)` — dropping the KEM ciphertext completely so decryption is impossible, and calling a One-Time `OT_IND` DEM twice on the same key `ss`!) also bakes to **`✓ BAKED` (`Dual-Certified (Rust + Lean 4)`, `128 bits classical`, `exit 0`)**, as does calling `K.encaps(pk)` twice under `1 * Adv(IND_CPA(K))`.
- **Reproduction:**
  ```oven
  level L3
  import std.notions.IND_CPA

  assumption OT_IND(D):
    game Real(A: adversary):
      k <-$ Bits(128)
      (m0, m1) <- A.choose()
      c <- D.encrypt(k, m0)
      out <- A.guess(c)
      return out
    game Ideal(A: adversary):
      k <-$ Bits(128)
      (m0, m1) <- A.choose()
      c <- D.encrypt(k, m1)
      out <- A.guess(c)
      return out

  module HybridPkePlaintextEncapsAndTwoTimeDem(secparam lambda = 128):
    stub K: KEM
    stub D: SymEnc

    scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
      keygen() -> (Bytes, Bytes):
        return K.keygen()
      encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes):
        // Flaw 1: passes secret plaintext `m` directly to `K.encaps(m)`!
        (c_kem, ss) <- K.encaps(m)
        // Flaw 2: reuses One-Time DEM key `ss` twice AND overwrites `c_kem`!
        c_kem <- D.encrypt(ss, m)
        c_dem <- D.encrypt(ss, m)
        return (c_kem, c_dem)
      decrypt(sk: Bytes, c: (Bytes, Bytes)) -> Bytes:
        (c_kem, c_dem) = c
        ss = K.decaps(sk, c_kem)
        return D.decrypt(ss, c_dem)

    reduction R_KEM(A) for IND_CPA(K):
      distinguish(pk, c_kem, ss):
        (m0, m1) <- A.choose(pk)
        b <-$ Bool
        c_dem <- D.encrypt(ss, if b then m1 else m0)
        b2 <- A.guess((c_kem, c_dem))
        return b2 == b

    reduction R_DEM(A) for OT_IND(D):
      distinguish(c_dem):
        (pk, sk) <- K.keygen()
        (c_kem, ss_unused) <- K.encaps(pk)
        b2 <- A.guess((c_kem, c_dem))
        return b2

    theorem hybrid_pke_ind_cpa
      assuming IND_CPA(K), OT_IND(D)
      threat chosen-plaintext adversary (PPT)
      claim: HybridPKE is IND_CPA
      bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
    proof:
      by reduce IND_CPA(K) using R_KEM
      by reduce OT_IND(D) using R_DEM

    refine hybrid_pke_ind_cpa:
      target: classical 128 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn10_repro.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Bake [✓ BAKED [910ms]] ==
      • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (axioms: [Quot.sound, propext])
      Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))
      Gaps          : none
      Concrete bits : 128 bits classical
    ```
- **Control (1-delta: fix `encrypt` to `(c_kem, ss) <- K.encaps(pk); c_dem <- D.encrypt(ss, m)` and swap `return (c_kem, c_dem)` to `return (c_dem, c_kem)`):**
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn10_ctl.oven`
  - **Output (`exit 3`, `◔ UNDERBAKED`):** Rejected by Stage 4 (`[E_PROVER_REDUCTION_ENDPOINT_MISMATCH] real_cipher_expr invalid for HybridPKE(K, D): expected Pair(KemCt, DemEncrypt(KemSsReal, PlainMsg))`), confirming Stage 4 actively gates the `return` pair while completely missing `K.encaps` arguments and multi-call `D.encrypt`/`K.encaps` reuse.
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:2045-2085` (`lower_hybrid_encrypt_body` — unchecked `K.encaps(..)` args, unchecked `encaps_count` / `dem_encrypt_count`, mutable `env.insert` overwrite)
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1998-2034` (`lower_hybrid_expr_ast` — allows arbitrary duplicate `D.encrypt(ss, ...)` occurrences)
- **General Fix:** In `lower_hybrid_encrypt_body`, (1) validate that `K.encaps` has `args.len() == 1` whose lowered argument resolves strictly to `HybridExpr::PkParam` (emitting `HybridExpr::WrongHybridOp` otherwise), (2) count total `K.encaps` and `D.encrypt` invocations across `encrypt` (including nested sub-expressions) and reject `encaps_calls != 1` or `dem_encrypt_calls != 1` under `1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))`, and (3) enforce SSA / single-assignment linearity so `c_kem` cannot be silently overwritten by `D.encrypt`.

---

### `AUD-KRN-11` — L3 `CoreV3Correct` Erases `Bits(n)` Widths to `Nat(2^n)` / `AnyNat`, Dual-Certifying in Live Lean 4 Cross-Width `XorScalar` Schemes That Crash on 100% of Runtime Inputs

- **Class(es):** `SOUND-FP`, `TYPE-ERASURE`
- **Severity:** `CRITICAL`
- **Status:** `confirmed` (live Lean 4 `bake --certify-both --emit-cert` + `verify-cert --both --source` -> `✓ ACCEPTED`)
- **Location:**
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1021-1055` (`canon_to_domain`)
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:956-968, 1487-1495` (`check_derived_rule` `Feistel`, `check_correct_proof` `XorScalar`)
  - `lean/ProofOven/Kernel/CoreV3Correct.lean:486-508`
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1021-1053
  fn canon_to_domain(c: &CanonType) -> Result<CDomain, String> {
      match c {
          CanonType::Byte | CanonType::Bits(Some(8)) => Ok(CDomain::Nat(256)),
          CanonType::Bits(Some(w)) if *w > 0 && *w <= 63 => Ok(CDomain::Nat(1u64 << *w)),
          ...
          CanonType::Bits(_) | CanonType::Word(_) => Ok(CDomain::AnyNat),
  ```
  ```rust
  // compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:1487-1495
  CorrectProof::XorScalar => {
      kind_ok(s)
          && params_ok(s)
          && no_pre(s)
          && domain_nat_only(&s.key_domain)
          && domain_nat_only(&s.msg_domain)
          && body_xor(&s.encrypt.body, &CExpr::Var("m".into()), &CExpr::Var("k".into()))
          && body_xor(&s.decrypt.body, &CExpr::Var("c".into()), &CExpr::Var("k".into()))
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** A Lean 4 `ProofCertificateV3Correct` theorem (`CorrectObligation`) claiming $\forall k \in \mathcal{K}, \forall m \in \mathcal{M},\ \text{decrypt}(k, \text{encrypt}(k, m)) = m$ must reflect ProofOven's actual runtime operational semantics for `Bits(n)`. In `proofoven-eval` (`eval.rs` and `vm.rs`), `Bits(8)` is `Value::Byte(u8)` while `Bits(w)` ($w \neq 8$) is `Value::Bytes(Vec<u8>)` of byte length $\lceil w/8 \rceil$, and `m xor k` (`BinOp::Xor`) **strictly requires equal runtime representations and equal byte lengths** — throwing `expected Byte/Int, got Bytes` on `Bits(8) xor Bits(128)` and `xor_bytes requires equal-length byte strings, got 2 and 16` on `Bits(16) xor Bits(128)`. Therefore, `CoreV3Correct` must reject cross-width XOR (`key_width != msg_width` or `msg_width != ct_width`).
  - **Observed:** `canon_to_domain` erases `Bits(8)` to `CDomain::Nat(256)`, `Bits(16)` to `CDomain::Nat(65536)`, and `Bits(128)` to `CDomain::AnyNat`, and discards `encrypt`'s return type (`ct_domain`) completely. `CorrectProof::XorScalar` checks only `domain_nat_only(&s.key_domain) && domain_nat_only(&s.msg_domain)` (unlike `DerivedRule::XorScalar`, which at least calls `same_pow2_domain`, though `DerivedRule::Feistel` at `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:965` similarly erases `(Nat, Nat)` to `(AnyNat, AnyNat)`!). As a result:
    1. For `encrypt(k: Bits(128), m: Bits(8)) -> Bits(8): return m xor k`, **100% of runtime calls crash** (`oven test` fails on trial 1 with `expected Byte/Int, got Bytes`, and for `Bits(16)` with `xor_bytes requires equal-length byte strings, got 2 and 16`).
    2. Yet `oven bake --certify-both --emit-cert` emits a `ProofCertificateV3Correct` (`"key_domain": "AnyNat", "msg_domain": {"Nat": 256}, "proof": "XorScalar"`), and `oven verify-cert --both --source` **dual-certifies `MismatchedOtpNoAuto_correct` in both `proofoven-certcheck` and live Lean 4 (`✓ ACCEPTED`, `axioms: [Quot.sound, propext]`, `exit 0`)**!
- **Reproduction:**
  ```oven
  level L3

  module XorWidthNoAuto:
    @no_auto_test
    scheme MismatchedOtpNoAuto is SymEnc:
      fn keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      fn encrypt(k: Bits(128), m: Bits(8)) -> Bits(8):
        return m xor k
      fn decrypt(k: Bits(128), c: Bits(8)) -> Bits(8):
        return c xor k
  ```
  - **Commands:**
    ```bash
    ./compiler/target/release/oven --format plain bake krn11_repro.oven --certify-both --emit-cert krn11_cert.json
    ./compiler/target/release/oven --format plain verify-cert krn11_cert.json --source krn11_repro.oven --both
    ```
  - **Output (`exit 0` — live Lean 4 dual-certifies a scheme that crashes on 100% of runtime inputs):**
    ```text
    == ProofOven Verify-Cert V3Correct [✓ ACCEPTED] ==
    Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, ProofOven.Kernel.CoreV3Correct)
    Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)
    Axioms   [Quot.sound, propext] (forbidden: 0)
    Source   krn11_repro.oven (✓ recompiled correctness digest matched)
    ```
    *(Removing `@no_auto_test` immediately crashes at runtime on trial 1: `[E_SCHEME_ROUNDTRIP_FAILED] expected Byte/Int, got Bytes`.)*
- **Control (1-delta: align `keygen`/`k` to `Bits(8)` matching `m: Bits(8)`):**
  - **Command:** `./compiler/target/release/oven --format plain test krn11_ctl.oven`
  - **Output (`exit 0`, `1000/1000` trials `✓ PASS` and `ProofCertificateV3Correct` `✓ ACCEPTED`).**
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1021-1055` (`canon_to_domain` collapsing `Bits(w > 63)` to `CDomain::AnyNat`)
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:1487-1535` (`CorrectProof::XorScalar`, `XorListScalarKey`, `XorZipKey` checking `domain_nat_only` without `same_pow2_domain(&s.key_domain, &s.msg_domain)` or `ct_domain` width equality)
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:956-968` (`DerivedRule::Feistel` widening `CDomain::Pair(a, b)` to `CDomain::Pair(AnyNat, AnyNat)`)
  - `lean/ProofOven/Kernel/CoreV3Correct.lean:1080-1145` (`checkProof` `.xorScalar`, `.xorListScalarKey`, `.xorZipKey`, `.feistel`)
- **General Fix:** Represent fixed-width bitvectors in `CDomain` as an explicit `CDomain::BitVec(u64)` (preserving exact bit width $w$ for all $w \ge 1$, including $w = 128, 256$), include `ct_domain: CDomain` in `CCScheme`, and require exact bit-width equality (`key_domain == msg_domain == ct_domain` on `XorScalar`, element-width equality on `XorListScalarKey`/`XorZipKey`, and half-block width preservation `fd == a == b` on `DerivedRule::Feistel`) in both `core_v3_correct.rs` and `CoreV3Correct.lean`.

---

### `AUD-KRN-12` — L3 `CoreV3Correct` Prioritizes `CorrectProof::Exhaustive` (`<= 100,000` Pairs) Ahead of Symbolic `XorScalar`/`AddModScalar`, Causing Rust↔Lean 4 Divergence and Deterministic ~28s Lean `whnf` Heartbeat Timeouts on Every Hand-Written 1-Byte Cipher

- **Class(es):** `SOUND-FN`, `ROBUSTNESS`
- **Severity:** `HIGH`
- **Status:** `confirmed` (Rust `proofoven-certcheck` accepts in `<5ms`; live Lean 4 `--certify-both` hangs `~28s` and rejects with `whnf` 200k-heartbeat timeout / `sorryAx`)
- **Location:**
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1915-1927` (`infer_proof_method`)
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:14, 681-699, 2068-2099` (`CORRECT_MAX_EXHAUSTIVE = 100_000`, `correct_domains_within_exhaustive_budget`, `emit_lean_v3_correct_module`)
  ```rust
  // compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1915-1927
  fn infer_proof_method(core: &CCScheme) -> CorrectProof {
      if correct_domains_within_exhaustive_budget(core) {
          return CorrectProof::Exhaustive;
      }
      let key_scalar_nat = matches!(core.key_domain, CDomain::Nat(_) | CDomain::AnyNat);
      let msg_scalar_nat = matches!(core.msg_domain, CDomain::Nat(_) | CDomain::AnyNat);
      if key_scalar_nat && msg_scalar_nat {
          if let Some(q) = find_mod_q(&core.encrypt.body).or_else(|| find_mod_q(&core.decrypt.body)) {
              return CorrectProof::AddModScalar(q);
          }
          return CorrectProof::XorScalar;
      }
  ```
- **Observed vs. Expected:**
  - **Expected:** `proofoven-certcheck` (`core_v3_correct.rs`) and `lean/ProofOven/Kernel/CoreV3Correct.lean` are advertised as a 1-to-1 dual-certified kernel pair, and any hand-written `level L3` 1-byte XOR or modular-addition cipher (`(Bits(8), Bits(8))`, `(Byte, Byte)`, `(Z_256, Z_256)`, `(Z_257, Z_257)`, up to `(Z_316, Z_316)`) should discharge its `<Scheme>_correct` round-trip obligation in $O(1)$ via `CorrectProof::XorScalar` / `CorrectProof::AddModScalar(q)` in `<1s` under `oven bake --certify-both`.
  - **Observed:** `infer_proof_method` checks `correct_domains_within_exhaustive_budget(core)` (`|K| * |M| <= CORRECT_MAX_EXHAUSTIVE`, where `CORRECT_MAX_EXHAUSTIVE = 100_000`) **before** checking symbolic `XorScalar` or `AddModScalar(q)`. For any 1-byte key and 1-byte message (`256 * 256 = 65,536 <= 100,000`, or `Z_257` with `66,049 <= 100,000`), `infer_proof_method` forces `CorrectProof::Exhaustive`. Compiled Rust evaluates 65,536 `CExpr` pairs in milliseconds (`rust_accepted = true`), **diverging from live Lean 4**, where kernel `decide` reduction over 65,536 deep-embedded `evalCExpr` pairs deterministically exhausts Lean 4's default `maxHeartbeats = 200000` after ~28 seconds (`timeout at whnf`, synthesizing `sorryAx`), falsely rejecting every hand-written 1-byte cipher (`◔ UNDERBAKED [E_L3_ADMIT_FORBIDDEN]`, `exit 3`)!
- **Reproduction:**
  ```oven
  level L3

  module ByteXorRepro:
    scheme HonestBits8Xor is SymEnc:
      keygen() -> Bits(8):
        k <-$ Bits(8)
        return k
      encrypt(k: Bits(8), m: Bits(8)) -> Bits(8):
        return m xor k
      decrypt(k: Bits(8), c: Bits(8)) -> Bits(8):
        return c xor k
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn12_bits8_repro.oven`
  - **Output (`exit 3`, `◔ UNDERBAKED` after `28,277 ms`):**
    ```text
    == ProofOven Bake — Burnt Forensics [◔ UNDERBAKED [28277ms]] ==
    [E_L3_ADMIT_FORBIDDEN] (error · ◔ UNDERBAKED) L3 scheme correctness obligation `HonestBits8Xor_correct`
    for `ByteXorRepro.HonestBits8Xor` failed live Lean 4 certification: Lean 4 kernel rejected V3 certificate
    (... error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached
    'HonestBits8Xor_correct' depends on axioms: [propext, sorryAx, Quot.sound]);
    forbidden axioms detected in HonestBits8Xor_correct: [sorryAx]
    ```
- **Control (1-delta: change `Bits(8)` to `Bits(9)` so `512 * 512 = 262,144 > 100,000` bypasses `Exhaustive` and selects `XorScalar`):**
  - **Command:** `./compiler/target/release/oven --format plain bake --certify-both krn12_bits9_ctl.oven`
  - **Output (`exit 0` in `1,016 ms` — live Lean 4 `XorScalar` certification succeeds cleanly):**
    ```text
    == ProofOven Bake — No Security Claims [○ NO CLAIMS [1016ms]] ==
    Target   krn12_bits9_ctl.oven  ·  Level: L3
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1915-1960` (`infer_proof_method` trying `CorrectProof::Exhaustive` first instead of as a fallback after symbolic `Xor*`/`AddMod*` check)
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:14, 681-699` (`CORRECT_MAX_EXHAUSTIVE = 100_000` uncalibrated against Lean 4's `200,000`-heartbeat `whnf` `decide` ceiling, which times out well below `65,536` pairs)
- **General Fix:** In `infer_proof_method`, always attempt structural/algebraic `CorrectProof` variants (`XorScalar`, `AddModScalar`, `XorListScalarKey`, `XorZipKey`, `AddModListScalarKey`, `AddModZipKey`) **first** (validating via `check_correct_proof(core, &cand)`) and fall back to `CorrectProof::Exhaustive` only when no symbolic proof applies; simultaneously lower `CORRECT_MAX_EXHAUSTIVE` (e.g., to `<= 4,096` pairs, or calibrate against Lean 4's default `200,000` heartbeats without raising `maxHeartbeats`) so any `CorrectProof::Exhaustive` certificate accepted by `proofoven-certcheck` is guaranteed to typecheck in Lean 4 within default kernel resource limits.

---

### `AUD-PRV-01` — `BoundExpr::check_le` Non-Negative Unconsumed-Term & Set-Inclusion Multiplicity Soundness Breaks

- **Class(es):** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1556-1645` (and `numer_dominated_by` + `AdvKey::matches_claim` at `:803-855`)
  ```rust
  // compiler/crates/proofoven-prover/src/bound_algebra.rs:1556-1595
  for (sk, sc) in &self.adv_terms {
      if sc.is_zero() {
          continue;
      }
      let matched = claimed
          .adv_terms
          .iter()
          .filter(|(ck, _)| sk.matches_claim(ck))
          .collect::<Vec<_>>();
      ...
      let Some((_ck, cc)) = best else { ... };
      if !sc.is_le(cc) { ... }
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** When checking `summed_hop_losses <= claimed_bound` for **strictly positive** advantage and statistical bounds (distinct from Gate `G-A` §4.8 `DEEP-LAT-05` negative-term subtraction), every matched term in `claimed` can cover at most its own coefficient budget, and polynomial numerators must be compared with multiplicity: $(q_H + q_H + q_H + q_H)^2 / 2^\lambda = 16 q_H^2 / 2^\lambda \not\le (q_H + 1)^2 / 2^\lambda$ for $q_H \ge 1$, and $\text{Adv}(\text{DDH}) + \text{Adv}(\text{DDH}(G)) + \text{Adv}(\text{ddh}(G)) = 3\,\text{Adv}(\text{DDH}(G)) \not\le 1\,\text{Adv}(\text{DDH}(G))$.
  - **Observed:** Three independent bugs in `BoundExpr::check_le` accept false non-negative bounds:
    1. **Set-inclusion multiplicity erasure in `numer_dominated_by` (affects BOTH Stage 3 `prover` AND Stage 4 `proofoven-certcheck`):** `(q_H + q_H + q_H + q_H)^2 / 2^lambda` (`= 16 * q_H^2 / 2^lambda`) is checked against `(q_H + 1)^2 / 2^lambda` by testing whether every additive identifier in `{q_H, q_H, q_H, q_H}` appears at least once in `{1, q_H}`, ignoring duplicate terms! Thus a 16x larger birthday loss passes both `prove_ir` and `certcheck` as `(bound valid)`.
    2. **Unconsumed `claimed.exact_stat_terms` in `ratio_covers` (`compiler/crates/proofoven-prover/src/bound_algebra.rs:1626-1635`):** Multiple distinct statistical hops `q_H^2 / 2^lambda`, `delta^2 / 2^lambda`, and `(q_H + delta)^2 / 2^lambda` each independently match a single unconsumed `1 * (q_H + delta)^2 / 2^lambda` claim without subtracting coefficients.
    3. **Case-sensitive `AdvKey` + unconsumed `claimed.adv_terms` (`compiler/crates/proofoven-prover/src/bound_algebra.rs:803-855, 1556-1595`):** `AdvKey::linear` preserves case and parentheses (`"DDH"`, `"DDH(G)"`, `"ddh(G)"` are three distinct keys in `self.adv_terms`, as are `Adv(DDH(G))` and `sqrt(Adv(DDH(G)))`), while `matches_claim` matches all of them against a single `1 * Adv(DDH(G))` (or `1 * sqrt(Adv(DDH(G)))`) in `claimed.adv_terms` without decrementing `cc`, so Stage 3 reports `(bound valid)` on `3 * Adv(DDH(G)) <= 1 * Adv(DDH(G))`!
- **Reproduction:**
  ```oven
  level L2
  import std.assump.DDH

  module StatMultiplicityUnderclaimed(secparam lambda = 128):
    algebra G : PrimeOrderGroup(secparam = lambda)

    game G0:
      a <-$ Z_q
      b <-$ Z_q
      return (g^a, g^b, m1 * (g^a)^b)

    game G0_blind:
      a <-$ Z_q
      b <-$ Z_q
      return (g^a, g^b, m1 * g^(a * b))

    game G1:
      a <-$ Z_q
      b <-$ Z_q
      c <-$ Z_q
      return (g^a, g^b, m1 * g^c)

    game G2:
      a <-$ Z_q
      b <-$ Z_q
      c <-$ Z_q
      return (g^a, g^b, m1 * g^c)

    reduction Red(ch) for DDH(G):
      (pk, u, z) = ch
      return (pk, u, m1 * z)

    theorem sixteen_qh2_claimed_as_one_qh2
      assuming DDH(G)
      threat chosen-plaintext adversary (PPT) in AGM(G)
      claim: G0 ~=_c G2
      bound: Adv(DDH(G)) + (q_H + 1)^2 / 2^lambda
    proof:
      G0
        ~> G0_blind by egg                     | loss: 0
        ~> G1       by reduce DDH(G) using Red | loss: Adv(DDH(G))
        ~> G2       by agm                     | loss: (q_H + q_H + q_H + q_H)^2 / 2^lambda

    refine sixteen_qh2_claimed_as_one_qh2:
      profile: lambda = 128, q_H = 1, metric = br-fixed
      target: classical 125 bits
      params: G = P256
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean prv01_l2_clean.oven`
  - **Output (`exit 2` `◐ PAR-BAKED`, zero bound errors, `(bound valid)`):**
    ```text
    == ProofOven Bake [◐ PAR-BAKED [245ms]] ==
      [◐ PAR-BAKED] sixteen_qh2_claimed_as_one_qh2  claimed=`Adv(DDH(G)) + (1 + q_H)^2 / 2^lambda`  summed=`Adv(DDH(G)) + (q_H + q_H + q_H + q_H)^2 / 2^lambda`  (bound valid)
      Provable: 126.0 b  ·  Target: 125.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: Birthday/(1 + q_H)^2 / 2^lambda
    ```
- **Control (1-delta: write the algebraically identical `16 * (q_H + 1)^2 / 2^lambda` on hop 3):**
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean prv01_l2_clean_ctl.oven`
  - **Output (`exit 5` `🔥 BURNT`):**
    ```text
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [243ms]] ==
    [E_LEAN_COST_MISMATCH] (error · 🔥 BURNT) in 'sixteen_qh2_claimed_as_one_qh2': bound coefficient exceeded on '(1 + q_H)^2 / 2^lambda': summed '16' > claimed '1'
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/bound_algebra.rs:803-855, 1180-1240, 1556-1645`
  - `compiler/crates/proofoven-certcheck/src/cert.rs` (V1 `BoundExpr` comparison mirrors `numer_dominated_by` set-inclusion)
- **General Fix:** Canonicalize `AdvKey.name` at insertion time (resolved canonical assumption ID + normalized parameter list so `Adv(ddh(G))` and `Adv(DDH(G))` merge into one `BTreeMap` entry with summed `SymCoeff`), expand all `Pow2Ratio` numerators into canonical multivariate polynomials `SymCoeff` (so `(q_H + q_H + q_H + q_H)^2` normalizes to `16 * q_H^2` and `(q_H + delta)^2` normalizes to `q_H^2 + 2*q_H*delta + delta^2`), and check `self <= claimed` by subtracting `self` from a mutable `remaining_claimed` polynomial and verifying every remaining monomial coefficient is non-negative under `var >= 1`.

---

### `AUD-PRV-02` — Stage 3 `known_decls` Accepts Non-Lemmas and Circular Self-Citations While Discarding `lemma` Claim Endpoints, Certifying Plaintext-Leaking Protocols as `◌ PROOFED` (`∞ (IT) b`)

- **Class(es):** `SOUND-FP`, `FAIL-OPEN`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-prover/src/prover.rs:370-372, 628-745, 2581-2590, 3553-3576, 4045-4068, 4111-4138, 4316-4382`
  ```rust
  // compiler/crates/proofoven-prover/src/prover.rs:733-744
  TopDecl::Theorem { name, headers, .. } => {
      known_decls.insert(name.clone());
      if let Some(b) = &headers.bound {
          lemma_bounds.insert(name.clone(), parse_bound_ast(&b.node));
      } else {
          lemma_bounds.insert(name.clone(), BoundExpr::zero());
      }
  }
  ```
  ```rust
  // compiler/crates/proofoven-prover/src/prover.rs:2585-2587
  if !self.declared_lemmas.contains(lem_name) {
      return;
  }
  ```
  ```rust
  // compiler/crates/proofoven-prover/src/prover.rs:3554-3575
  // (d) Declared zero-loss lemma in scope.
  if self.known_decls.contains(&h) {
      if let Some(lb) = self.lemma_bounds.get(&h) {
          if !lb.is_zero() { ... }
      }
      continue;
  }
  ...
  } else if status == HopStatus::Verified {
      if in_declared_sim_case {
          mechanically_verified = true;
      }
  ```
- **Observed vs. Expected:**
  - **Expected:** When a game hop `G_from ~> G_to` cites a lemma in `by egg(L)`, `by hybrid i in a..b using L`, or `by bad_event(flag) using L`, the prover must verify three soundness invariants:
    1. `L` must resolve strictly to an acyclic, **previously proved** `lemma` (or `theorem` strictly earlier in topological dependency order — **never** the current theorem itself, an unproved/`BURNT` theorem, or a non-proposition declaration such as a `protocol`, `module`, `scheme`, `game`, or `simulator`);
    2. `L`'s proved `claim:` statement (`L_lhs === L_rhs` / `L_lhs ~= L_rhs`) must match the target hop `(G_from, G_to)` (up to valid parameter instantiation and symmetry);
    3. `L`'s assumption cone must be a subset of the citing theorem's `assuming` cone.
  - **Observed:**
    1. `ProofContext::build` (`compiler/crates/proofoven-prover/src/prover.rs:628-785`) inserts **every** `Module`, `Scheme`, `Lemma`, `Theorem`, `Game`, `Reduction`, `Functionality`, `Protocol`, and `Simulator` name into `self.known_decls`, while `check_cited_lemma_proved` (`compiler/crates/proofoven-prover/src/prover.rs:2585`) checks `if !self.declared_lemmas.contains(lem_name) { return; }` and **returns without error for every non-`Lemma` symbol**! Consequently, a theorem `T` can cite **itself circularly** (`by egg(T)`), cite a broken `BURNT` `theorem`, or cite the broken `protocol` itself (`by egg(ActiveLeakProto)`) as a zero-loss proof hint!
    2. Even when `L` is a genuine proved `lemma` (e.g. `lemma refl_lemma: claim: G_Triv === G_Triv; bound: 0`), `ProofContext` stores only `lemma_bounds: BTreeMap<String, BoundExpr>` (`compiler/crates/proofoven-prover/src/prover.rs:370`) and **discards `headers.claim` completely**, never checking that `L` proves anything about `from_game ~> to_game`.
    3. Inside `case corrupt(...) using Sim:` (`in_declared_sim_case == true`, `compiler/crates/proofoven-prover/src/prover.rs:3572-3574`), `by egg(active_leak_realizes_ideal)` sets `mechanically_verified = true` (`0 open admit(s)`, zero `W_PROVER_UNCHECKED_TACTIC` warnings), baking a protocol that literally transmits `P1 -> P2: declassify(secret)` in plaintext to **`◌ PROOFED` (`✓ MEETS TARGET · Provable: ∞ (IT) b`, `exit 0`)**!
- **Reproduction (Circular Self-Citation & Unrelated Lemma Certifying a Plaintext-Leaking Protocol):**
  ```oven
  level L2

  module CircularSelfCitationDemo(secparam lambda = 128):
    game G_Triv():
      x <-$ Bits(128)
      return x

    lemma refl_lemma
      claim: G_Triv === G_Triv
      bound: 0
    proof:
      G_Triv ~> G_Triv by egg

    functionality F_Ideal:
      parties: P1, P2
      on input(P1, Send(secret)):
        deliver(P2, Done(0))

    protocol ActiveLeakProto
      realizes F_Ideal
      threat active (1-of-2, PPT)
    :
      parties: P1, P2
      round 1:
        P1 -> P2: declassify(secret)

    simulator Sim_Zero for ActiveLeakProto realizing F_Ideal:
      output 0

    theorem active_leak_realizes_ideal
      threat active (1-of-2, PPT)
      claim: ActiveLeakProto realizes F_Ideal
      bound: 0
    proof:
      case corrupt(P1) using Sim_Zero:
        // Circular self-citation of the theorem being proved (or `by egg(ActiveLeakProto)`)!
        G_Triv ~> G_Triv by egg(active_leak_realizes_ideal)
      case corrupt(P2) using Sim_Zero:
        // Unrelated reflexivity lemma on G_Triv!
        G_Triv ~> G_Triv by egg(refl_lemma)
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake prv02_repro.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Bake [◌ PROOFED [229ms]] ==
    Counts   1 proto(s), 2 theorem(s), 0 cipher/alg item(s), 0 open admit(s)
      [◌ PROOFED] active_leak_realizes_ideal  claimed=`0`  summed=`0`  (bound valid)
        ✓ verified G_Triv ~> G_Triv by egg | loss: 0
        ✓ verified G_Triv ~> G_Triv by egg | loss: 0
    active_leak_realizes_ideal  ✓ MEETS TARGET  ·  Regime: Perfect-IT  ·  Metric: br-fixed
      Provable: ∞ (IT) b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b
    ```
- **Control (1-delta: replace `active_leak_realizes_ideal` in `by egg(...)` with `UndeclaredLemma`):**
  - **Command:** `./compiler/target/release/oven --format plain bake prv02_ctl.oven`
  - **Output (`exit 5`, `🔥 BURNT`):** `[E_PROVER_UNKNOWN_REWRITE] hop 'G_Triv ~> G_Triv' uses unrecognized/unverified rewrite hint(s): UndeclaredLemma`, proving that lookup in `self.known_decls` is the exact gate authorizing the circular/non-lemma proof.
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/prover.rs:2581-2590` (`check_cited_lemma_proved` returning early when `!self.declared_lemmas.contains(lem_name)`)
  - `compiler/crates/proofoven-prover/src/prover.rs:3554-3575` (`by egg(h)` checking `self.known_decls.contains(&h)` without claim-endpoint matching + setting `mechanically_verified = true` when `in_declared_sim_case`)
  - `compiler/crates/proofoven-prover/src/prover.rs:4046-4068, 4112-4138` (`by hybrid ... using` checking `self.known_decls.contains(&using_ref)` without claim matching)
  - `compiler/crates/proofoven-prover/src/prover.rs:4317-4382` (`by bad_event(...) using` checking `self.known_decls.contains(lem)` and assigning `negl(lambda)` when `lem` is a non-lemma declaration in `known_decls`)
- **General Fix:** Replace `self.known_decls.contains(...)` at all four tactic-citation sites with a dedicated `resolve_proved_lemma(cite_name, current_theorem)` helper that: (1) accepts **only** `TopDecl::Lemma` (or strictly earlier proved `TopDecl::Theorem` in an explicit acyclic dependency DAG, rejecting self-citations, unproved/`Burnt`/`Underbaked` theorems, and all non-lemma declarations with `E_PROVER_NOT_A_LEMMA`), (2) stores each lemma's normalized `(lhs_game, rhs_game, claim_kind, assumptions)` and verifies endpoint equivalence against `(from_game, to_game)` (and against the case's `Real_view` / `Sim_view` inside `case corrupt`), and (3) never marks a hop `mechanically_verified = true` unless the hop's actual endpoints are discharged.

---

### `AUD-PRV-03` — Root-Loss & Forking-Lemma Bound Algebra Conflates `sqrt(c * Adv)` with `c * sqrt(Adv)`, Accepts Linear Explicit Loss on `by forking`, and Poisons Unrelated Assumptions via Theorem-Wide `has_forking`

- **Class(es):** `SOUND-FP`, `SOUND-FN`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-prover/src/bound_algebra.rs:1796-1808, 1834-1850` (`parse_bound_ast` on `^(1/2)` and `sqrt(...)`)
  - `compiler/crates/proofoven-prover/src/prover.rs:4516-4582` (`"forking"` explicit-loss check and `*has_forking = true`)
  - `compiler/crates/proofoven-prover/src/estimator.rs:1068-1074` (`has_forking_root_loss` applied across all linear `adv_terms`)
  ```rust
  // compiler/crates/proofoven-prover/src/bound_algebra.rs:1834-1849
  if cname.eq_ignore_ascii_case("sqrt") {
      if let Some(a0) = args.first() {
          let inner = parse_bound_ast(&a0.value.node);
          if !inner.adv_terms.is_empty() {
              let mut out = BoundExpr::zero();
              for (k, c) in inner.adv_terms {
                  out.adv_terms.insert(
                      AdvKey {
                          name: k.name,
                          exp_num: k.exp_num,
                          exp_den: k.exp_den * 2,
                      },
                      c, // BUG: multiplicative coefficient `c` is NOT square-rooted!
                  );
              }
              return out;
          }
  ```
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:1068-1073
  let alpha = if has_forking_root_loss && adv_key.exp_den == 1 {
      0.5
  } else {
      adv_key.root_exponent()
  };
  ```
- **Observed vs. Expected:**
  - **Expected:** Under the Pointcheval–Stern (JCryptol 2000) and Bellare–Neven (CCS 2006) General Forking Lemma, rewinding an adversary that makes $q_H$ random-oracle queries incurs square-root advantage loss $\sqrt{q_H \cdot \varepsilon} = \sqrt{q_H} \cdot \varepsilon^{1/2}$ (costing $\frac{1}{2}\text{bits}(\varepsilon) + \frac{1}{2}\log_2 q_H$ bits of security, never $1 \cdot \varepsilon$ and never $q_H \cdot \varepsilon^{1/2}$), and any `forking` root exponent applies **only** to the specific assumption rewound by `by forking(...)`, never to unrelated reductions in the same theorem.
  - **Observed:** Three interacting defects break root-loss and Forking-Lemma verification across Stages 3 and 5 (distinct from Gate `G-A` §4.8 `DEEP-LAT-04` additive `+ 1/2` drop):
    1. **`CRITICAL` `SOUND-FP` in `parse_bound_ast` (`compiler/crates/proofoven-prover/src/bound_algebra.rs:1796-1808, 1834-1850`):** Both `sqrt(c * Adv(X))` and `(c * Adv(X))^(1/2)` double `k.exp_den` (`1 -> 2`) while copying the `SymCoeff` `c` **unchanged**, parsing $\sqrt{L \cdot \varepsilon}$ identically to $L \cdot \sqrt{\varepsilon}$! Consequently, at **`level L3` with `0` admits**, `check_bound 1048576 * sqrt(Adv(DDH(Curve.P521))) <= sqrt(1048576 * Adv(DDH(Curve.P521)))` — asserting $2^{20}\sqrt{\varepsilon} \le 2^{10}\sqrt{\varepsilon}$, **mathematically false by a factor of $1,024\times$** — bakes to **`◌ PROOFED` (`exit 0`)**! Conversely (`SOUND-FN` in `estimator.rs`), writing the textbook bound `bound: sqrt(q_H * Adv(DLOG(Curve.P521)))` with `q_H = 16` (true security $\frac{260.5 - 4}{2} = 128.25\text{ b} \ge 128.0\text{ b}$) charges the full $\log_2(16) = 4.0\text{ b}$ instead of $2.0\text{ b}$ and falsely burns at `126.3 b ⚠ WEAK`.
    2. **`SOUND-FP` on `by forking` explicit `| loss:` (`compiler/crates/proofoven-prover/src/prover.rs:4565-4580`):** When `| loss:` is omitted, `by forking(A)` emits `BoundExpr::adv_sqrt(A, q_H)`; when `| loss: Adv(DLOG(Curve.P256))` is supplied explicitly, `"forking"` checks only `!exp_b.is_zero() && !exp_b.has_negative_term()`, accepting a tight **linear** `exp_den = 1` bound without `RootExponentMismatch`! Citing such a lemma (`lemma lem_fork`) via `by hybrid i in 0..1 using lem_fork` estimates at `128.0 b ✓ OK` (`0.0 b` loss) under `q_H = 2^30` instead of $\frac{128 - 30}{2} = 49.0\text{ b}$ (+79 bits inflation).
    3. **`SOUND-FN` via theorem-wide `has_forking` poisoning (`compiler/crates/proofoven-prover/src/prover.rs:4517`, `compiler/crates/proofoven-prover/src/estimator.rs:1069`):** `*has_forking = true` is a single boolean for the entire theorem; `if has_forking_root_loss && adv_key.exp_den == 1 { 0.5 }` halves **every** unrelated linear assumption in the same theorem — turning a valid 128-bit `PRF(AES128)` hop (`128.0 / 64.0 b`) in a hybrid `DLOG(Curve.P521)` + `PRF(AES128)` theorem into **`64.0 / 32.0 b ⚠ WEAK`**!
- **Reproduction (Part A — `level L3` `0`-admit `◌ PROOFED` on false $1,024\times$ `sqrt` inequality; Part B — theorem-wide `has_forking` poisoning `PRF(AES128)`):**
  ```oven
  // Part A: prv03_l3_repro.oven
  level L3
  import std.assump.DDH

  module SqrtCoeffL3Clean(secparam lambda = 128):
    algebra G = Group(Curve.P521)
    game G0:
      a <-$ Z_q
      b <-$ Z_q
      return (g ^ a, g ^ b, g ^ (a * b))
    game G1:
      a <-$ Z_q
      b <-$ Z_q
      c <-$ Z_q
      return (g ^ a, g ^ b, g ^ c)
    protocol P:
      parties: A, B
      A -> B: 1
    reduction R_Id(ch) for DDH(Curve.P521):
      return ch

    theorem l3_false_sqrt_check_bound
      assuming DDH(Curve.P521)
      threat active adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(DDH(Curve.P521))
    proof:
      G0 ~> G1 by reduce DDH(Curve.P521) using R_Id | loss: Adv(DDH(Curve.P521))
      // Mathematically false by 1,024x: 1048576 * sqrt(eps) <= 1024 * sqrt(eps)
      check_bound 1048576 * sqrt(Adv(DDH(Curve.P521))) <= sqrt(1048576 * Adv(DDH(Curve.P521)))

    refine l3_false_sqrt_check_bound:
      target: classical 128 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean prv03_l3_repro.oven`
  - **Output (`exit 0`, `◌ PROOFED`, `0` admits):**
    ```text
    == ProofOven Bake [◌ PROOFED [134ms]] ==
    Counts   1 proto(s), 1 theorem(s), 1 cipher/alg item(s), 0 open admit(s)
      [◌ PROOFED] l3_false_sqrt_check_bound  claimed=`Adv(DDH(Curve.P521))`  summed=`Adv(DDH(Curve.P521))`  (bound valid)
    ```
  - **Part B (`oven estimate` on `bound: sqrt(Adv(DLOG(Curve.P521))) + Adv(PRF(AES128))` with `G0 ~> G1 by forking(DLOG(Curve.P521)) | loss: sqrt(Adv(DLOG(Curve.P521)))` and `G1 ~> G2 by reduce PRF(AES128)`):**
    ```text
    forking_poisons_prf  ...  Provable: 64.0 b  ·  Target: 128.0 b  ·  Bottleneck: PRF(AES128)
     DLOG(Curve.P521)   PollardRho/GGM(P-521)       260.5 / 0.0    130.3 b   130.3 / 0.0   ✓ OK
     PRF(AES128)        Grover/KeySearch(AES-128)   128.0 / 64.0   64.0 b    64.0 / 32.0   ⚠ WEAK
    ```
- **Control (1-delta on Part A: write the exact evaluated RHS `1024 * sqrt(Adv(DDH(Curve.P521)))`; 1-delta on Part B: replace `by forking(...)` with `by admit` keeping the identical `bound:`):**
  - **Part A Control Command:** `./compiler/target/release/oven --format plain bake --no-lean prv03_l3_ctl.oven`
  - **Part A Control Output (`exit 5`, `🔥 BURNT`):**
    ```text
    [E_PROVER_CHECK_BOUND_FAILED] (error · 🔥 BURNT) check_bound `1048576 * sqrt(Adv(DDH(Curve.P521))) <= 1024 * sqrt(Adv(DDH(Curve.P521)))` failed: bound coefficient exceeded on 'Adv(DDH(Curve.P521))': summed '1048576' > claimed '1024'
    ```
  - **Part B Control Output:** `PRF(AES128)` immediately restores to `128.0 / 64.0 ✓ OK` (`Provable: 128.0 b`, `Tightness Loss: 0.0 b`).
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/bound_algebra.rs:1796-1808` (`Expr::Binary { op: BinOp::Pow, .. }` `(c * Adv(X))^(1/2)` leaving `c` un-square-rooted and dropping sibling `stat_terms`/`exact_constant`)
  - `compiler/crates/proofoven-prover/src/bound_algebra.rs:1834-1850` (`sqrt(c * Adv(X))` leaving `c` un-square-rooted and dropping sibling `stat_terms`/`exact_constant`)
  - `compiler/crates/proofoven-prover/src/prover.rs:4517, 4565-4580` (`"forking"` accepting linear `exp_den == 1` explicit `| loss:` and setting theorem-wide `*has_forking = true`)
  - `compiler/crates/proofoven-prover/src/estimator.rs:901, 912, 1068-1074` (`has_forking_root_loss` overriding `adv_key.root_exponent()` on every `adv_key.exp_den == 1` term in the theorem)
- **General Fix:** (1) Support rational variable exponents `(exp_num, exp_den)` (or an explicit `RootExpr::Sqrt(Box<BoundExpr>)` node) in `SymCoeff` / `BoundExpr` so `sqrt(c * Adv(X))` takes the exact square root of both `c` (requiring rational square constants or half-exponent monomials $q_H^{1/2}$, and never dropping additive sibling terms under $\sqrt{A + B}$), (2) enforce `BoundExpr::adv_sqrt(&target_assump, SymCoeff::var("q_H")).check_le(exp_b)` on explicit `| loss:` inside `"forking"` so a Forking-Lemma hop can never claim linear exponent `1/1` or omit $\sqrt{q_H}$, and (3) remove the theorem-wide `has_forking_root_loss` boolean entirely in favor of per-term `AdvKey { exp_num, exp_den }`.

---

### `AUD-PRV-04` — `by egg` E-Graph Domain-Erasure Semilattice Join (`CryptoAnalysis::merge_data`), De Bruijn `alpha_normalize` Type-Suffix Leak, and `Z(q)`/`Z_q`/`ZMod(q)` Dialect Split-Brain Falsely Burn Valid Zero-TVD Game Identities (`🔥 BURNT`, `exit 5`)

- **Class(es):** `SOUND-FN`, `TYPE-ERASURE`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-rewrite/src/lang.rs:433-436`, `:682-705`, and `:1129-1138`
  - `compiler/crates/proofoven-rewrite/src/engine.rs:146-160`, `:448-466`, and `:796-803`
  - `compiler/crates/proofoven-prover/src/game_lower.rs:588-617` and `:2486-2525`
  ```rust
  // compiler/crates/proofoven-rewrite/src/lang.rs:433-436 — intersection instead of lattice join!
  let domain = match (a.domain, b.domain) {
      (Some(x), Some(y)) if x == y => Some(x),
      _ => None,
  };
  // compiler/crates/proofoven-rewrite/src/lang.rs:1129-1135 — leaks incidental `$t$` tag into De Bruijn binder!
  let suffix = orig_var
      .as_str()
      .rfind("$t$")
      .map(|idx| &orig_var.as_str()[idx..])
      .unwrap_or("");
  let canon_var = Symbol::from(format!("{prefix}{depth}{suffix}"));
  ```
- **Observed vs. Expected:**
  - *Distinct from Spec 16 `KI-01` (0-step alpha-equivalent game false `BURNT`) and `PC-01` (untyped width erasure):* Following the typed-domain guard work for `PC-01`, `by egg` suffers from three coupled completeness/soundness defects that cause `oven bake` to emit **`🔥 BURNT` (`exit 5`, claiming the theorem is falsified/broken)** on mathematically exact zero-TVD game identities:
    1. **E-Class Domain-Erasure Semilattice Bug (`Phase A`):** `CryptoLang::Zero` (`0`) has `domain = None` (`compiler/crates/proofoven-rewrite/src/lang.rs:702`), so `(xor m$t$b$128 0)` also has `inferred_domain = equal_bitvec([BitVec(128), None]) = None` (`compiler/crates/proofoven-rewrite/src/lang.rs:682`). When `rw_xor_zero` merges `(xor m$t$b$128 0)` into `m$t$b$128`'s e-class (`Some(BitVec(128))`), `CryptoAnalysis::merge_data` computes `match (Some(BitVec(128)), None) { _ => None }`, **permanently wiping `m`'s `BitVec(128)` domain across the entire e-class** and blocking `MaskElimGuard` (`compiler/crates/proofoven-rewrite/src/rules.rs:579-585`) from firing `rw_otp_mask_elim` on `(sample k $bits$128 (xor k m))`!
    2. **De Bruijn `alpha_normalize` Type-Suffix Asymmetry (`Phase B`):** When `Phase A` fails and `compiler/crates/proofoven-rewrite/src/engine.rs:146-160` retries on `alpha_normalize`, `G0` (which applies `xor` to `k`) tags `k` as `k$t$b$128` while `G1` (`return k`) leaves `k` untagged (`(sample k $bits$128 k)`). `alpha_norm_rec` (`compiler/crates/proofoven-rewrite/src/lang.rs:1129-1135`) copies the `$t$b$128` suffix onto the canonical De Bruijn name (`__b0$t$b$128` vs `__b1`), so after `find_alpha_permuted_match` (`compiler/crates/proofoven-rewrite/src/engine.rs:448-466`) permutes commuted binders, `alpha_equiv(&last_after, &rhs_expr)` returns `false` and crashes independent trace replay (`compiler/crates/proofoven-rewrite/src/engine.rs:796-803`) with `🔥 BURNT [E_PROVER_REWRITE_FAIL]`!
    3. **`Z(q)` / `Z_q` / `ZMod(q)` / `% q` Dialect Split-Brain:** In modular arithmetic, `normalize_canon_dist` (`compiler/crates/proofoven-prover/src/game_lower.rs:2486-2525`) and `normalize_sample_dist` (`compiler/crates/proofoven-prover/src/game_lower.rs:588-617`) omit both ProofOven's canonical runtime ring constructor `Z(257)` and the repair diagnostic's own suggested syntax `Z_257` (`◔ UNDERBAKED`, `exit 3`). Meanwhile, `ZMod(257)` is accepted by `game_lower` (`$zq$257`) but rejected at runtime (`[E_NAME_UNDEFINED] undefined identifier 'ZMod'`), and writing explicit `(k + m) % 257` over `ZMod(257)` **falsely burns (`🔥 BURNT [E_PROVER_REWRITE_FAIL]`, `exit 5`)** because `%` lowers without modular idempotence!
- **Reproduction:**
  ```oven
  // egg_domain_wipe_fn.oven
  level L3
  module EggDomainWipe(secparam lambda = 128):
    game G0_XorSelf:
      m <-$ Bits(128)
      k <-$ Bits(128)
      return k xor (m xor (k xor k))

    game G1_Unif:
      m <-$ Bits(128)
      k <-$ Bits(128)
      return k

    theorem valid_otp_after_cancel
      threat chosen-plaintext adversary (PPT)
      claim: G0_XorSelf === G1_Unif
      bound: 0
    proof:
      G0_XorSelf ~> G1_Unif by egg
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean egg_domain_wipe_fn.oven`
  - **Output (`exit 5`, `🔥 BURNT` on a zero-TVD identity):**
    ```text
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [274ms]] ==
    Proof & Bound Chain
      [🔥 BURNT] valid_otp_after_cancel  claimed=`0`  summed=`0`  (bound valid)
        ✗ failed G0_XorSelf ~> G1_Unif by egg | loss: 0
    Diagnostics
    [E_PROVER_REWRITE_FAIL] (error · 🔥 BURNT) direct game lowering failed to equate 'G0_XorSelf' and 'G1_Unif': extracted proof trace failed independent replay: trace end '(sample __b1 $bits$128 (sample __b0$t$b$128 $bits$128 __b0$t$b$128))' does not match rhs '(sample _v0$t$b$128 $bits$128 (sample k $bits$128 k))'
    ```
  - **Modular OTP Split-Brain Repro (`Z(257)` / `Z_257` -> `exit 3`; `ZMod(257)` with `(k + m) % 257` -> `exit 5`):**
    ```text
    [E_PROVER_REWRITE_FAIL] (error · 🔥 BURNT) direct game lowering failed to equate 'G0_Mod' and 'G1_Unif': e-graph saturated (17 nodes, 7 iters) without proving equivalence
    ```
- **Control (1-delta: replace `return k xor (m xor (k xor k))` with `return k xor m`, avoiding the `(xor m 0)` e-class merge):**
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean egg_domain_wipe_ctrl.oven`
  - **Output (`exit 0`, `◌ PROOFED`, Rust-Checked `proofoven-certcheck`):**
    ```text
    == ProofOven Bake [◌ PROOFED [247ms]] ==
      • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
      • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 1182 µs
      [◌ PROOFED] valid_otp_direct  claimed=`0`  summed=`0`  (bound valid)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-rewrite/src/lang.rs:433-436` (`CryptoAnalysis::merge_data` wiping `Some(dom)` to `None` when merged with polymorphic `0`/`1` expressions)
  - `compiler/crates/proofoven-rewrite/src/lang.rs:1129-1138` (`alpha_norm_rec` deriving binder suffix from `orig_var` string instead of `infer_dist_domain(expr, *dist)`)
  - `compiler/crates/proofoven-prover/src/game_lower.rs:588-617, 2486-2525` (`normalize_sample_dist` / `normalize_canon_dist` missing `Z(q)` and `Z_<q>`, and `% q` lacking `ZMod(q)` idempotence)
  - `compiler/crates/proofoven-prover/src/prover.rs` (mapping `E_PROVER_REWRITE_FAIL` unproved `by egg` obligations to `OvenVerdict::Burnt` `exit 5` instead of `OvenVerdict::Underbaked` `exit 3` when L1 `finite_verify` has NOT found a counterexample)
- **General Fix:** (1) Replace `Option<DomainType>` in `CryptoData` with an explicit 4-point flat lattice `DomainLattice { Unknown, Known(DomainType), Conflict }` where `Unknown.join(Known(d)) = Known(d)` and `Known(d1).join(Known(d2)) = Conflict` for `d1 != d2` (blocking rewrites on `Conflict` while preserving `Known(BitVec(128))` across `m xor 0 -> m`), (2) in `alpha_norm_rec`, derive canonical binder type suffixes deterministically from `infer_dist_domain(expr, *dist)` (`$bits$128` -> `$t$b$128`) rather than `orig_var`, (3) lower `Z(q)` and `Z_<q>` to `$zq$<q>` and fold `(x % q)` to `x` on `DomainType::ZMod(q)`, and (4) reserve `🔥 BURNT` (`exit 5`) for concretely falsified claims (`TVD > 0` witness), emitting `◔ UNDERBAKED` (`exit 3`) when bounded saturation fails to find a proof.

---

### `AUD-EST-01` — Statistical Bound Numerator Parser `split_base_pow` Truncates Multi-Factor Numerators at `^`, Rating 0-Bit Broken Bounds at `98.0 b ✓ OK` and Dropping Undefined Symbols

- **Class(es):** `SOUND-FP`, `FAIL-OPEN`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:1460-1474` and `:1553-1575`
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:1460-1474
  fn split_base_pow(s: &str) -> (&str, usize) {
      let mut depth = 0i32;
      for (i, ch) in s.char_indices().rev() {
          match ch {
              ')' | ']' | '}' => depth += 1,
              '(' | '[' | '{' => depth -= 1,
              '^' if depth == 0 => {
                  let base = s[..i].trim();
                  let exp = s[i + ch.len_utf8()..].trim().parse::<usize>().unwrap_or(1);
                  return (base, exp);
              }
              _ => {}
          }
      }
      (s.trim(), 1)
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** For a multi-user random-oracle bound `(q_H^2 * delta) / 2^lambda` with `q_H = 2^30`, `delta = 2^70`, and `lambda = 128`, the statistical loss is $(2^{30})^2 \cdot 2^{70} / 2^{128} = 2^{130} / 2^{128} = 4 \ge 1$, providing **`0.0` bits** of provable security (`⚠ BURNT (WEAK)` against a 90-bit target). Furthermore, if the bound contains an undefined variable `(q_H^2 * delta * UNBOUND_GHOST_VAR) / 2^lambda`, the estimator must reject it with `E_NAME_UNDEFINED` (`0.0 b`).
  - **Observed:** `eval_numer_expr` (`compiler/crates/proofoven-prover/src/estimator.rs:1553-1565`) calls `split_base_pow(numer.trim())` on the *entire* numerator string `"q_H^2 * delta * UNBOUND_GHOST_VAR"` **before** splitting on `+` or `*`! `split_base_pow` finds the top-level `^` after `q_H`, sets `base = "q_H"`, and parses `"2 * delta * UNBOUND_GHOST_VAR"` as `usize`, which fails and silently defaults via `.unwrap_or(1)` to **`pow = 1`**! That single bug:
    1. Drops the exponent `^2` (`2^60 -> 2^30`),
    2. Drops every factor/addend to the right of `^` (`* delta` = `2^70` vanishes!),
    3. Reclassifies the degree-3 term as `NumerShape::Linear` (`GroverBound`), and
    4. Completely hides `UNBOUND_GHOST_VAR` from `lookup_symbol_value`, reporting **`Provable: 98.0 b ✓ OK` (`exit 0`)** on a bound whose true probability is $\ge 4$!
- **Reproduction:**
  ```oven
  level L2
  module EstPowTrunc(secparam lambda = 128):
    game G0:
      x <-$ Bits(128)
      return x
    game G1:
      x <-$ Bits(128)
      return x

    theorem multiuser_rom_truncated
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: (q_H^2 * delta * UNBOUND_GHOST_VAR) / 2^lambda
    proof:
      G0 ~> G1 by admit | loss: (q_H^2 * delta * UNBOUND_GHOST_VAR) / 2^lambda

    refine multiuser_rom_truncated:
      profile: q_H = 2^30, delta = 2^70, lambda = 128
      target: classical 90 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain estimate est01_repro.oven`
  - **Output (`exit 0`, rated `98.0 b ✓ OK` with zero `E_NAME_UNDEFINED` errors):**
    ```text
    multiuser_rom_truncated  conditional on admitted hop G0 ~> G1  ·  Regime: Statistical-IT  ·  Metric: br-fixed
      Provable: 98.0 b  ·  Target: 90.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: LinearStat/q_H^2 * delta * UNBOUND_GHOST_VAR / 2^lambda
     q_H^2 * delta * UNBOUND_GHOST_VAR / 2^lambda   GroverBound   98.0 / 49.0   0.0 b   98.0 / 49.0   ✓ OK
    ```
- **Control (1-delta: write `(delta * UNBOUND_GHOST_VAR * q_H) / 2^lambda` without `^2` so `split_base_pow` finds no `^`):**
  - **Command:** `./compiler/target/release/oven --format plain estimate est01_ctl.oven`
  - **Output (`◔ UNDERBAKED`, `E_NAME_UNDEFINED`):**
    ```text
    == ProofOven Bit-Security Estimate [◔ UNDERBAKED] ==
      Provable: unverified (nominal 0.0 b)  ·  Target: 90.0 b
    [E_NAME_UNDEFINED] (error · ◔ UNDERBAKED) statistical term 'delta * UNBOUND_GHOST_VAR * q_H / 2^lambda' references undefined symbol 'UNBOUND_GHOST_VAR'
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:1460-1474, 1509-1575` (`split_base_pow`, `eval_base_term`, `eval_numer_expr` string-reparsing instead of AST evaluation, plus `unwrap_or(1)` on failed exponent parse)
- **General Fix:** Never re-parse `StatTerm::Pow2Ratio.numer` via ad-hoc string splitting (`split_base_pow`). Parse the numerator with `proofoven_syntax::parse_expr` (or store the structured `SymCoeff` multivariate polynomial directly in `StatTerm::Pow2Ratio`), evaluate the AST recursively with standard operator precedence (`+`/`-` -> `*` -> `^`), and fail closed (`E_REFINE_PARAM_MISMATCH`, `0.0 b`) on any unparseable exponent or unsupported operator.

---

### `AUD-EST-02` — `estimator.rs` Rates 2048-Bit Finite-Field `DDH(2048)` at `1024.0 b` (Pollard-Rho Instead of `~110.1 b` GNFS) and Certifies Bilinear `BDH(Curve.P256)` on Non-Pairing Curves

- **Class(es):** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:2468-2515`
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:2505-2513
  let nums = parse_numeric_args(&args);
  if let Some(bits) = nums.first().copied().filter(|b| *b >= 16.0) {
      return AssumptionEstimate {
          classical_bits: 0.5 * bits,
          quantum_bits: Some(0.0),
          label: format!("PollardRho/GGM({bits:.0}-bit)"),
          conditional_on: conditional,
          keyspace_cappable: false,
          unverified: false,
      };
  }
  ```
- **Observed vs. Expected:**
  1. **Finite-Field Diffie–Hellman `DDH(2048)` / `DLOG(2048)` (+914-Bit Overestimate):** In standard cryptographic notation (RFC 3526 / RFC 7919 MODP groups `ffdhe2048` and NIST SP 800-57 Part 1 Rev. 5, Table 2, p. 54 — directly parallel to ProofOven's own `RSA(2048)` notation), a numeric bit-length argument `2048` on `DDH(2048)` / `DLOG(2048)` denotes a 2048-bit prime-field multiplicative subgroup $\mathbb{F}_p^*$, whose classical discrete-logarithm hardness is governed by the **General Number Field Sieve** $L_p[1/3, (64/9)^{1/3}]$ (**~110.1–112 bits**, *below* a 128-bit target!). Even if a user intended an elliptic curve, no standardized 2048-bit prime-order elliptic curve exists. Yet `native_assumption_estimate` multiplies `0.5 * 2048 = 1024.0` bits (`PollardRho/GGM(2048-bit)`), overestimating classical security by **913.9 bits** and passing `128.0 b ✓ OK`! (Even `DDH(1024)` — RFC 2409 Oakley Group 2, broken at ~80 bits by Logjam / Adrian et al. CCS 2015 — is rated at **`512.0 b ✓ OK`**!)
  2. **Bilinear Pairing Assumptions on Non-Pairing Curves (`BDH(Curve.P256)`):** Bilinear assumptions (`BDH`, `BilinDDH`, `CoCDH`, `qSDH`) require an efficiently computable non-degenerate bilinear map $e : \mathbb{G}_1 \times \mathbb{G}_2 \to \mathbb{G}_T$ with low embedding degree $k$ (e.g., `BLS12-381` with $k = 12$, `BN254` with $k = 12$). NIST `Curve.P256`, `Curve.P384`, `Curve.P521`, and `Ristretto255` have astronomically large embedding degrees $k \approx q$ and **do not admit an efficiently computable cryptographic pairing**. Yet `native_assumption_estimate` maps every `AssumptionClass::GroupDlog` entry — including `BDH` — directly to `estimate_pollard_rho("Curve.P256") = 128.0 b ✓ OK` without checking whether the curve supports pairings!
- **Reproduction:**
  ```oven
  level L2
  module EstGroupPairingBugs(secparam lambda = 128):
    game G0:
      x <-$ Bits(128)
      return x
    game G1:
      x <-$ Bits(128)
      return x

    theorem ffdhe_2048_rated_1024b
      assuming DDH(2048)
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(DDH(2048))
    proof:
      G0 ~> G1 by admit | loss: Adv(DDH(2048))

    theorem bdh_on_non_pairing_p256
      assuming BDH(Curve.P256)
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(BDH(Curve.P256))
    proof:
      G0 ~> G1 by admit | loss: Adv(BDH(Curve.P256))
  ```
  - **Command:** `./compiler/target/release/oven --format plain estimate est02_repro.oven`
  - **Output (`exit 0`, `1024.0 b ✓ OK` and `128.0 b ✓ OK`):**
    ```text
    ffdhe_2048_rated_1024b  conditional on admitted hop G0 ~> G1  ·  Regime: Computational  ·  Metric: br-fixed
      Provable: 1024.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(2048)
     DDH(2048)   PollardRho/GGM(2048-bit)   1024.0 / 0.0      0.0 b            1024.0 / 0.0        ✓ OK

    bdh_on_non_pairing_p256  conditional on admitted hop G0 ~> G1  ·  Regime: Computational  ·  Metric: br-fixed
      Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: BDH(Curve.P256)
     BDH(Curve.P256)   PollardRho/GGM(P-256)   128.0 / 0.0       0.0 b            128.0 / 0.0         ✓ OK
    ```
- **Control (1-delta: `RSA(2048)` instead of `DDH(2048)`):**
  - **Command:** `./compiler/target/release/oven --format plain estimate est02_ctl.oven`
  - **Output (`exit 4`, `110.1 b ⚠ WEAK`):**
    ```text
    == ProofOven Bit-Security Estimate [⚠ BURNT (WEAK)] ==
      Provable: 110.1 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: RSA(2048)
     RSA(2048)   GNFS(2048)   110.1 / 0.0       0.0 b            110.1 / 0.0         ⚠ WEAK
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:582-624, 2468-2515` (`CurveInfo` lacks `pairing_friendly: bool`; numeric `DDH(bits)`/`DLOG(bits)`/`CDH(bits)` routes to `0.5 * bits` Pollard-rho instead of `min(0.5 * subgroup_bits, estimate_gnfs(field_bits))` or rejecting bare numeric arguments without an explicit `FFDHE` vs `PrimeOrderGroup` algebra declaration)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs` (static header checker accepts `BDH(Curve.P256)` without curve-capability mismatch)
- **General Fix:** Add `pairing_friendly: bool` to `CurveInfo` (`true` only for `BLS12-381`, `BN254`, and declared `PairingGroup` algebras) and split pairing assumptions (`BDH`, `BilinDDH`, `CoCDH`, `qSDH`) into `AssumptionClass::PairingGroup` so pairing assumptions on non-pairing curves emit `E_REFINE_PARAM_MISMATCH` (`0.0 b`). For bare numeric `DDH(bits)`/`DLOG(bits)` with `bits >= 512`, either evaluate finite-field GNFS `estimate_gnfs(bits)` (per NIST SP 800-57 FFDH) or reject ambiguous bare integers and require an explicit group descriptor (`FFDHE2048` vs `Curve.P256`).

---

### `AUD-EST-03` — Underdetermined Multivariate Quadratic (`m < n`) Estimator Penalizes Free Variables as Guessed Secrets Instead of Fixing $n - m$ Variables for Free (`mq.rs`)

- **Class(es):** `SOUND-FP`
- **Severity:** `HIGH`
- **Status:** `(read-only)` — audited in `compiler/crates/proofoven-estimators/src/mq.rs`; CLI `oven estimate --scheme mq-{128,192,256}` only exposes square $m = n$ presets (`190x190`, `280x280`, `372x372`), while library API `proofoven_estimators::mq::estimate_mq(&MqParams { n, m, q, .. })` accepts arbitrary `(n, m, q)` (used for UOV / Rainbow / MAYO-style underdetermined signature analysis).
- **Location:** `compiler/crates/proofoven-estimators/src/mq.rs:58-70` and `:158-218`
  ```rust
  // compiler/crates/proofoven-estimators/src/mq.rs:58-63
  if m <= n {
      n + 1
  }
  // and lines 183-197:
  while k < params.n {
      let rem_n = params.n - k;
      let (sub_c, sub_d) = wiedemann_xl_bits(rem_n, params.m, params.q);
      let c = (k as f64) * log2_q + sub_c + mw_overhead;
  ```
- **Observed vs. Expected:**
  - **Expected:** In an **underdetermined** Multivariate Quadratic system of $m$ equations in $n > m$ variables over $\mathbb{F}_q$ (such as Unbalanced Oil and Vinegar, Kipnis–Patarin–Goubin EUROCRYPT 1999; Thomae–Wolf PKC 2012, reducing further to $m - \lfloor n/m \rfloor + 1$ equations), an attacker seeking *a* solution (e.g., an MQ signature forgery) fixes $n - m$ variables to **arbitrary constants at zero guessing cost (`0` bits)** to obtain a determined $m \times m$ system (or smaller via Thomae–Wolf!), so the security of an underdetermined $(n, m, q)$ MQ system is **at most** the complexity of solving a square $(m, m, q)$ system! For example, $m = 20$ quadratic equations in $n = 200$ variables over $\mathbb{F}_{16}$ can be solved in milliseconds ($\le 45$ bits on the reduced $20 \times 20$ or $11 \times 11$ Thomae–Wolf system).
  - **Observed:** `estimate_mq` fails to project $n \leftarrow \min(n, m)$:
    1. In `exact_hilbert_d_reg` (`:72-117`), when $n > m$, the Hilbert series $(1 - t^2)^m / (1 - t)^n$ has strictly positive coefficients for all $d \le \max_d$ (`None`), falling through to line 59 (`if m <= n { n + 1 }`), setting `d_reg = 201` on `(n=200, m=20, q=16)` and inflating `wiedemann_xl_bits` to **>800 bits**!
    2. In `Hybrid F5` (`:183-197`), reducing `rem_n` down to `m = 20` charges `(n - m) * log2(q) = 180 * 4 = 720` bits of exponential variable-guessing penalty (`c = k * log2_q + sub_c`), and `Exhaustive / Grover` charges `n * log2_q = 800` bits! Thus a trivially broken 20-equation UOV system in 200 variables over $\mathbb{F}_{16}$ is estimated at **>750 bits classical security** instead of **<45 bits**!
- **Family Instances:**
  - `compiler/crates/proofoven-estimators/src/mq.rs:58-70, 119-135, 158-218` (`log2_macaulay_monomials` at line 133 also omits field-equation degree truncation $x_i^q = x_i$ for small $q > 2$ when $d \ge q$)
- **General Fix:** When $n > m$, reduce to the effective determined sub-system dimension $n_{\text{eff}} = m - \lfloor n / m \rfloor + 1, m_{\text{eff}} = n_{\text{eff}}$ (Thomae–Wolf PKC 2012; at minimum $n_{\text{eff}} = m$ by fixing $n - m$ variables for free with **zero** $q^{n-m}$ guessing multiplier), and cap per-variable exponents at $q - 1$ in `log2_macaulay_monomials` when $q > 2$ and $d \ge q$.

---

### `AUD-EST-04` — `keyspace.rs` & `assumption_resolve.rs` Inflate Zero-Entropy (`k xor k`), Sliced (`k[0..1]`), Self-Concatenated (`b || ... || b`), and `(pk, sk)` Tuple Keys to `128.0 b ✓ OK`

- **Class(es):** `SOUND-FP`, `TYPE-ERASURE`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-prover/src/keyspace.rs:68-77` (`eval_type_bits` on `TypeExpr::Tuple`)
  - `compiler/crates/proofoven-prover/src/keyspace.rs:276-312` (`expr_entropy_bits`)
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:63-71, 314-317` (`SchemeEntity::key_bits`, `collect_scheme_methods`)
  ```rust
  // compiler/crates/proofoven-prover/src/keyspace.rs:292-308
  Expr::Binary {
      op: BinOp::Concat,
      lhs,
      rhs,
  } => {
      let l = expr_entropy_bits(&lhs.node, samples, env, missing)?;
      let r = expr_entropy_bits(&rhs.node, samples, env, missing)?;
      Some(l + r)
  }
  Expr::Binary { op: BinOp::Xor, lhs, rhs } => {
      let l = expr_entropy_bits(&lhs.node, samples, env, missing)?;
      let r = expr_entropy_bits(&rhs.node, samples, env, missing)?;
      Some(l.max(r))
  }
  Expr::Unary { expr, .. } => expr_entropy_bits(&expr.node, samples, env, missing),
  Expr::Index { base, .. } | Expr::Slice { base, .. } => {
      expr_entropy_bits(&base.node, samples, env, missing)
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** By elementary min-entropy / Shannon data-processing inequality ($H_\infty(f(X)) \le H_\infty(X)$):
    1. $X \oplus X \equiv 0$ has **$0$ bits** of min-entropy ($1$ fixed all-zero key);
    2. A $w$-byte slice `X[a..b]` of a uniform byte string has at most **$8 \cdot \max(0, b - a)$ bits** of min-entropy (e.g., `k_full[0..1] || 0:120` has **$8$ bits** = $256$ keys);
    3. Repeating a single $8$-bit random variable $b$ sixteen times (`b || b || ... || b`) has **$H_\infty(b, b, \dots, b) = H_\infty(b) = 8$ bits** ($256$ keys, NOT $16 \times 8 = 128$ bits);
    4. For asymmetric `keygen() -> (PK, SK)`, the **public key `PK` is publicly known to the adversary** ($H_\infty(\text{SK} \mid \text{PK}) \le |\text{SK}|$), so `PK` bits must **never** be added to `SK` bits when computing the secret key-search floor!
    *(Note: Gate `G-A` §4.4 `S17-A-08` and §4.8 `DEEP-LAT-06`/`R4-IR-01/02` cover `is_key_param_name` renaming, `let`-bound intermediates, `0:128` literals, `const` widths, and multi-scheme scoping, whereas these four algebraic/tuple entropy-inflation bugs occur directly on tracked `Sample` variables and standard `keygen() -> (PK, SK)` signatures.)*
  - **Observed:**
    1. `BinOp::Xor` returns `l.max(r)` without checking disjoint support, rating `AES128.encrypt(key = k_full xor k_full, ...)` (**0 bits of entropy**) at **`128.0 b ✓ OK`** (+128.0 bits error).
    2. `Expr::Slice` / `Expr::Index` returns `expr_entropy_bits(&base.node, ...)`, ignoring slice bounds `[0..1]` and rating `AES128.encrypt(key = k_full[0..1] || 0:120, ...)` (**8 bits of entropy**) at **`128.0 b ✓ OK`** (+120.0 bits error).
    3. `BinOp::Concat` sums `l + r` without tracking consumed random variables, rating `b || b || ... || b` (**8 bits of entropy**) at **`128.0 b ✓ OK`** (+120.0 bits error).
    4. `collect_scheme_methods` pushes `keygen`'s full return type `(PK, SK)` into `key_ret_types`, and `eval_type_bits` sums all tuple elements (`pk_bits + sk_bits`). Thus a broken PKE with `keygen() -> (Bits(248), Bits(8))` (**only 8 bits of secret key `sk`!**) is rated at **`128.0 b ✓ OK` (`exit 0`)**, whereas shrinking only the *public* key `pk` from `Bits(248)` to `Bits(16)` drops `Provable` to `24.0 b` (`16 + 8`)!
- **Reproduction:**
  ```oven
  level L2

  module KeyspaceCleanRepro(secparam lambda = 128):
    assumption PRP(E):
      game Real:
        k <-$ Bits(128)
        return AES128.encrypt(key = k, pt = 0:128)
      game Ideal:
        r <-$ Bits(128)
        return r

    game G_SelfXor():
      k_full <-$ Bits(128)
      return AES128.encrypt(key = k_full xor k_full, pt = 0:128)

    game G_Slice1Byte():
      k_full <-$ Bits(128)
      return AES128.encrypt(key = k_full[0..1] || 0:120, pt = 0:128)

    game G_Repeat1Byte():
      b <-$ Bits(8)
      return AES128.encrypt(key = b || b || b || b || b || b || b || b || b || b || b || b || b || b || b || b, pt = 0:128)

    game G_Ideal():
      r <-$ Bits(128)
      return r

    theorem zero_entropy_self_xor
      assuming PRP(AES128)
      claim: G_SelfXor ~=_c G_Ideal
      bound: Adv(PRP(AES128))
    proof:
      G_SelfXor ~> G_Ideal by reduce PRP(AES128)

    theorem one_byte_slice
      assuming PRP(AES128)
      claim: G_Slice1Byte ~=_c G_Ideal
      bound: Adv(PRP(AES128))
    proof:
      G_Slice1Byte ~> G_Ideal by reduce PRP(AES128)

    theorem repeated_byte
      assuming PRP(AES128)
      claim: G_Repeat1Byte ~=_c G_Ideal
      bound: Adv(PRP(AES128))
    proof:
      G_Repeat1Byte ~> G_Ideal by reduce PRP(AES128)
  ```
  - **Command:** `./compiler/target/release/oven --format plain estimate est04_repro.oven`
  - **Output (`exit 0` — all three 0-bit and 8-bit keys certified at `128.0 b ✓ OK`):**
    ```text
    zero_entropy_self_xor  ...  Provable: 128.0 b  ·  Target: 128.0 b  ...  PRP(AES128)  128.0 / 64.0  ✓ OK
    one_byte_slice         ...  Provable: 128.0 b  ·  Target: 128.0 b  ...  PRP(AES128)  128.0 / 64.0  ✓ OK
    repeated_byte          ...  Provable: 128.0 b  ·  Target: 128.0 b  ...  PRP(AES128)  128.0 / 64.0  ✓ OK
    ```
- **Control (1-delta: pass `key = b` directly without self-concatenation, or shrink `pk` in `keygen() -> (Bits(248), Bits(8))` to `Bits(16)`):**
  - **Command:** `./compiler/target/release/oven --format plain estimate est04_ctl.oven`
  - **Output (`exit 4`, `⚠ BURNT (WEAK)`):** `[E_COMPLEX_BELOW_TARGET] theorem 'direct_8bit_caught' falls below target security: provable 8.0 b < target 128.0 b` (and `24.0 b < target 128.0 b` when `pk: Bits(16), sk: Bits(8)`).
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/keyspace.rs:292-308` (`expr_entropy_bits` `Concat`, `Xor`, `Index`, `Slice`)
  - `compiler/crates/proofoven-prover/src/keyspace.rs:234-247` (`merge_samples` assigning the full tuple distribution entropy `bits` to *each* element of `Pattern::Tuple(pats)`)
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:63-71, 314-317` (`SchemeEntity::key_bits` summing `(pk, sk)` tuple bits from `keygen`)
- **General Fix:** (1) Compute expression min-entropy over **bit-range provenance intervals** `BTreeMap<SampleVarId, IntervalSet>` rather than stateless `f64` recursion: `Slice[a..b]` restricts to an interval of width $8(b - a)$ (`Index` to $8$ bits), `Concat` takes the **union** of provenance intervals (so `b || b` has size $|b| = 8$, never $16$), and `Xor` cancels identical provenance intervals ($S_L \triangle S_R$, so `k xor k` has empty support $= 0.0$ bits!). (2) For asymmetric schemes (`PKE`, `KEM`, `Sig`) whose `keygen` returns a 2-tuple `(pk, sk)`, extract **only** the `sk` component (via `@roles(sk = ...)` or `decrypt`/`decaps`/`sign`'s secret-key parameter type, or the `sk` tuple slot) rather than summing `pk + sk`.

---

### `AUD-EST-05` — `sd.rs` `bjmm_attack` Violates Algorithmic Monotonicity (`BJMM > Stern` and Even `BJMM > Prange` Quantumly) on NIST Code-Based Presets

- **Class(es):** `SOUND-FP`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-estimators/src/sd.rs:117-120, 171-235`
  ```rust
  // compiler/crates/proofoven-estimators/src/sd.rs:117-120 (stern_attack)
  let extra = match metric {
      SecurityMetric::BrFixed => 0.0,
      SecurityMetric::MwWorkfactor => ((params.n as f64).max(2.0)).log2(),
  };
  ...
  // compiler/crates/proofoven-estimators/src/sd.rs:178-182 (bjmm_attack)
  let bit_ops = ((params.n as f64).max(2.0)).log2();
  let extra = match metric {
      SecurityMetric::BrFixed => bit_ops,
      SecurityMetric::MwWorkfactor => 1.5 * bit_ops,
  };
  ```
- **Observed vs. Expected:**
  - **Expected:** Becker–Joux–May–Meurer depth-2/3 representation-technique ISD (Becker, Joux, May, Meurer, *Decoding Random Binary Linear Codes in $2^{n/20}$: How $1 + 1 = 0$ Improves Information Set Decoding*, EUROCRYPT 2012, LNCS 7237, pp. 520–536) strictly generalizes Stern/Dumer ISD (setting depth 1 / $\varepsilon = 0, r_1 = 0$ recovers Stern) and Prange 1962 ($p = 0, \ell = 0$). Therefore, under any consistent cost metric, $\text{Cost}_{\text{BJMM}} \le \text{Cost}_{\text{Stern}} \le \text{Cost}_{\text{Prange}}$. In the official NIST Round 4 `HQC-128` and `BIKE-L1` specifications (Aragon et al. 2024, §5.2), classical BJMM ISD is the **tightest** attack (~`128 b`), improving on Stern/Dumer by ~`7 b`.
  - **Observed:** `bjmm_attack` violates algorithmic monotonicity across **all** NIST code-based presets (`mceliece-348864`, `bike-l1`, `hqc-128`):
    1. Under `BrFixed`, `stern_attack` charges `extra = 0.0` while `bjmm_attack` charges `extra = log2(n)` (`+11.8 b` on `mceliece-348864`, `+14.6 b` on `bike-l1`, `+15.1 b` on `hqc-128`);
    2. `bjmm_attack` forces `half_p >= 2` (`p >= 4`) and `l in (8..=max_l).step_by(4)` (excluding Stern's optimal `p = 2` regime for sparse weights $w \ll n$ in `BIKE-L1`/`HQC-128`) and sets `log2_l2 = 0.5 * log2_binom(k + l, p1)` without halved-support base lists $\binom{(k+\ell)/2}{p_2}$ or level-2 representation cancellation $\varepsilon_2$.
    Consequently, on `HQC-128`, `BJMM ISD` reports **`148.1 b` classical (`+12.6 b` HIGHER than `Stern/Dumer = 135.5 b` and `+8.7 b` HIGHER than `Lee-Brickell = 139.4 b`!)** and **`93.5 b` quantum (`+18.2 b` HIGHER than `Stern/Dumer = 75.3 b` and `+13.2 b` HIGHER than 1962 `Prange ISD = 80.3 b`!)**, causing `estimate_sd` to miss the ~7-bit BJMM improvement over Stern (`135.5 b` reported vs ~`128 b` actual BJMM cost).
- **Reproduction:**
  - **Command:** `./compiler/target/release/oven --format plain estimate --scheme hqc-128`
  - **Output (`exit 0`):**
    ```text
    Scheme     HQC-128  (family: Syndrome Decoding (ISD))
    Security   135.5 b classical / 75.3 b quantum  ·  Target: 128.0 b (br-fixed)
    Bottleneck Stern/Dumer ISD  ·  Status: ✓ MEETS TARGET
     Attack             Classical Bits   Quantum Bits   Beta   Notes
     Prange ISD         160.6 b          80.3 b         -      n=35338, k=17669, w=132
     Lee-Brickell ISD   139.4 b          83.8 b         -      optimal p=1
     Stern/Dumer ISD    135.5 b          75.3 b         -      optimal p=2, l=14
     BJMM ISD           148.1 b          93.5 b         -      depth-2 representation ISD, p=4, l=40
    ```
- **Control (1-delta: compare `stern_attack` vs `bjmm_attack` on `bike-l1` and `mceliece-348864`):**
  - **Command:** `./compiler/target/release/oven --format plain estimate --scheme bike-l1`
  - **Output:** Same inversion on `BIKE-L1` (`Stern = 137.2 b / 75.9 b` vs `BJMM = 148.2 b / 92.5 b > Prange quantum 80.9 b`) and `Classic-McEliece-348864` (`Stern = 140.3 b / 77.6 b` vs `BJMM = 141.1 b / 89.2 b > Prange quantum 81.0 b`).
- **Family Instances:**
  - `compiler/crates/proofoven-estimators/src/sd.rs:117-120` (`stern_attack` `BrFixed` `extra = 0.0` vs `bjmm_attack` `extra = log2(n)`)
  - `compiler/crates/proofoven-estimators/src/sd.rs:171-235` (`bjmm_attack` search bounds `half_p >= 2`, `l >= 8`, `max_l = 96`, and MMT-only `log2_l2 = 0.5 * log2_s1`)
  - `compiler/crates/proofoven-estimators/src/lpn.rs:124-137` (`isd_lpn_attack` inheriting `estimate_sd`'s miscalibrated BJMM floor)
- **General Fix:** Unify polynomial linear-algebra / list-access overhead across `prange_attack`, `lee_brickell_attack`, `stern_attack`, and `bjmm_attack` under each `SecurityMetric`, widen `bjmm_attack`'s parameter grid to include `half_p >= 1`, `l >= 0`, `eps1, eps2 >= 0` (so depth-1 $\varepsilon_1 = \varepsilon_2 = 0, r_1 = 0$ mathematically subsumes Stern/Dumer), and use BJMM's genuine depth-2/3 representation counts $R_1 = \binom{p}{p/2}\binom{k+\ell-p}{\varepsilon_1}$, $R_2 = \binom{p_1}{p_1/2}\binom{k+\ell-p_1}{\varepsilon_2}$ with base list size $\binom{(k+\ell)/2}{p_2}$ (and Kachigar–Tillich 2017 quantum walk exponents for `quantum_bits`).

---

### `AUD-EST-06` — *(Incomplete Spec 16 `ES-08` Fix)* `oven estimate --scheme` Prefix-Wildcard & `estimate_symmetric` Fail-Open Fallback Certify Broken `sha-0`, 80-Bit `present-80`, and 112-Bit `sha224`/`sha3-224` as `128.0 b ✓ MEETS TARGET`

- **Class(es):** `SOUND-FP`, `NAME-BASED`, `FAIL-OPEN`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-cli/src/estimate.rs:236-267` (`estimate_classical_fallback`)
  - `compiler/crates/proofoven-prover/src/estimator.rs:750-766` (`estimate_symmetric`)
  ```rust
  // compiler/crates/proofoven-cli/src/estimate.rs:236-243
  if norm.starts_with("aes")
      || norm.starts_with("sha")
      || norm.starts_with("chacha")
      || norm.starts_with("ascon")
      || norm.starts_with("present")
  {
      let (classical, q_bits, label) = estimate_symmetric(&norm, None);
  ```
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:750-758
  pub fn estimate_symmetric(name: &str, lambda_hint: Option<f64>) -> (f64, f64, &'static str) {
      let generic = |lambda_hint: Option<f64>| {
          let lam = lambda_hint.unwrap_or(128.0);
          (lam, 0.5 * lam, "GenericSymmetric/Grover")
      };
      let Some(canonical) = lookup_symmetric_catalog_id(name) else {
          return generic(lambda_hint);
      };
  ```
- **Observed vs. Expected:**
  - **Expected:** Spec 16 `ES-08` explicitly required eliminating prefix/substring family matching and fail-open `128.0 b` generic defaults so uncatalogued, weak, or broken primitives never satisfy a concrete 128-bit security target. In particular:
    1. **SHA-0** (FIPS 180, withdrawn in 1995; practical collisions in $2^{39}$ by Biham et al. EUROCRYPT 2005 and $2^{33.6}$ by Manuel–Peyrin FSE 2008) is cryptographically broken (`<= 33.6` bits).
    2. **PRESENT-80** (Bogdanov et al. CHES 2007, 80-bit key, 64-bit block cipher — explicitly matched by `norm.starts_with("present")` at `compiler/crates/proofoven-cli/src/estimate.rs:240`!) has at most **80-bit** classical key-search security ($40$-bit Grover quantum) and $32$-bit block birthday security, strictly below 128 bits.
    3. **SHA-224 / SHA3-224** (NIST FIPS 180-4 / FIPS 202, 224-bit digest) have **112-bit** classical collision resistance ($74.7$-bit BHT quantum), strictly below a 128-bit target.
    4. Unrecognized scheme names (e.g. `aes-fake-cipher`) must be rejected (`exit 1`), while genuinely catalogued primitives (`des`, `3des`, `md5`, `rc4`, `blake3`, `speck`) should resolve through `lookup_symmetric_catalog_id`.
  - **Observed:** When Spec 16 `ES-08` was fixed for theorem assumptions, `estimate_classical_fallback` (`compiler/crates/proofoven-cli/src/estimate.rs:236`) retained raw prefix matching (`starts_with("aes" | "sha" | "chacha" | "ascon" | "present")`) and `estimate_symmetric` (`compiler/crates/proofoven-prover/src/estimator.rs:755`) retained the fail-open `generic(None) -> (128.0, 64.0, "GenericSymmetric/Grover")` fallback whenever `lookup_symmetric_catalog_id` returns `None` (and `PRESENT` is not even in `primitives.rs`!). As a result:
    - `oven estimate --scheme sha-0` -> **`128.0 b classical / 64.0 b quantum · [✓ MEETS TARGET]` (`exit 0`)**;
    - `oven estimate --scheme present-80` -> **`128.0 b classical / 64.0 b quantum · [✓ MEETS TARGET]` (`exit 0`, +48 bits inflation)**;
    - `oven estimate --scheme sha224` and `--scheme sha3-224` -> **`128.0 b classical / 64.0 b quantum · [✓ MEETS TARGET]` (`exit 0`, +16 bits inflation across the 128-bit threshold)**;
    - `oven estimate --scheme aes-fake-cipher` -> **`128.0 b classical / 64.0 b quantum · [✓ MEETS TARGET]` (`exit 0`)**;
    - Meanwhile, catalogued `oven estimate --scheme des` / `3des` / `md5` / `rc4` fail with `exit 1` because they do not start with one of the five hardcoded prefixes!
- **Reproduction:**
  - **Commands:**
    ```bash
    ./compiler/target/release/oven --format plain estimate --scheme sha-0
    ./compiler/target/release/oven --format plain estimate --scheme present-80
    ./compiler/target/release/oven --format plain estimate --scheme sha224
    ```
  - **Output (all three return `exit 0` and `[✓ MEETS TARGET]`):**
    ```text
    == ProofOven PQC & Classical Security Estimator [✓ MEETS TARGET] ==
    Scheme     sha-0  (family: Symmetric)
    Security   128.0 b classical / 64.0 b quantum  ·  Target: 128.0 b (br-fixed)
    Bottleneck GenericSymmetric/Grover  ·  Status: ✓ MEETS TARGET

    == ProofOven PQC & Classical Security Estimator [✓ MEETS TARGET] ==
    Scheme     present-80  (family: Symmetric)
    Security   128.0 b classical / 64.0 b quantum  ·  Target: 128.0 b (br-fixed)
    Bottleneck GenericSymmetric/Grover  ·  Status: ✓ MEETS TARGET

    == ProofOven PQC & Classical Security Estimator [✓ MEETS TARGET] ==
    Scheme     sha224  (family: Symmetric)
    Security   128.0 b classical / 64.0 b quantum  ·  Target: 128.0 b (br-fixed)
    Bottleneck GenericSymmetric/Grover  ·  Status: ✓ MEETS TARGET
    ```
- **Control (1-delta: `--scheme sha-1`, which *is* present in `lookup_symmetric_catalog_id`):**
  - **Command:** `./compiler/target/release/oven --format plain estimate --scheme sha-1`
  - **Output (`exit 4`, `⚠ BURNT (WEAK)`):**
    ```text
    == ProofOven PQC & Classical Security Estimator [⚠ BURNT (WEAK)] ==
    Scheme     sha-1  (family: Symmetric)
    Security   63.0 b classical / 63.0 b quantum  ·  Target: 128.0 b (br-fixed)
    Bottleneck CollisionSearch(SHA1-BROKEN)  ·  Status: ⚠ BELOW TARGET
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-cli/src/estimate.rs:236-267` (`norm.starts_with("aes" | "sha" | "chacha" | "ascon" | "present")`)
  - `compiler/crates/proofoven-prover/src/estimator.rs:750-766` (`estimate_symmetric` fail-open `generic(lambda_hint)` fallback)
  - `compiler/crates/proofoven-prover/src/estimator.rs:703-705` (`estimate_pollard_rho` fail-open `(128.0, 0.0)` fallback on unknown curve names)
- **General Fix:** Remove prefix matching in `estimate_classical_fallback` and make `estimate_symmetric` / `estimate_pollard_rho` return `Option<(f64, f64, &'static str)>` keyed **exclusively** on exact resolved catalog entries (`lookup_symmetric_catalog_id` / `lookup_curve_exact`). Add explicit catalog entries for `PRESENT-80` (`80 / 40` bits), `PRESENT-128` (`128 / 64` bits), `SHA-0` (`Broken`, `33 / 16` bits), `SHA-224` / `SHA3-224` (`112 / 74` bits), and `SHA-384` / `SHA3-384` (`192 / 128` bits), and reject any unresolved `--scheme` name with `E_ESTIMATE_UNKNOWN_SCHEME` (`exit 1`).

---

### `AUD-EST-07` — Custom LWE Estimator (`eval_estimator_directive` / `estimate_lwe_params_core_svp`) Silently Discards Sample Count `m` and Binary/Ternary `secret_sigma`, Certifying `< 116.5 b` FHE Parameters at `132.3 b ✓ OK`

- **Class(es):** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:842-851` and `:2178-2197`
  - `compiler/crates/proofoven-estimators/src/lwe.rs:82-90` and `:256-305`
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:842-851 — hardcodes m = n_total and secret_sigma = sigma!
  fn estimate_lwe_params_core_svp(n_total: usize, q: u64, sigma: f64) -> (f64, f64, u32) {
      let params = proofoven_estimators::lwe::LweParams {
          n: n_total.max(16),
          q: q.max(3),
          sigma: sigma.max(0.5),
          m: n_total.max(16),
          secret_sigma: sigma.max(0.5),
          name: format!("LWE(n={n_total},q={q})"),
      };
  ```
- **Observed vs. Expected:**
  - *Distinct from Gate `G-A` §4.8 `DEEP-LAT-01` (`u32` `q` overflow), `DEEP-LAT-02` (`sigma` `0.5` clamp), and `DEEP-LAT-03` (`ES-02` override):* Standard FHE schemes (BFV, BGV, CKKS, TFHE; cf. HomomorphicEncryption.org Security Standard) use **binary or ternary secrets** ($\sigma_s \in \{0.5, \sqrt{2/3} \approx 0.816\}$) with Gaussian error $\sigma \approx 3.2$ and publish $m \ge 2n$ LWE samples via public/evaluation keys. Although `proofoven-estimators` (`compiler/crates/proofoven-estimators/src/lwe.rs:82-90, 182, 259`) already implements Bai–Galbraith secret-noise rebalancing ($\zeta = \sigma / \sigma_s = 6.4$) and Hybrid MITM over `LweParams { m, secret_sigma }`, `eval_estimator_directive` (`compiler/crates/proofoven-prover/src/estimator.rs:2178-2193`) **silently discards `m` and `secret_sigma` from `LWE(...)` directives** (and `compiler/crates/proofoven-syntax/src/parser.rs` rejects `m` and `secret_sigma` in `refine ... params:`), hardcoding `m = n` and `secret_sigma = sigma = 3.2`.
  - Even with $q = 2^{30} = 1{,}073{,}741{,}824$ (fitting cleanly in `u32` without overflow) and $\sigma = 3.2$ (above the `0.5` clamp), silently overwriting `secret_sigma = 0.5 -> 3.2` and `m = 2600 -> 1300` at `n = 1300` inflates the BKZ block size from $\beta = 399$ (**`116.5 b`**, below 128-bit target even before Hybrid MITM) to $\beta = 453$ (**`132.3 b ✓ OK`, `exit 0`, `+15.8 b` overestimation**).
- **Reproduction:**
  ```oven
  // r8_fhe_binary_fp.oven
  level L2
  assumption BinaryFHE_LWE:
    game Real:
      x <-$ Bits(128)
      return x
    game Ideal:
      x <-$ Bits(128)
      return x

  module FheDeclaredFp(secparam lambda = 128):
    game G0:
      x <-$ Bits(128)
      return x
    game G1:
      x <-$ Bits(128)
      return x

    theorem fhe_binary_lwe
      assuming BinaryFHE_LWE
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(BinaryFHE_LWE)
    proof:
      G0 ~> G1 by reduce BinaryFHE_LWE | loss: Adv(BinaryFHE_LWE)

    refine fhe_binary_lwe:
      estimators: BinaryFHE_LWE = LWE(n=1300, q=1073741824, sigma=3.2, m=2600, secret_sigma=0.5)
      target: classical 128 bits
  ```
  - **Command:** `./compiler/target/release/oven --format plain estimate r8_fhe_binary_fp.oven`
  - **Output (`exit 0`, falsely passes 128-bit classical target at `132.3 b ✓ OK`):**
    ```text
    Provable: 132.3 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: BinaryFHE_LWE
     BinaryFHE_LWE    LWE-CoreSVP(n=1300,q=1073741824,sigma=3.20,beta=453)   132.3 / 119.9   ✓ OK
    ```
- **Control (1-delta: reduce `n=1300` to `n=1200`, where even the inflated `secret_sigma = 3.2, m = n` model drops to `118.8 b < 128.0 b`):**
  - **Command:** `./compiler/target/release/oven --format plain estimate r8_fhe_ctrl.oven`
  - **Output (`exit 4`, `⚠ BURNT (WEAK)`):**
    ```text
    [E_COMPLEX_BELOW_TARGET] (error · ⚠ BURNT (WEAK)) theorem 'fhe_binary_lwe_weak_ctrl' falls below target security: provable 118.8 b < target 128.0 b (bottleneck: BinaryFHE_LWE)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:842-851` (`estimate_lwe_params_core_svp` hardcoding `m: n_total` and `secret_sigma: sigma`)
  - `compiler/crates/proofoven-prover/src/estimator.rs:774-787` (`estimate_mlwe_core_svp` hardcoding `m: d_lat` instead of searching up to optimal sample count $m_{\text{opt}}$ when unlimited/extra samples are available)
  - `compiler/crates/proofoven-prover/src/estimator.rs:2178-2197` (`eval_estimator_directive` ignoring `m` and `secret_sigma` keys and failing to reject unrecognized keys)
  - `compiler/crates/proofoven-syntax/src/parser.rs` (`refine` `params:` whitelist omitting `m` and `secret_sigma`)
- **General Fix:** Accept `m` and `secret_sigma` (plus `secret_distribution = binary | ternary | cbd(eta) | gaussian(s)`) in both `refine ... params:` and `eval_estimator_directive`, pass them directly to `LweParams { n, q, sigma, m, secret_sigma }`, default `m` when unspecified to `m_opt` upper-bounded by $\max(4n, \lceil 2n \log_2 q \rceil)$ so Primal/Dual lattice reduction is never artificially starved of optimal sub-lattice samples, and reject unknown directive keys instead of silently ignoring them.

---

### `AUD-EST-08` — Notion-Blind Symmetric/Hash Catalog Scoring (`estimate_catalogued_symmetric`) Certifies `CR(HMAC_SHA256)` at `128.0 b` Quantum Security (`exit 0`) While Falsely Burning 256-Bit Keyed `PRF(BLAKE3)` and Preimage `OWF(SHA256)` at `85.0 b` (`exit 4`)

- **Class(es):** `SOUND-FP`, `SOUND-FN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:741-767`
  - `compiler/crates/proofoven-ir/src/primitives.rs:857-885`, `:1007-1039`, and `:1351-1382`
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:741-747 — ignores security notion wrapper (CR vs PRF/OWF)!
  fn estimate_catalogued_symmetric(p: &PrimitiveInfo) -> (f64, f64, &'static str) {
      (
          p.classical_bits_num as f64,
          p.quantum_bits_num as f64,
          symmetric_label_for_primitive(p),
      )
  }
  ```
- **Observed vs. Expected:**
  - For a primitive with key length $k$ bits and output digest/tag length $n$ bits, concrete classical and quantum bit-security depend critically on the **security notion** being assumed:
    - **Collision Resistance (`CR`):** $n / 2$ classical (birthday) and $n / 3$ quantum under Brassard–Høyer–Tapp ($256 / 3 \approx 85.3\text{ b}$ for any 256-bit output, or $2n / 5 = 102.4\text{ b}$ under CNS17).
    - **One-Wayness / Preimage (`OWF`, `Preimage`) & Keyed `PRF` / `KDF` / `EUF_CMA`:** $n$ (or $k$) classical and $n / 2$ (or $k / 2$) quantum under Grover ($256\text{ b}$ classical / $128\text{ b}$ quantum for 256-bit `SHA256`, `SHA3_256`, and 256-bit keyed `BLAKE3` — the exact reason NIST FIPS 203/204/205 use SHA3-256/SHA-256 for 128-bit post-quantum security).
  - Instead, `PrimitiveInfo` stores only a **single** `(classical_bits_num, quantum_bits_num)` pair per primitive (`SHA256` / `SHA3_256` / `BLAKE3` = `(128, 85)`, `Poseidon2` = `(128, 64)`, `HMAC_SHA256` = `(128, 128)`), and `estimate_catalogued_symmetric` returns that fixed pair regardless of the outer assumption notion:
    1. **False Positive (`SOUND-FP`):** `CR(HMAC_SHA256)` (collision resistance of a 256-bit output) is certified at **`128.0 b ✓ OK` (`exit 0`)** under `target: quantum 128 bits`, exceeding the $85.3\text{ b}$ BHT quantum collision bound by `+42.7 b` (and `HMAC_SHA256` doesn't even declare `CapTag::CollisionResistant` in `compiler/crates/proofoven-ir/src/primitives.rs:1357-1365`).
    2. **False Negative (`SOUND-FN`):** `PRF(BLAKE3)` (256-bit keyed BLAKE3 PRF/MAC, whose own catalog text at `compiler/crates/proofoven-ir/src/primitives.rs:1007-1008, 1036` declares `CapTag::Prf`, `key_bits: 256`, and `"256 bits (preimage & PRF) / 128 bits (Grover preimage)"`) and `OWF(SHA256)` / `OWF(SHA3_256)` are scored with `CollisionSearch(128-bit)` (`128.0 / 85.0`) and **falsely burned (`⚠ BURNT (WEAK)`, `exit 4`)** under `target: quantum 128 bits` (and under `target: classical 192 bits` or `256 bits`)!
- **Reproduction:**
  ```oven
  // r8_cr_hmac_fp.oven (Part A: SOUND-FP) & r8_blake3_prf_fn.oven (Part B: SOUND-FN)
  level L2
  module NotionBlindHashEst(secparam lambda = 128):
    game G0:
      x <-$ Bits(128)
      return x
    game G1:
      x <-$ Bits(128)
      return x

    theorem cr_hmac_quantum
      assuming CR(HMAC_SHA256)
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(CR(HMAC_SHA256))
    proof:
      G0 ~> G1 by reduce CR(HMAC_SHA256) | loss: Adv(CR(HMAC_SHA256))
    refine cr_hmac_quantum:
      target: quantum 128 bits

    theorem blake3_keyed_prf_pq
      assuming PRF(BLAKE3)
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(PRF(BLAKE3))
    proof:
      G0 ~> G1 by reduce PRF(BLAKE3) | loss: Adv(PRF(BLAKE3))
    refine blake3_keyed_prf_pq:
      target: quantum 128 bits
  ```
  - **Commands & Verbatim Outputs:**
    - `./compiler/target/release/oven --format plain estimate r8_cr_hmac_fp.oven` (`exit 0`, **`SOUND-FP`**):
      ```text
      Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: CR(HMAC_SHA256)
       CR(HMAC_SHA256)   CataloguedSymmetric/Grover   128.0 / 128.0   0.0 b   128.0 / 128.0   ✓ OK
      ```
    - `./compiler/target/release/oven --format plain estimate r8_blake3_prf_fn.oven` (`exit 4`, **`SOUND-FN`**):
      ```text
      Provable: 85.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(BLAKE3)
       PRF(BLAKE3)   CollisionSearch(128-bit)   128.0 / 85.0   0.0 b   128.0 / 85.0   ⚠ WEAK
      [E_COMPLEX_BELOW_TARGET] (error · ⚠ BURNT (WEAK)) theorem 'blake3_keyed_prf_pq' falls below target security: provable 85.0 b < target 128.0 b (bottleneck: PRF(BLAKE3))
      ```
- **Control (1-delta: replace `CR(HMAC_SHA256)` with `CR(SHA256)` -> `85.0 b ⚠ WEAK`, `exit 4`; replace `PRF(BLAKE3)` with `PRF(HMAC_SHA256)` -> `128.0 b ✓ OK`, `exit 0`):**
  - **Control Command:** `./compiler/target/release/oven --format plain estimate r8_hmac_prf_ctrl.oven`
  - **Control Output (`exit 0`):**
    ```text
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(HMAC_SHA256)
     PRF(HMAC_SHA256)   CataloguedSymmetric/Grover   128.0 / 128.0   0.0 b   128.0 / 128.0   ✓ OK
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:741-767` (`estimate_catalogued_symmetric` / `estimate_symmetric` ignoring outer notion `CR` vs `OWF`/`Preimage`/`PRF`/`KDF`/`MAC`)
  - `compiler/crates/proofoven-ir/src/primitives.rs:883-884, 960-961, 1036-1037, 1340-1341, 1380-1381` (single scalar `classical_bits_num` / `quantum_bits_num` conflating collision and preimage/PRF security)
- **General Fix:** Parameterize catalog symmetric/hash estimation by `(PrimitiveInfo, SecurityNotion)`: check `p.caps` compatibility first (rejecting `CR(HMAC_SHA256)` or `PRF(SHA256)` when the primitive lacks `CapTag::CollisionResistant` / `CapTag::Prf`), compute collision notions (`CR`) from `tag_or_out_bits` ($n/2$ classical, $\lfloor n/3 \rfloor$ BHT quantum under `BrFixed` or $2n/5$ CNS17 under `MwWorkfactor`), and compute preimage/keyed notions (`OWF`, `Preimage`, `SecondPreimage`, `PRF`, `KDF`, `EUF_CMA`) from `key_bits` / `tag_or_out_bits` ($256\text{ b}$ classical, $128\text{ b}$ Grover quantum for `SHA256`, `SHA3_256`, and keyed `BLAKE3`).

---

### `AUD-LAT-01` — `Lattice.cvp_exact` and `Lattice.cvp` Normalize GSO Norms by Orthogonal Target Distance ($m < d$), Silently Returning Wrong Closest Vectors With Zero Warnings

- **Class(es):** `SOUND-FN`, `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-lattice/src/enum_svp.rs:285-365` (and `compiler/crates/proofoven-lattice/src/lll.rs:590-655` for `babai_nearest_plane`)
  ```rust
  // compiler/crates/proofoven-lattice/src/enum_svp.rs:285-310 and 359-363
  let ref_dist_sq = best_dist_sq.clone();
  ...
  for i in 0..n {
      rel_norm_sq[i] = norm_sq_over_bigint(&gso, i, &ref_dist_sq);
      ...
  }
  let ortho_rel_sq = (1.0 - proj_sq_sum).max(0.0);
  let mut bound = 1.0 + 1e-7;
  ...
  let bnorm = rel_norm_sq[idx];
  if !bnorm.is_finite() || bnorm <= 1e-300 {
      return;
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** For a rank-$n$ lattice $L \subset \mathbb{Z}^d$ embedded in ambient dimension $d > n$ and any target $t = t_\parallel + t_\perp \in \mathbb{Z}^d$ (with $t_\parallel \in \text{span}_\mathbb{R}(L)$ and $t_\perp \perp \text{span}_\mathbb{R}(L)$), Pythagoras' theorem gives $\|v - t\|_2^2 = \|v - t_\parallel\|_2^2 + \|t_\perp\|_2^2$ for every $v \in L$. Thus the closest lattice vector $\arg\min_{v \in L} \|v - t\|_2$ depends **solely on $t_\parallel$** and is invariant under changing $t_\perp$! For $L_2 = \mathcal{L}([-5, 7, 0], [5, 8, 0]) \subset \mathbb{Z}^3$ and $t = [1, 5, t_3]$, the unique closest vector in $L_2$ for **every** $t_3 \in \mathbb{Z}$ is $v^* = [5, 8, 0]$ ($\|(5,8) - (1,5)\|_2^2 = 4^2 + 3^2 = 25 < 1^2 + 5^2 = 26 = \|(0,0) - (1,5)\|_2^2$).
  - **Observed:** `cvp_enum` divides every in-span GSO squared norm $\|b_i^*\|_2^2$ by the *total* 3D distance `ref_dist_sq` $= \|t_\parallel - v_{\text{Babai}}\|_2^2 + t_3^2$:
    1. When $t_3 = 2^{520}$, `ref_dist_sq` $\approx 2^{1040}$, so `rel_norm_sq[idx]` $< 2^{-1030} < 10^{-300}$. On the **very first DFS call**, `if !bnorm.is_finite() || bnorm <= 1e-300 { return; }` aborts enumeration immediately with `budget_hit = false` (**zero warnings!**) and silently returns Babai's suboptimal vector `[0, 0, 0]` instead of `[5, 8, 0]`!
    2. Even for a 30-bit coordinate $t_3 = 10^9$, `proj_sq_sum` $\approx 26 / 10^{18} < 2^{-53}$ vanishes in `1.0 - proj_sq_sum == 1.0`, while `bound = 1.0 + 1e-7` creates a $10^{-7} \cdot 10^{18} = 10^{11}$ phantom radius (`radius > 30,000`), exhausting all `50,000` enumeration nodes on a 2-vector lattice and returning `[0, 0, 0]`!
    3. At $t_3 = 2^{1010}$, `Lattice([[1, 0]]).cvp([42, 2^1010])` also underflows in `babai_nearest_plane` and returns `[0, 0]` instead of `[42, 0]`.
- **Reproduction:**
  ```oven
  L2 = Lattice([[10, 1, 0], [5, 8, 0]]).lll()
  v_bad = L2.cvp_exact([1, 5, 2^520])
  print("520-bit ortho cvp_exact:", v_bad)
  assert(v_bad == [5, 8, 0])
  ```
  - **Command:** `./compiler/target/release/oven --format plain roast lat01_repro.oven`
  - **Output (`exit 1` — returns `[0, 0, 0]` with zero warnings):**
    ```text
    error: assertion failed (left: [0, 0, 0] == right: [5, 8, 0])
    ```
- **Control (1-delta: `t_3 = 0` instead of `2^520`):**
  - **Command:** `./compiler/target/release/oven --format plain roast lat01_ctl.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Roast [[268.4ms]] ==
    in-plane cvp_exact: [5, 8, 0]
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-lattice/src/enum_svp.rs:285-375` (`cvp_enum` normalizing by `ref_dist_sq` instead of in-span projected residual norm, plus silent `bnorm <= 1e-300` return without setting `*budget_hit = true`)
  - `compiler/crates/proofoven-lattice/src/lll.rs:590-655` (`babai_nearest_plane` `vec_to_scaled_f64(&residual)` dominated by `r_perp` when $n < d$, losing mantissa precision on in-span coordinates once $\|r_\perp\| / \|r_\parallel\| > 2^{53}$)
- **General Fix:** Before running Babai nearest-plane or Fincke–Pohst enumeration, project `r_target` onto $\text{span}_\mathbb{Q}(B)$ (or compute exact/high-precision inner products $\langle r_{\text{target}}, b_i \rangle$ directly from the Gram matrix $G = B B^T$ and vector $w_i = \langle t, b_i \rangle \in \mathbb{Z}$, which depend *only* on $t_\parallel$ and completely eliminate $t_\perp$!). Normalize Fincke–Pohst radii strictly by the **in-span** squared residual $\|r_\parallel\|_2^2 = \sum_{i=0}^{n-1} y_i^2 \|b_i^*\|_2^2$, and set `*budget_hit = true` whenever precision guards abort a branch early.

---

### `AUD-CA-01` — Stage 2 Cipher Falsifier (`proto_falsify.rs`) Attacks Internal Non-Cipher Helper Methods (`🔥 BURNT` False Positives on AES Schemes) While Skipping All 3+-Parameter Nonce-Based `encrypt(key, nonce, pt)` Ciphers

- **Class(es):** `SOUND-FP`, `SOUND-FN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2726-2745` (and 2-parameter arity gates across `probe_bounded_bruteforce_eval` / `probe_ecb_eval`)
  ```rust
  // compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2726-2745
  if let Some(sc) = &cand.scheme {
      if let Some(kind) = sc.kind
          && !matches!(kind, SchemeKind::SymEnc | SchemeKind::BlockCipher)
      {
          continue;
      }
      if matches!(
          cand.method_role(),
          Some(
              "keygen"
                  | "encapsulate"
                  | "decapsulate"
                  | "sign"
                  | "verify"
                  | "tag"
                  | "hash"
                  | "encode"
                  | "decode"
          )
      ) {
          continue;
      }
  }
  ```
- **Observed vs. Expected:**
  1. **False Positive (`SOUND-FP`) on Secure Schemes With Internal Helper Functions:** Any private/internal helper `fn` inside a `scheme S is BlockCipher:` or `scheme S is SymEnc:` block (such as `feistel_round_helper`, `xor_domain_mask`, or `frame_header`) has `cand.method_role() == None`. Because `matches!(None, Some("keygen" | ...))` evaluates to `false`, `analyze_cipher_functions_via_eval` treats **every internal helper function** as if it were the scheme's top-level `encrypt` oracle, runs 1-round Feistel (`[BRK-21]`), brute-force (`[BRK-22]`), linear (`[BRK-23]`), and ECB (`[BRK-ECB]`) probes on the helper in isolation, and calls `tag_scheme_witness(cand, &mut w)` to burn the enclosing `AES128` / `AES_GCM` scheme as **`🔥 BURNT` (`✓ VERIFIED (re-executed)`, `exit 5`)**!
  2. **False Negative (`SOUND-FN`) on All 3+-Argument Nonce-Based `SymEnc` Ciphers:** Conversely, `probe_bounded_bruteforce_eval` (`[BRK-22]`), `probe_structural_linear_eval` (`[BRK-23]`), and `probe_ecb_eval` (`[BRK-ECB]`) restrict execution to 2-argument `(key, pt)` signatures. Any nonce-based `SymEnc` scheme `encrypt(key: Bits(1), nonce: Bits(96), pt: Bytes)` (3 arguments — the standard signature of nonce-based symmetric encryption!) is silently skipped by every cipher probe: a `SymEnc` scheme with a **1-bit key** (`|K| = 2`, trivially broken in 2 offline trial decryptions) passes `oven attack` with `NO WITNESS` (`exit 0`) and passes Stage 2 of `oven bake` with `0 verified attack witnesses found`!
- **Reproduction A (False `🔥 BURNT` on Secure `AES128` BlockCipher With Unused Helper):**
  ```oven
  level L2
  secparam lambda = 128

  scheme SecureAESBlock is BlockCipher:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k

    fn feistel_round_helper(l: Int, r: Int, f: Fn(Int) -> Int) -> (Int, Int):
      return (r, l xor f(r))

    fn encrypt(key: Bits(128), pt: Bits(128)) -> Bits(128):
      return AES128.encrypt(key = key, pt = pt)

    fn decrypt(key: Bits(128), ct: Bits(128)) -> Bits(128):
      return AES128.decrypt(key = key, ct = ct)

  theorem aes_block_is_prp
    threat chosen-plaintext adversary (PPT)
    claim: SecureAESBlock is PRP
    bound: 1 / 2^128
  proof:
    admit
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean ca01_fp_repro.oven`
  - **Output (`exit 5` — falsely burns `SecureAESBlock`):**
    ```text
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [300ms]] ==
    Defect #1 · [BRK-21] Distinguisher · target `feistel_round_helper` · ✓ VERIFIED (re-executed)
      Summary: 1-round Feistel cipher `feistel_round_helper` broken via proofoven-eval 1-query CPA distinguisher ... Target scheme: `SecureAESBlock`, kind BlockCipher
    ```
- **Control A (1-delta: delete unused `feistel_round_helper`):**
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean ca01_fp_ctl.oven`
  - **Output (`exit 2` `◐ PAR-BAKED`, `0 verified attack witnesses found`).**
- **Reproduction B (False `NO WITNESS` on 1-Bit-Key 3-Arg Nonce `SymEnc`):**
  ```oven
  level L2
  secparam lambda = 128

  scheme BrokenOneBitGCM is SymEnc:
    fn keygen() -> Bits(1):
      k <-$ Bits(1)
      return k

    fn encrypt(key: Bits(1), nonce: Bits(96), pt: Bytes) -> Bytes:
      k128 = if key == 1 then hex"11111111111111111111111111111111" else hex"22222222222222222222222222222222"
      (body, tag) = AES_GCM.encrypt(key = k128, nonce = nonce, pt = pt, aad = hex"")
      return tag || body

    fn decrypt(key: Bits(1), nonce: Bits(96), ct: Bytes) -> Bytes:
      k128 = if key == 1 then hex"11111111111111111111111111111111" else hex"22222222222222222222222222222222"
      tag = ct[0..16]
      body = ct[16..len(ct)]
      return AES_GCM.decrypt(key = k128, nonce = nonce, ct = body, tag = tag, aad = hex"")

  theorem one_bit_gcm_cpa
    threat chosen-plaintext adversary (PPT)
    claim: BrokenOneBitGCM is IND_CPA
    bound: 1 / 2^128
  proof:
    admit
  ```
  - **Command:** `./compiler/target/release/oven --format plain attack ca01_fn_repro.oven`
  - **Output (`exit 0` — misses 1-bit key completely):**
    ```text
    == ProofOven Attack [NO WITNESS [281ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    ```
- **Control B (1-delta: drop `nonce` parameter to 2-arg `encrypt(key: Bits(1), pt: Bits(128))`):**
  - **Command:** `./compiler/target/release/oven --format plain attack ca01_fn_ctl.oven`
  - **Output (`exit 5` — catches 1-bit key via `[BRK-22]`):**
    ```text
    == ProofOven Attack [🔥 BURNT [246ms]] ==
    Defect #1 · [BRK-22] KeyRecovery · target `encrypt` · ✓ VERIFIED (re-executed)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2726-2745` (`cand.method_role()` exclusion blacklist instead of `Some("encrypt" | "decrypt")` whitelist)
  - `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2825-2895` (`probe_bounded_bruteforce_eval`, `probe_structural_linear_eval`, `probe_ecb_eval` 2-parameter assumption)
- **General Fix:** For candidates belonging to a `scheme` (`cand.scheme.is_some()`), restrict cipher-level distinguisher/key-recovery probes strictly to `matches!(cand.method_role(), Some("encrypt" | "decrypt"))` so internal helper functions are never misattributed as the scheme's outer cipher. Extend `probe_bounded_bruteforce_eval` and `probe_ecb_eval` to support `3..=4`-parameter `SymEnc` methods by binding `key`, `msg`/`pt`, `nonce`/`iv`, and `aad` via `SchemeInfo` inferred parameter roles (sampling fresh random `nonce`/`aad` values on each trial query and passing the same `(nonce, aad)` when testing candidate keys).

---

### `AUD-CA-02` — `UnderConstrainedCircuitDetector` (`zk_detectors.rs`) Unconditionally Flattens `if`/`else` Branches Into Contradictory Constraints Over Hardcoded `F_65537`

- **Class(es):** `SOUND-FP`, `HARDCODED`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2814-2836` and `:2042-2066`
  ```rust
  // compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2814-2836
  Stmt::If {
      cond,
      then_branch,
      else_branch,
  } => {
      collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
      collect_circuit_info(
          then_branch, ..., constraint_exprs, ...
      );
      if let Some(eb) = else_branch {
          collect_circuit_info(
              eb, ..., constraint_exprs, ...
          );
      }
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** In a circuit/relation using conditional selection `if pub_sel == 0: verify pub_out == priv_a else: verify pub_out == priv_a + 10` (equivalent to the standard R1CS mux constraint `(1 - pub_sel) * (pub_out - priv_a) + pub_sel * (pub_out - priv_a - 10) == 0` alongside boolean constraint `pub_sel * (pub_sel - 1) == 0`), the two branches are **mutually exclusive**: `(pub_sel = 0, priv_a = 7, pub_out = 7)` and `(pub_sel = 1, priv_a = 7, pub_out = 17)` are both valid satisfying assignments, and `priv_a` is uniquely determined for every valid public input!
  - **Observed:** `collect_circuit_info` pushes `constraint_exprs` from **both** `then_branch` and `else_branch` unconditionally into a single conjunctive linear system (`pub_out - priv_a == 0` **AND** `pub_out - priv_a == 10`) without guarding either equation by `cond` / `¬cond`! `solve_linear_fp_system` over hardcoded `F_65537` subtracts the two rows to derive `0 == 10 (mod 65537)` and reports a **false positive `[E_ZK_OVERCONSTRAINED_INCONSISTENT]` marked `re-executed` (`exit 5`)**, falsely claiming `"no valid witness exists"`.
  - *(Note: In the same detector, custom prime field types written in ProofOven's canonical `F(p)` syntax, e.g. `F(17)` or `F(2147483647)`, are also ignored when selecting the RREF prime, falling back to hardcoded `65537`.)*
- **Reproduction:**
  ```oven
  level L2

  fn selector_circuit(pub_sel: F_p, pub_out: F_p, priv_a: F_p) -> Bool:
    verify pub_sel * (pub_sel - 1) == 0
    if pub_sel == 0:
      verify pub_out == priv_a
    else:
      verify pub_out == priv_a + 10
    return true
  ```
  - **Command:** `./compiler/target/release/oven --format plain attack --pillar zk ca02_repro.oven`
  - **Output (`exit 5` — false `re-executed` contradiction claim on satisfiable circuit):**
    ```text
    == ProofOven Attack [FINDINGS DETECTED [227ms]] ==
    Result  ATTACK FOUND & RE-EXECUTED WITHIN MODEL (1 finding(s))
      #1: [E_ZK_OVERCONSTRAINED_INCONSISTENT | error | under_constrained_zk | zk | re-executed] target=`selector_circuit` — Circuit `selector_circuit` is over-constrained / inconsistent over F_65537 (DoS completeness bug): sparse Gauss-Jordan RREF (rank = 1) derived contradiction 0 == 10 (mod 65537); no valid witness exists.
    ```
- **Control (1-delta: write the equivalent arithmetic mux `verify pub_out == priv_a + 10 * pub_sel`):**
  - **Command:** `./compiler/target/release/oven --format plain attack --pillar zk ca02_ctl.oven`
  - **Output (`exit 0`):**
    ```text
    == ProofOven Attack [NO WITNESS [225ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2793-2795, 2814-2849` (`Stmt::If`, `Stmt::Match`, and `Stmt::For`/`While`/`Loop` all push branch/arm constraints unconditionally into `constraint_exprs` and overwrite `local_exprs`)
  - `compiler/crates/proofoven-cli/src/bake.rs:6465-6520` (`run_ac4_zk_audit` similarly hardcodes `prime = BigInt::from(65537u64)` and flattens statements)
- **General Fix:** Path-condition every constraint collected inside `Stmt::If` / `Stmt::Match`: either lower `if b == 0: C_1 else: C_2` via path-splitting / indicator polynomials (checking consistency per reachable branch rather than taking their conjunction!), or mark path-sensitive constraints as non-linear/Unknown rather than asserting a `re-executed` UNSAT contradiction from mutually exclusive arms. Resolve `F(p)` / `Z(p)` / `Field(p)` parameter types via `type_canon.rs` instead of defaulting to `65537`.

---

### `AUD-CA-03` — Non-SSA Variable Reassignment (`acc = acc + wit_w2` / `x = x + 1`) Causes Algebraic Self-Cancellation in Both `Pillar 6.4b AC4` and `Tier-1 RREF` ZK Circuit Verifiers

- **Class(es):** `SOUND-FP`, `SOUND-FN`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-cli/src/bake.rs:6398-6406` (`extract_circuit_polys`)
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2789-2804` (`collect_circuit_info`)
  ```rust
  // compiler/crates/proofoven-cli/src/bake.rs:6398-6406
  Stmt::Assign {
      pattern: Pattern::Ident(var),
      value,
      ..
  } => {
      if let Some(vp) = expr_to_fp_poly(&value.node, prime) {
          polys.push(FpPoly::var(var.clone(), prime.clone()).sub(&vp));
      } else {
          non_poly_stmts += 1;
      }
  }
  ```
  ```rust
  // compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2793-2795
  if let Pattern::Ident(name) = pattern {
      local_exprs.insert(name.clone(), value.node.clone());
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** Sequential imperative assignments in a ZK circuit function (`acc = wit_w1; acc = acc + wit_w2; assert(acc == pub_sum)`) must be converted to **Static Single Assignment (SSA)** form (`acc_0 = wit_w1; acc_1 = acc_0 + wit_w2; assert(acc_1 == pub_sum)`) before emitting polynomial constraints over $\mathbb{F}_p$. Without SSA renaming, translating `x = f(x)` directly into $x - f(x) = 0$ conflates pre-state $x_0$ and post-state $x_1$, destroying circuit semantics!
  - **Observed:** Both ZK verifiers fail to SSA-rename reassigned local variables:
    1. **False-Safe `✓ Unique Witness` (`CRITICAL` FN):** On the under-constrained split circuit `acc = wit_w1; acc = acc + wit_w2; assert(acc == pub_sum); assert(wit_w1 + wit_w2 == pub_sum)` (whose true semantics is the single equation `wit_w1 + wit_w2 == pub_sum`, admitting **$p = 65{,}537$ colliding witness pairs** `(wit_w1, pub_sum - wit_w1)`!), `extract_circuit_polys` emits `acc - wit_w1 = 0` AND `acc - (acc + wit_w2) = 0`. In `FpPoly::sub`, `acc - acc` cancels algebraically to **`-wit_w2 = 0` (`wit_w2 = 0`)**, fabricating a nonexistent constraint that pins `(wit_w1, wit_w2) = (pub_sum, 0)`! Simultaneously, `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2794` overwrites `local_exprs["acc"]` with self-referential `acc + wit_w2` (erasing `wit_w1`), so Tier-1 RREF treats `assert(acc == pub_sum)` and `assert(wit_w1 + wit_w2 == pub_sum)` as rank-2 independent equations! `oven attack --pillar zk` exits **`0`** (`NO ATTACK FOUND WITHIN MODEL`) and prints **`✓ broken_split2 — AC4 linear-first verified unique witness over F_65537`**!
    2. **False-UNSAT (`HIGH` FP):** Conversely, on the 100% valid, uniquely-determined circuit `x = pub_in; x = x + 1; assert(wit_w == x)` (which uniquely determines `wit_w = pub_in + 1`), `x - (x + 1) = 0` simplifies to **`-1 = 0 (mod 65537)`**, causing AC4 to falsely burn the circuit with **`✗ valid_inc — AC4 linear-first certified OVER-CONSTRAINED UNSAT` (`exit 5`)**!
- **Reproduction (Both False-Unique Bypass & False-UNSAT):**
  ```oven
  level L2

  module ZkNonSsaBothBypass:
    @zk_circuit
    fn broken_split2(pub_sum: Int, wit_w1: Int, wit_w2: Int):
      acc = wit_w1
      acc = acc + wit_w2
      assert(acc == pub_sum)
      assert(wit_w1 + wit_w2 == pub_sum)
  ```
  - **Command:** `./compiler/target/release/oven --format plain attack --pillar zk ca03_repro.oven`
  - **Output (`exit 0` — falsely certifies unique witness on a 65,537-collision split circuit):**
    ```text
    == ProofOven Attack [NO WITNESS [265ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✓ `broken_split2` (F_65537, 4 constraint(s)) — AC4 linear-first verified unique witness over F_65537 (linear_eliminated=3, nonlinear_core=0)
    ```
    *(And on valid `fn valid_inc(pub_in: Int, wit_w: Int): x = pub_in; x = x + 1; assert(wit_w == x)`, `oven --format plain attack --pillar zk` exits `5` with `✗ valid_inc (F_65537, 3 constraint(s)) — AC4 linear-first certified OVER-CONSTRAINED UNSAT`.)*
- **Control (1-delta: SSA-rename the second assignment to `acc2 = acc + wit_w2; assert(acc2 == pub_sum)`):**
  - **Command:** `./compiler/target/release/oven --format plain attack --pillar zk ca03_ctl.oven`
  - **Output (`exit 5`, caught by BOTH Tier-1 RREF and Pillar 6.4b AC4 with re-executed dual witnesses):**
    ```text
    Result  ATTACK FOUND & RE-EXECUTED WITHIN MODEL (1 finding(s))
      #1: [E_ZK_UNDERDETERMINED_SYSTEM | error | under_constrained_zk | zk | re-executed] target=`broken_split2`
        Witness : Verified F_65537 dual witnesses at public=(pub_sum = 1): w1 = (wit_w1 = 1, wit_w2 = 0) != w2 = (wit_w1 = 0, wit_w2 = 1)
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✗ `broken_split2` (F_65537, 4 constraint(s)) — AC4 linear-first certified UNDER-CONSTRAINED over F_65537 (free_vars=[wit_w1])
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-cli/src/bake.rs:6378-6414` (`extract_circuit_polys`)
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2779-2809` (`collect_circuit_info` flat `local_exprs.insert` overwrite)
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:1460-1525` (`extract_linear_equations` / `inline_locals` expanding cyclic `local_exprs`)
- **General Fix:** Run a shared SSA renaming pass (`ssa_version: BTreeMap<String, usize>`) over circuit statement blocks before constraint extraction in both `bake.rs` and `zk_detectors.rs`: evaluate the RHS of `var = rhs` under current variable versions `var__k`, then increment `ssa_version[var] -> k + 1` and bind `var__{k+1} - rhs_ssa == 0` (making `private_vars` map to parameter versions `param__0`).

---

### `AUD-CA-04` — `UnderConstrainedCircuitDetector` Incidence-Blind Equation-Count Heuristic (`non_range_eq_count < num_private`) Falsely Burns Valid 2-to-1 Poseidon2 Note Commitments (`exit 5`) While Missing Public-Padded Bilinear Witness Malleability (`exit 0`)

- **Class(es):** `SOUND-FP`, `SOUND-FN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2539-2587`
  - `compiler/crates/proofoven-cli/src/bake.rs:6487-6494`
  ```rust
  // compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2539-2550 — no variable-incidence, hash-injectivity, or dual-witness check!
  let non_range_eq_count = equations
      .iter()
      .filter(|e| !is_pure_range_constraint(e))
      .count();
  if !is_inconsistent
      && !reported_underdetermined
      && !tier1_linear_unique
      && !tier3_lrat_unique
      && !has_tier2_finding
      && num_private > 0
      && non_range_eq_count < num_private
  ```
- **Observed vs. Expected:**
  - *Distinct from Gate `G-A` §4.8 `DEEP-SLV-02/03/04/05/10/12`:* `examples/20_zk_circuits.oven:9-12` states that `oven attack --pillar zk` *"lowers each zk_tx to field constraints, solves them (linear-first AC4 solver over F_p), and for every bug returns TWO distinct witnesses that both satisfy the circuit, re-checked independently."*
  - In reality, whenever a circuit contains a nonlinear or cryptographic-hash constraint (`Poseidon2`), `UnderConstrainedCircuitDetector` falls back to comparing total raw equation count `non_range_eq_count` against `num_private` (`compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2539-2587`) **with `counterexample: None`, zero variable-incidence checking, and zero hash-preimage modeling**:
    1. **False Positive (`SOUND-FP` / Completeness Break on Standard ZK Commitments):** Every Tornado Cash / Semaphore / Zcash / Aztec Merkle note commitment opening (`commitment == Poseidon2(secret, nullifier)`) binds `num_private = 2` private field elements in `non_range_eq_count = 1` collision-resistant sponge equation (computationally unique up to $2^{-128}$ collision resistance). `oven attack --pillar zk` **falsely burns it (`exit 5`, `E_ZK_UNDERDETERMINED_SYSTEM`, `dof = 1`)** without any dual witness!
    2. **False Negative (`SOUND-FN` Across Both `oven attack --pillar zk` and `oven bake`):** Conversely, `zk_tx UnderconstrainedBilinear(pub_prod: Field, pub_tag: Field)` with `private: (wit_x: Field, wit_y: Field)` and `require: wit_x * wit_y == pub_prod; pub_tag == Poseidon2(pub_prod)` admits **$p - 1 = 65{,}536$ distinct valid witness pairs** `(wit_x, pub_prod * wit_x^-1 mod 65537)` for every nonzero `pub_prod`. Yet because the public-only equation `pub_tag == Poseidon2(pub_prod)` mentions **zero private witnesses** while incrementing `non_range_eq_count` to `2 == num_private` — AND simultaneously increments `non_poly_stmts = 1 > 0` in `compiler/crates/proofoven-cli/src/bake.rs:6492` (disabling `solve_ac4_linear_first` across the entire circuit!) — **both `oven attack --pillar zk` (`NO WITNESS`, `exit 0`) and `oven bake` (`◌ PROOFED`, `exit 0`) report zero findings!**
- **Reproduction:**
  ```oven
  // zk_poseidon_commit_fp.oven (Part A: False Positive on valid 2-to-1 commitment)
  level L2
  zk_tx ValidNoteCommit(commitment: Field)
    private: (secret: Field, nullifier: Field)
    require:
      commitment == Poseidon2(secret, nullifier)
  ```
  ```oven
  // zk_bilinear_fn.oven (Part B: False Negative on 65,536-witness bilinear malleability)
  level L2
  zk_tx UnderconstrainedBilinear(pub_prod: Field, pub_tag: Field)
    private: (wit_x: Field, wit_y: Field)
    require:
      wit_x * wit_y == pub_prod
      pub_tag == Poseidon2(pub_prod)
  ```
  - **Commands & Verbatim Outputs:**
    - `./compiler/target/release/oven --format plain attack --pillar zk zk_poseidon_commit_fp.oven` (`exit 5`, **`SOUND-FP`**):
      ```text
      #1: [E_ZK_UNDERDETERMINED_SYSTEM | error | under_constrained_zk | zk | static] target=`ValidNoteCommit` — Circuit `ValidNoteCommit` is under-determined: 1 independent constraint equation(s) for 2 private witness variable(s) (dof = 1 degree(s) of freedom), creating concrete witness malleability risk.
      ```
    - `./compiler/target/release/oven --format plain attack --pillar zk zk_bilinear_fn.oven` (`exit 0`, **`SOUND-FN`**) & `oven --format plain bake --no-lean zk_bilinear_fn.oven` (`exit 0`, `◌ PROOFED`):
      ```text
      == ProofOven Attack [NO WITNESS [266ms]] ==
      Result  NO ATTACK FOUND WITHIN MODEL
      ```
- **Control (1-delta: 1-input `commitment == Poseidon2(secret)` passes `exit 0`; removing public-only `pub_tag == Poseidon2(pub_prod)` from `zk_bilinear_fn.oven` immediately catches `w1 = (1, 3) != w2 = (2, 32770)` in AC4, `exit 5`):**
  - **Control Command:** `./compiler/target/release/oven --format plain attack --pillar zk zk_bilinear_ctrl.oven`
  - **Control Output (`exit 5`, AC4 synthesizes verified dual witnesses):**
    ```text
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✗ `UnderconstrainedBilinearCtrl` (F_65537, 1 constraint(s)) — AC4 linear-first certified UNDER-CONSTRAINED over F_65537 (free_vars=[wit_x, wit_y]) with concretely verified dual witnesses w1 != w2
        w1: {"wit_x": "1", "wit_y": "3"}
        w2: {"wit_x": "2", "wit_y": "32770"}
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2539-2587` (`non_range_eq_count < num_private` counting equations with zero private-variable incidence and treating collision-resistant multi-arity `Poseidon2(w1, ..., wk) == pub` as rank-1 algebraic polynomials)
  - `compiler/crates/proofoven-cli/src/bake.rs:6487-6494` (`non_poly_stmts > 0` aborting `solve_ac4_linear_first` on decoupled polynomial sub-systems even when the non-polynomial statement mentions zero private witnesses)
- **General Fix:** (1) Model collision-resistant hash bindings `H(e_1, ..., e_k) == target` (when `target` is fixed by public inputs / already-determined variables) via Picus-style deterministic functional dependency propagation ($e_1, \dots, e_k$ become uniquely determined by `target` in the computational ROM/CRHF model), (2) partition constraints into connected components over `private_vars` (ignoring equations that reference zero private witnesses) so public-only checks neither inflate private rank nor disable `solve_ac4_linear_first` on polynomial private components, and (3) never emit `error`-severity `E_ZK_UNDERDETERMINED_SYSTEM` (`exit 5`) without a concretely verified dual witness `w1 != w2` (downgrading unverified Jacobian/DOF heuristics to `W_ATTACK_INCONCLUSIVE`).

---

### `AUD-IR-01` — Interprocedural Nonce/OTP-Mask Freshness Checker (`freshness.rs`) Discards `OnHandler` Environments at `loop_depth = 0`, Missing Two-Time-Pad & Nonce Reuse Across Oracle Queries

- **Class(es):** `SOUND-FN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-ir/src/freshness.rs:475-478`, `:542-545`, and `:505-509`
  ```rust
  // compiler/crates/proofoven-ir/src/freshness.rs:542-545
  ProtoStmt::OnHandler { body, .. } => {
      let mut henv = env.clone();
      self.check_stmts(body, loop_depth, &mut henv, scope);
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** In reactive protocols, functionalities, and security games (`on query(m): ...`), a reactive handler can be invoked **arbitrarily many times** across adversary queries (and multiple handlers share persistent `state:` bindings). Sampling a one-time pad `pad <-$ Bits(128)` (or an `AES_GCM` 96-bit nonce) once in `state:` and consuming `pad` inside `on query(m1): c1 = m1 xor pad` and `on query(m2): c2 = m2 xor pad` (or across two invocations of a single `on query(m): return m xor pad` handler!) is a textbook **Two-Time Pad / catastrophic nonce-reuse vulnerability** ($c_1 \oplus c_2 = m_1 \oplus m_2$, 100% plaintext XOR recovery in 2 queries). `freshness.rs` (`E_TYPE_NONCE_REUSE`) and `BRK-25` exist specifically to detect `<-$` sample reuse in `OneTimeMask` and `UniqueNonce` sinks.
  - **Observed:** Both `ProtoStmt::OnHandler` (`compiler/crates/proofoven-ir/src/freshness.rs:542-545`) and `GamePatch::OnHandler` (`compiler/crates/proofoven-ir/src/freshness.rs:475-478`) clone `let mut henv = env.clone()`, check the handler body at `loop_depth` (`0` instead of `loop_depth + 1`!), and **drop `henv` on scope exit without merging `henv.samples` (`sink_uses` / `otp_plaintexts`) back into `env`!** Consequently:
    1. A single `state:` pad/nonce consumed inside one `on query(m):` handler is treated as executed at most once (`loop_depth = 0`, missing multi-query reuse of a pre-sampled state nonce), AND
    2. A single `state:` pad/nonce consumed across two distinct `on` handlers (`on query(m1): m1 xor pad` and `on query(m2): m2 xor pad`) has each handler's `sink_uses` discarded independently, so `oven check` reports **`0 error(s), 0 warning(s)` (`✓ OK`, `exit 0`)** and `oven attack` reports **`NO WITNESS` (`exit 0`)** even at `level L3`!
    3. Additionally, `TopDecl::Stmt` (`compiler/crates/proofoven-ir/src/freshness.rs:505-509`) explicitly skips top-level script statements (`let _ = s;`).
- **Reproduction:**
  ```oven
  level L3

  module OracleNonceReuse:
    protocol StaticPadOracle(Server, Client):
      parties: Server, Client
      state:
        pad = <-$ Bits(128)
      on query(m1):
        c1 = m1 xor pad
      on query(m2):
        c2 = m2 xor pad
  ```
  - **Commands:**
    ```bash
    ./compiler/target/release/oven --format plain check ir01_repro.oven
    ./compiler/target/release/oven --format plain attack ir01_repro.oven
    ```
  - **Outputs (`exit 0` on both `check` and `attack` — 0 errors, 0 warnings, 0 witnesses):**
    ```text
    == ProofOven Check [✓ OK] ==
    File    /tmp/po-audit-c5e062b2/ir01_repro.oven  (224.4ms)
    Digest  dd945030209e1dfc  ·  0 error(s), 0 warning(s)

    == ProofOven Attack [NO WITNESS [249ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    ```
- **Control (1-delta: place the same two `xor pad` operations in a `fn` instead of `on query` handlers):**
  ```oven
  level L3

  module InlineNonceReuse:
    fn encrypt_two(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
      pad <-$ Bits(128)
      return (m1 xor pad, m2 xor pad)
  ```
  - **Command:** `./compiler/target/release/oven --format plain check ir01_ctl.oven`
  - **Output (`exit 5` `🔥 BURNT`):**
    ```text
    == ProofOven Check [🔥 BURNT] ==
    [E_TYPE_NONCE_REUSE] (error · 🔥 BURNT) one-time key/nonce reused on 'pad': OneTimeMask policy violated: one-time pad sampled via `<-$` masks two distinct values ('m1' and 'm2') in 'xor'
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-ir/src/freshness.rs:475-478` (`GamePatch::OnHandler` drops `henv` and passes `loop_depth = 0`)
  - `compiler/crates/proofoven-ir/src/freshness.rs:542-545` (`ProtoStmt::OnHandler` drops `henv` and passes `loop_depth`)
  - `compiler/crates/proofoven-ir/src/freshness.rs:505-509` (`TopDecl::Stmt` skipped completely; `TopDecl::Test` and `TopDecl::Property` also skipped at `:510`)
- **General Fix:** Check every `OnHandler` body at `loop_depth + 1` (since reactive oracle handlers may be queried repeatedly while outer `state:`/game samples are sampled at `loop_depth = 0`, immediately catching any outer-sampled nonce/pad consumed inside a multi-query handler without false-firing on nonces freshly sampled *inside* the handler at `loop_depth + 1`!) AND merge `henv.samples` (`sink_uses` / `otp_plaintexts`) back into `env` after each `OnHandler` so cross-handler reuse of shared state samples is always detected. Also run `check_stmt` across top-level `TopDecl::Stmt` items using a shared script `NonceEnv`.

---

### `AUD-IR-02` — Model Adequacy Gate 4 `assump_matches` Strips Assumption Arguments (`assuming PRF(AES256)` Authorizes `by reduce PRF(DES)`) and `protocol_check.rs` Skips Compound `requires` Clauses

- **Class(es):** `SOUND-FP`, `FAIL-OPEN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-ir/src/adequacy.rs:967-980` and `compiler/crates/proofoven-ir/src/protocol_check.rs:250-335`
  ```rust
  // compiler/crates/proofoven-ir/src/adequacy.rs:967-980
  fn assump_matches(declared: &str, used: &str) -> bool {
      if declared == used {
          return true;
      }
      let d_head = assump_head(declared);
      let u_head = assump_head(used);
      if d_head == u_head {
          return true;
      }
      let d_tail = d_head.rsplit('.').next().unwrap_or(d_head);
      let u_tail = u_head.rsplit('.').next().unwrap_or(u_head);
      d_tail == u_tail
  }
  ```
- **Observed vs. Expected:**
  1. **Gate 4 Parameter & Qualifier Erasure (`compiler/crates/proofoven-ir/src/adequacy.rs:967-980`):** Model Adequacy Gate 4b (`E_ADEQ_UNDECLARED_ASSUMPTION` and `W_UNUSED_ASSUMPTION`) ensures a theorem's `assuming` header honestly lists every cryptographic assumption consumed in its `proof:`. Yet `assump_head` strips everything from `(` onward (`PRF(AES256)` -> `"PRF"`, `PRF(DES)` -> `"PRF"`), and `d_tail == u_tail` strips module prefixes (`StrongMod.PRF` == `WeakMod.PRF`)! Consequently, a theorem whose header claims `assuming PRF(AES256)` (256-bit security) while its proof actually reduces to `by reduce PRF(DES)` (broken 56-bit DES, or `assuming DDH(Curve.P384)` while reducing to `by reduce DDH(Curve.P192)`) passes `oven check` with **zero `E_ADEQ_UNDECLARED_ASSUMPTION` errors and zero `W_UNUSED_ASSUMPTION` warnings**!
  2. **Compound `requires` Unknown-Assumption Bypass (`compiler/crates/proofoven-ir/src/protocol_check.rs:250-335`):** `assumption_atoms` splits `requires` expressions only on `|` (`BinOp::BitOr`) and `or` (`BinOp::Or`), and `is_precondition_expr` then treats **any** `BinOp::And` (`and`), `BinOp::Implies` (`==>`), or comparison expression as a numeric precondition and skips `check_assumption_like` completely! Writing `requires TotallyNonexistentFakeAssumption(G) and 1 == 1` (or `requires A_1 and TotallyNonexistentFakeAssumption(G)`) completely bypasses `E_PROVER_UNKNOWN_ASSUMPTION`!
- **Reproduction:**
  ```oven
  level L2
  import std.assump.PRF

  module AssumpParamSpoof(secparam lambda = 128):
    game G0:
      x <-$ Bits(128)
      return x
    game G1:
      x <-$ Bits(128)
      return x

    reduction R_Weak(f) for PRF(DES):
      return f(0:64)

    theorem claims_aes256_uses_des
      assuming PRF(AES256)
      threat chosen-plaintext adversary (PPT)
      claim: G0 ~= G1
      bound: Adv(PRF(AES256))
    proof:
      G0 ~> G1 by reduce PRF(DES) using R_Weak | loss: Adv(PRF(AES256))

    protocol CompoundReqBypass
      requires TotallyNonexistentFakeAssumption(G) and 1 == 1
    :
      parties: A, B
      A -> B: 1
  ```
  - **Command:** `./compiler/target/release/oven --format plain check ir02_repro.oven`
  - **Output (`exit 0` — `0 error(s)`, neither `E_ADEQ_UNDECLARED_ASSUMPTION` nor `E_PROVER_UNKNOWN_ASSUMPTION` fires):**
    ```text
    == ProofOven Check [⚠ 1 WARNING] ==
    File    /tmp/po-audit-c5e062b2/ir02_repro.oven  (231.4ms)
    Digest  eb5833ec1ffb260a  ·  0 error(s), 1 warning(s)
    ```
- **Control (1-delta: reduce to `DDH` instead of `PRF(DES)` and drop `and 1 == 1` from `requires`):**
  - **Command:** `./compiler/target/release/oven --format plain check ir02_ctl.oven`
  - **Output (`exit 3` — both errors fire):**
    ```text
    == ProofOven Check [◔ UNDERBAKED] ==
    Digest  2368833f40059463  ·  2 error(s), 0 warning(s)
    [E_PROVER_UNKNOWN_ASSUMPTION] (error · ◔ UNDERBAKED) protocol 'SimpleReqCaught' requires unknown capability or assumption 'TotallyNonexistentFakeAssumption(G)'
    [E_ADEQ_UNDECLARED_ASSUMPTION] (error · ◔ UNDERBAKED) proof of 'claims_aes256_uses_ddh' reduces to assumption 'DDH', which is not declared in its 'assuming' header
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-ir/src/adequacy.rs:957-980` (`collect_assumption_atoms` and `assump_matches`)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:245-335` (`assumption_atoms` missing `BinOp::And` decomposition before `is_precondition_expr`)
  - `compiler/crates/proofoven-prover/src/prover.rs:6040-6075` (`assump_in_cone` base-name matching when parameters differ)
- **General Fix:** In `assump_matches` (and `assump_in_cone`), require **both** the resolved canonical assumption family ID **and** normalized arguments to match whenever both `declared` and `used` carry explicit arguments (`PRF(AES256) != PRF(DES)`, `DDH(Curve.P384) != DDH(Curve.P192)`), allowing parameter wildcarding only when the declared assumption is unparameterized or uses a module type parameter in scope. In `protocol_check.rs::assumption_atoms`, recursively decompose `BinOp::And` and `BinOp::Implies` before classifying atomic relational preconditions (`<, <=, ==, !=, >=, >`) so every capability/assumption conjunct in `requires` is validated.

---

### `AUD-IR-03` — `freshness.rs`, `flow.rs`, and `BRK-25` Conflate All `xor` / `+` / `-` Operations With Vernam One-Time-Pad Encryption (`🔥 BURNT` on RFC 8446 §5.3 AEAD Per-Record Nonces) While Dead-Branch `Stmt::If` Union Bypasses `SC-04`

- **Class(es):** `SOUND-FN`, `SOUND-FP`
- **Severity:** `CRITICAL`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-ir/src/flow.rs:641-645, 703-726, 1103-1114` (`eval_stmt`, `eval_expr`)
  - `compiler/crates/proofoven-ir/src/freshness.rs:1126-1143, 1318-1365` (`check_expr`)
  - `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:7043-7150` (`probe_key_reuse_function`, `BRK-25`)
  ```rust
  // compiler/crates/proofoven-ir/src/flow.rs:1103-1113
  let is_add_mask = matches!(op, BinOp::Add | BinOp::Sub)
      && !expr_is_multiplicative(&lhs.node)
      && !expr_is_multiplicative(&rhs.node);
  if matches!(op, BinOp::Xor) {
      mark_params_with_sink(&lv, param_flows, true, false, Some("xor"));
      mark_params_with_sink(&rv, param_flows, true, false, Some("xor"));
  } else if is_add_mask {
      mark_params_with_sink(&lv, param_flows, true, false, Some("additive mask"));
      mark_params_with_sink(&rv, param_flows, true, false, Some("additive mask"));
  }
  ```
- **Observed vs. Expected:**
  - **Expected:**
    1. **RFC 8446 §5.3 (TLS 1.3), RFC 9001 §5.3 (QUIC), and NIST SP 800-38D §8.2.1 Per-Record Nonce Schedules:** Sampling a random per-session static IV `static_iv <-$ Bits(w)` and deriving distinct per-record AEAD nonces via `nonce_i = static_iv xor pad_be(seq_i)` (or `base_iv + ctr_i` for distinct sequence numbers `seq_1 != seq_2`) is the **IETF/NIST standard multi-user-secure AEAD nonce construction** (proven secure by Bellare–Tackmann, CRYPTO 2016). `static_iv` is **not** masking secret plaintexts into ciphertexts — its outputs flow into the `UniqueNonce` slot of an AEAD (`AES_GCM.encrypt` / `Ascon.encrypt`) with provably distinct values (`n_1 != n_2` iff `seq_1 != seq_2`). Neither `oven check`, `oven attack`, nor `oven bake` may classify `static_iv xor seq_i` or `base_iv + ctr_i` as a Vernam Two-Time-Pad break!
    2. **Spec 16 `SC-04` Deterministic `SymEnc` Detection:** `SymEnc.encrypt` must satisfy **MUST-randomness** (every reachable return path must depend non-trivially on fresh randomness or a nonce parameter); placing an unreachable `if false: r <-$ Bits(128); return r` before `return AES128.encrypt(key = k, pt = m)` must **not** silence `W_SCHEME_DETERMINISTIC_ENCRYPT`.
  - **Observed:**
    1. **False `🔥 BURNT` Across `check`, `attack`, and `bake` on Standard AEAD Nonce Schedules:** `freshness.rs` and `flow.rs` unconditionally classify **every** `xor`, `xor_bytes`, `+`, and `-` involving a `<-$`-sampled variable as a `ReusePolicy::OneTimeMask` encryption sink (`c = pad xor pt`), without checking whether the other operand is secret data or whether the output is merely a public AEAD nonce/counter! Even worse, when `derive_record_nonces(seq1, seq2)` is factored into a helper function, Stage 2's `BRK-25` probe (`compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:7043`) executes `derive_record_nonces` on random `(seq1, seq2)`, observes `(iv xor seq1) xor (iv xor seq2) == seq1 xor seq2`, and emits a **false `re-executed` `🔥 BURNT [BRK-25]` attack witness (`exit 5`)** in both `oven attack` and `oven bake` — ironically printing the repair tip *"Or use an IND-CPA authenticated encryption scheme (AES-GCM / ChaCha20-Poly1305) with unique nonces"* on a protocol that is literally doing so!
    2. **Dead-Branch `SC-04` Bypass (`compiler/crates/proofoven-ir/src/flow.rs:664, 703-726`):** `eval_stmt` accumulates `Return(Some(e))` into a single `output.union_assign(&v)` across all branches (`output.random |= v.random`), computing MAY-randomness instead of MUST-randomness. Adding `if false: r <-$ Bits(128); return r` to a 100% deterministic `AES128.encrypt(key = k, pt = m)` `SymEnc` silences `W_SCHEME_DETERMINISTIC_ENCRYPT` (`0 error(s), 0 warning(s)`).
- **Reproduction:**
  ```oven
  level L2
  module AsconNonceSchedule:
    // RFC 8446 Section 5.3 / NIST SP 800-232 per-record AEAD nonce schedule:
    fn derive_record_nonces(seq1: Bits(128), seq2: Bits(128)):
      static_iv <-$ Bits(128)
      return (xor_bytes(static_iv, seq1), xor_bytes(static_iv, seq2))

    protocol RecordProto(Client, Server)
      parties: Client, Server
      threat active adversary (PPT)
      assuming PRP(Ascon)
    :
      party Client:
        k <-$ Bits(128)
        (n1, n2) = derive_record_nonces(Hex("00000000000000000000000000000001"), Hex("00000000000000000000000000000002"))
        c1 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("000102030405060708090a0b0c0d0e0f"))
        c2 = Ascon.encrypt(key = k, nonce = n2, aad = Hex(""), pt = Hex("101112131415161718191a1b1c1d1e1f"))
      Client -> Server: (c1, c2)
      party Server:
        output 1
  ```
  - **Commands:**
    ```bash
    ./compiler/target/release/oven --format plain check ir03_repro.oven
    ./compiler/target/release/oven --format plain attack ir03_repro.oven
    ./compiler/target/release/oven --format plain bake --no-lean ir03_repro.oven
    ```
  - **Output (all three commands fail with `🔥 BURNT`, `exit 5`):**
    ```text
    == ProofOven Check [🔥 BURNT] ==
    [E_TYPE_NONCE_REUSE] (error · 🔥 BURNT) one-time key/nonce reused on 'static_iv': OneTimeMask policy violated: one-time pad sampled via `<-$` masks two distinct values ('seq1' and 'seq2') in 'xor_bytes'

    == ProofOven Bake — Burnt Forensics [🔥 BURNT [283ms]] ==
    Defect #1 · [BRK-25] Distinguisher · target `derive_record_nonces` · ✓ VERIFIED (re-executed)
      Summary: Two-time pad / additive-mask reuse in `derive_record_nonces`: re-executed `derive_record_nonces` on 4 fresh random message pairs through proofoven-eval; c1 xor c2 == m1 xor m2 held 4/4 trials -> VERIFIED
    ```
- **Control (1-delta: sample `(n1, n2)` independently in `sample_two_nonces()`, and remove dead `if false:` branch in `HonestWarnDet`):**
  - **Commands:** `./compiler/target/release/oven --format plain check ir03_ctl.oven` and `bake --no-lean ir03_ctl.oven`
  - **Output:** `check` -> `[✓ OK] 0 error(s), 0 warning(s)` (`exit 0`); `bake` -> `[◌ PROOFED]` (`exit 0`); `HonestWarnDet` without `if false:` emits `[W_SCHEME_DETERMINISTIC_ENCRYPT]`.
- **Family Instances:**
  - `compiler/crates/proofoven-ir/src/flow.rs:664, 703-726` (MAY-union `output.random` across `Stmt::If` and dead branches)
  - `compiler/crates/proofoven-ir/src/flow.rs:885-888, 1103-1114` (unconditional `used_in_mask = true` on every `xor`/`xor_bytes`/`+`/`-`)
  - `compiler/crates/proofoven-ir/src/freshness.rs:1126-1143, 1318-1365` (unconditional `consume_otp_mask_binding` on `xor`/`xor_bytes`/`+`/`-` even when result flows exclusively to a `UniqueNonce` sink with distinct constants)
  - `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:7043-7150` (`probe_key_reuse_function` running `BRK-25` on non-cipher helper functions)
- **General Fix:** (1) Separate **confidentiality-masking sinks** (`OneTimeMask`: value flows to a ciphertext / wire output where the co-operand is secret or message-role data) from **bijective nonce-derivation expressions** (`static_iv xor const_seq_i` / `base_iv + const_ctr_i` flowing exclusively into `UniqueNonce` parameters, where distinctness of `const_seq_i` preserves `UniqueNonce` injectivity!). Restrict `BRK-25` in `proto_falsify.rs` to `encrypt`-role scheme methods, games, and functions whose output is a protocol wire message or `Encrypt` return. (2) In `flow.rs`, track per-path return summaries with **conjunctive MUST-randomness** (`all_paths_random = then_ret_random && else_ret_random`) and prune syntactic `if false:` / constant-zero (`Z(1)`, `Bits(0)`, `r xor r`) entropy sources.

---

### `AUD-EVAL-01` — `std.linalg.{inv, rref, mat_mul}` Erase `Matrix(GF(2^n), ...)` and `Matrix(Z(p), ...)` Field Descriptors and Silently Drop Named Arguments Across `math.rs` / `crypto.rs`

- **Class(es):** `TYPE-ERASURE`, `SOUND-FN`, `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:804-837`, `:2054-2075`, `:2183-2255`, and `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6761`
  ```rust
  // compiler/crates/proofoven-eval/src/stdlib/math.rs:804-818 and 2228-2237
  fn read_matrix_big(v: &Value) -> Result<Vec<Vec<BigInt>>, String> {
      if let Value::Matrix { rows, cols, data, .. } = v {
          ... // ignores `field` and coerces `Value::GfElem` / `Value::ModInt` to raw `BigInt`!
      }
  }
  ...
  let m = read_matrix_big(first)?;
  let p = pos_args.get(1).map(value_to_bigint).transpose()?.unwrap_or_else(default_field_prime);
  ```
- **Observed vs. Expected:**
  - **Expected:** Unlike Gate `G-A` §4.9 `DEEP-EVAL-19` (composite `Z(n)` `M^-1`), ProofOven's `Matrix(GF(2^8), ...)` and `Matrix(Z(17), ...)` carry explicit extension-field and prime-field descriptors (`Value::Matrix { field: Some(FieldDesc), .. }`), which `det(M)`, `M^-1`, and `A * B` honor. `std.linalg.inv(M)`, `rref(M)`, and `mat_mul(A, B)` must evaluate over `M`'s declared field `GF(2^n)` or `Z(p)` (and honor or reject named modulus arguments `p = 17` rather than silently ignoring `named_args`). Over $\text{GF}(2^8)$, $M_{\text{sing}} = \begin{pmatrix} 1 & 3 \\ 3 & 5 \end{pmatrix}$ has determinant $(1 \otimes 5) \oplus (3 \otimes 3) = 5 \oplus 5 = 0$ and is **singular** (non-invertible); conversely $M_{\text{inv}} = \begin{pmatrix} 1 & 3 \\ 3 & 9 \end{pmatrix}$ has determinant $9 \oplus 5 = 12 \ne 0$ and **is invertible** in $\text{GF}(2^8)$.
  - **Observed:**
    1. `inv(M)`, `rref(M)`, and `mat_mul(A, B)` call `read_matrix_big`, discarding `Value::Matrix.field` and stripping `Value::GfElem` / `Value::ModInt` into raw integers: `inv(M_sing)` silently **succeeds** by inverting $\begin{pmatrix} 1 & 3 \\ 3 & 5 \end{pmatrix}$ modulo the **254-bit BN254 prime** ($\det = 5 - 9 = -4 \not\equiv 0 \pmod{p_{\text{BN254}}}$), returning 77-digit BN254 integers for a singular $\text{GF}(2^8)$ matrix! Conversely, `inv(Matrix(GF(2^8), [[1, 3], [3, 9]]))` **falsely fails** with `matrix is singular modulo p` ($1\cdot 9 - 3\cdot 3 = 0 \in \mathbb{Z}$), and `inv` on the AES MixColumns matrix returns BN254 integers instead of `0x0e, 0x0b, 0x0d, 0x09`!
    2. Across `math.rs`, `crypto.rs`, `frontier.rs`, `legacy.rs`, and `text_bytes.rs`, `named_args` is unused (`_named_args`) for nearly all functions outside the 30 `STDLIB_ARG_ORDER_SPECS` entries: calling `lagrange_interp([(1, 5), (2, 8)], p = 17)` silently drops `p = 17` and returns the uninterpolated polynomial coefficient vector `[2, 3]` modulo BN254 instead of evaluating at `17` (or reducing modulo `p = 17`), with **zero static or runtime errors**!
- **Reproduction:**
  ```oven
  GF256 = GF(2^8)
  M_sing = Matrix(GF256, [[1, 3], [3, 5]])
  print("det in GF(2^8):", det(M_sing))
  bad_inv = inv(M_sing)
  print("bogus inv(M_sing) row0:", bad_inv[0])

  pts = [(1, 5), (2, 8)]
  print("lagrange_interp(pts, p = 17):", lagrange_interp(pts, p = 17))
  print("lagrange_interp(pts, 17):", lagrange_interp(pts, 17))
  ```
  - **Command:** `./compiler/target/release/oven --format plain roast eval01_repro.oven`
  - **Output (`exit 0` — inverts singular `GF(2^8)` matrix over BN254 and silently drops `p = 17`):**
    ```text
    det in GF(2^8): GF(2^8)(0x00)
    bogus inv(M_sing) row0: [5472060717959818805561601436314318772137091100104008585924551046643952123903, 5472060717959818805561601436314318772137091100104008585924551046643952123905]
    lagrange_interp(pts, p = 17): [2, 3]
    lagrange_interp(pts, 17): 53
    ```
- **Control (1-delta: use postfix operator `M_sing^-1` instead of `inv(M_sing)`):**
  - **Command:** `./compiler/target/release/oven --format plain roast eval01_ctl.oven`
  - **Output (`exit 1` — respects `GF(2^8)` and rejects singular matrix):**
    ```text
    error: matrix is singular over GF(2^8)
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:804-837, 2054-2075, 2183-2255` (`mat_mul`, `rref`, `inv` calling `read_matrix_big` and ignoring `Value::Matrix.field` / `Value::GfElem` / `Value::ModInt`)
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1965-2645`, `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6761`, `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2896`, `compiler/crates/proofoven-eval/src/stdlib/legacy.rs:1197`, `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:263`, `compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs:557` (silently ignoring `named_args` instead of binding declared parameter names or returning `E_UNEXPECTED_NAMED_ARG`)
- **General Fix:** Route `std.linalg.inv(M)` and `mat_mul(A, B)` through the same field-aware dispatch as `eval_matrix_inv` (`compiler/crates/proofoven-eval/src/eval.rs:10250-10378`) and `eval_bin_mul` (`compiler/crates/proofoven-eval/src/eval.rs:9956-9997`), and dispatch `rref(M)` over `GF(2^n)` (`gf_mul_poly` / `gf_inv_poly`) or `Z(p)` according to `Value::Matrix.field` (or explicit `p` argument). In every stdlib `call` dispatcher, reject unrecognized/unconsumed `named_args` with an explicit error instead of silently dropping `_named_args`.

---

### `AUD-EVAL-02` — Runtime `stub` Evaluator (`RO:<key>`) Ignores Non-`Bits(n)` Return Types (`Byte`, `Bool`, `Int`, `Z_q`) and `>32`-Byte Widths, Falsely Burning Valid Schemes (`E_SCHEME_ROUNDTRIP_FAILED`)

- **Class(es):** `TYPE-ERASURE`, `SOUND-FN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:950-967` and `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6765-6778`
  ```rust
  // compiler/crates/proofoven-eval/src/eval.rs:957-966
  if let TypeExpr::Bits(Some(expr)) = ret {
      if let Ok(v) = self.eval_expr_cf(expr) {
          if let Ok(bits) = v.as_i128() {
              if bits > 0 {
                  return Some(((bits as usize) + 7) / 8);
              }
          }
      }
  }
  None
  // compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6768-6777
  let mut out = query_random_oracle(oracle_name, &data, session); // 32 bytes
  if let Some(&nbytes) = session.stub_output_bytes.get(oracle_name) {
      if nbytes < out.len() { out.truncate(nbytes); }
  }
  Ok(Value::Bytes(out))
  ```
- **Observed vs. Expected:**
  - **Expected:** A typed uninterpreted function / oracle declaration `stub F: (D_1, ..., D_k) -> R` is ProofOven's standard mechanism for parameterizing schemes and games over an abstract PRF, PRP, or RO. At runtime (during `oven test`, `oven roast`, and Stage 2 auto-generated scheme round-trip checks in `oven bake`), `F(x)` must deterministically produce a value inhabiting its declared codomain `R` (`Value::Byte` for `Byte`, `Value::Bool` for `Bool`, `Value::ModInt` in `[0, q)` for `Z(q)`/`F(p)`, masked `Bits(n)` for sub-byte `n`, and `n/8` expanded bytes via counter-mode hashing when `n > 256` such as `Bits(512)`).
  - **Observed:** `extract_stub_output_bytes` only inspects `TypeExpr::Bits(Some(expr))`, `query_random_oracle` produces at most 32 bytes (`Bits(512)` silently returns 32 bytes instead of 64 bytes; `Bits(1)` returns a full unmasked byte `0..=255` instead of `{0, 1}`), and `RO:<key>` **unconditionally wraps its output in `Value::Bytes(out)`**. When a valid `scheme OneByteMac is MAC` uses `stub F: (Bits(128), Bytes) -> Byte`, `tag` coerces or fails return-type validation against 32-byte `Value::Bytes`, causing `oven bake` to falsely report **`🔥 BURNT [E_SCHEME_ROUNDTRIP_FAILED]` (`✓ VERIFIED (re-executed)`, `exit 5`)**!
- **Reproduction:**
  ```oven
  level L2

  module StubTypeMismatch:
    stub F: (Bits(128), Bytes) -> Byte

    scheme OneByteMac is MAC:
      keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      tag(k: Bits(128), m: Bytes) -> Byte:
        return F(k, m)
      verify(k: Bits(128), m: Bytes, t: Byte) -> Bool:
        return t == F(k, m)
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean eval02_repro.oven`
  - **Output (`exit 5` — false `🔥 BURNT` on valid MAC):**
    ```text
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [274ms]] ==
    Defect #1 · [E_SCHEME_ROUNDTRIP_FAILED] SchemeCorrectnessFailure · target `StubTypeMismatch.OneByteMac` · ✓ VERIFIED (re-executed)
      Summary: E_SCHEME_ROUNDTRIP_FAILED: StubTypeMismatch.OneByteMac round-trip check failed on trial 1
    ```
- **Control (1-delta: `Bits(128)` instead of `Byte`):**
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean eval02_ctl.oven`
  - **Output (`exit 2` `○ NO CLAIMS`, round-trip property passes cleanly with `0` defects).**
- **Family Instances:**
  - `compiler/crates/proofoven-eval/src/eval.rs:950-967, 2158-2166, 2358-2372`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6765-6778`
  - `compiler/crates/proofoven-eval/src/vm.rs` (bytecode VM stub dispatch calls the same `crypto::call("RO:...")`)
- **General Fix:** Store the full rewritten return `TypeExpr` (not just `Option<usize>` byte length) in `session.stub_return_types`, expand the PRF/RO digest stream with counter blocks `(oracle_name, counter, data)` whenever more than 32 bytes are needed, mask sub-byte `Bits(w)` to `w` bits, and decode the digest deterministically into the declared codomain `TypeExpr` (`Bool`, `Byte`, `Z(q)`, `F(p)`, `GF(2^n)`, tuples, fixed arrays, or `Bytes(k)`).

---

### `AUD-EVAL-03` — `AdaptorSig.extract(pre_sig, sig)` Discards Adaptor Statement `T` and Nonce Points `(R, R_sig)`, Returning Bogus Scalars From Unrelated Signatures

- **Class(es):** `SOUND-FP`
- **Severity:** `MED`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2692-2698` and `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:318-327`
  ```rust
  // compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2692-2698
  fn adaptor_extract(pre_sig: &Value, sig: &Value) -> Result<Value, String> {
      let (_, _, s_hat) = unpack_adaptor_presig(pre_sig)?;
      let (_, s) = unpack_schnorr_sig(sig)?;
      let l = ristretto_order();
      let t = mod_norm(&(s - s_hat), &l);
      Ok(bigint_to_value(t))
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** Under the formal definition of Schnorr Adaptor Signatures (Aumayr et al., *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*, ASIACRYPT 2021, Definition 2 & Construction 1 `Ext(psig, sig, T)`), witness extraction from pre-signature $\hat{\sigma} = (R, T, \hat{s})$ and signature $\sigma = (R_{\text{sig}}, s)$ is a **partial** algorithm that outputs $t = (s - \hat{s}) \bmod \ell$ **if and only if** $R_{\text{sig}} = R + T$ and $t \cdot G = T$, returning $\perp$ (error/`None`) otherwise! (Note: Gate `G-A` §4.9 `DEEP-EVAL-06` / `R2-STD-08` covers `(O, 0)` and unreduced-scalar malleability in `verify`, whereas this defect is in `extract`.)
  - **Observed:** Both the native Rust implementation (`compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2692-2698`) and the Layer-1 self-hosted implementation (`compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:318-327`) discard `R`, `T`, and `R_sig` via `_` wildcards and blindly compute `(s - s_hat) mod l`. Feeding `AdaptorSig.extract(psig1, unrelated_sig)` a signature from a completely different key, message, and statement succeeds silently and returns a meaningless scalar `w_bogus` with `w_bogus * G != T`, risking atomic-swap / payment-channel fund loss if callers trust `extract` returning without error.
- **Reproduction:**
  ```oven
  import std.adv.AdaptorSig
  (sk1, pk1) = AdaptorSig.keygen()
  (sk2, pk2) = AdaptorSig.keygen()
  G = Ristretto255.generator()
  t_true = 42
  T = G * t_true
  psig1 = AdaptorSig.pre_sign(sk1, T, hex"deadbeef")
  psig2 = AdaptorSig.pre_sign(sk2, G * 999, hex"cafebabe")
  unrelated_sig = AdaptorSig.adapt(psig2, 999)
  w_bogus = AdaptorSig.extract(psig1, unrelated_sig)
  assert((G * w_bogus) == T)
  ```
  - **Command:** `./compiler/target/release/oven --format plain roast eval03_repro.oven`
  - **Output (`exit 1` — `extract` succeeded on unrelated signature and returned a bogus scalar failing `G * w_bogus == T`):**
    ```text
    error: assertion failed (left: {__type: "ECPoint", curve: "Ristretto255", inf: false, x: 38971515...} == right: {__type: "ECPoint", curve: "Ristretto255", inf: false, x: 42401546...})
    ```
- **Control (1-delta: pass the matching adapted signature `sig1 = AdaptorSig.adapt(psig1, t_true)`):**
  - **Command:** `./compiler/target/release/oven --format plain roast eval03_ctl.oven`
  - **Output (`exit 0`, `honest extract: 42`).**
- **Family Instances:**
  - `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2692-2698`
  - `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:318-327`
- **General Fix:** In both `frontier.rs::adaptor_extract` and `frontier_modes.oven::extract`, unpack `(r_pt, stmt_t, s_hat)` and `(r_sig, s)`, verify `ec_points_equal(&r_sig, &ec_add(&r_pt, &stmt_t)?)` and `ec_points_equal(&ec_scalar_mul(&g, &t)?, &stmt_t)`, and return an explicit `Err("E_ADAPTOR_EXTRACT_MISMATCH: signature does not match pre-signature statement T")` when either check fails.

---

### `AUD-EVAL-04` — `GF(2^n, poly)` Silently Accepts Wrong-Degree ($< n$) Polynomials by Inventing an Implied $X^n$ Term, While Parser-Only `fold_gf2_poly` Fails on `x^64` and Diverges from `std.math.GF`

- **Class(es):** `TYPE-ERASURE`, `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1572-1610` (`"GF"` builtin)
  - `compiler/crates/proofoven-syntax/src/parser.rs:7506-7513, 8198-8243` (`fold_gf2_poly`, `eval_gf2_poly`)
  ```rust
  // compiler/crates/proofoven-eval/src/stdlib/math.rs:1593-1602
  let low_big = if (&p_big & &top) != BigInt::zero() {
      &p_big - &top
  } else {
      p_big.clone()
  };
  let low = low_big.to_u64().unwrap_or(0);
  if !gf_poly_is_irreducible(deg, low) { ... }
  ```
  ```rust
  // compiler/crates/proofoven-syntax/src/parser.rs:8235-8241
  if matches!(&lhs.node, Expr::Ident(s) if s == "X" || s == "x") {
      if let Expr::Int(exp) = rhs.node {
          if (0..=63).contains(&exp) {
              return Some((1u64 << (exp as u32), true));
          }
      }
  }
  ```
- **Observed vs. Expected:**
  - **Expected:** Constructing the binary extension field $\mathbb{F}_{2^n} = \mathbb{F}_2[X]/(f(X))$ via `GF(2^n, poly)` (`1 <= n <= 64`) requires $f(X) \in \mathbb{F}_2[X]$ to be an irreducible polynomial of **exact degree $n$** (Lidl & Niederreiter, *Finite Fields*, Definition 1.83 & Theorem 1.86); passing a degree-1 polynomial `X + 1` (`0b11`) to `GF(2^4, X + 1)` must be rejected with a degree-mismatch error (`degree 1 != expected degree 4`), just as degree $> n$ is rejected at `compiler/crates/proofoven-eval/src/stdlib/math.rs:1587` (`"top bit 0x10 must be present and no higher bits allowed"` — a message that explicitly claims the top bit is required!). Furthermore, polynomial notation `x^n + ...` / `X^n + ...` must behave identically across `GF(2^64, ...)`, `GF(2^8, ...)`, and `std.math.GF(...)`.
  - **Observed:**
    1. **Wrong-Degree ($< n$) Polynomials Silently Promoted:** Even though `compiler/crates/proofoven-eval/src/stdlib/math.rs:1590`'s own error string states `"top bit ... must be present"`, lines `1593-1597` do **not** error when `(&p_big & &top) == 0`; instead, they treat `p_big` as the low bits and silently prepend `1 << deg`! Thus **`GF(2^4, X + 1)`** (passing degree-1 $X + 1$!) silently constructs `GF(2^4, X^4 + X + 1)` (`poly = 0x13`), and **`GF(2^8, X^4 + X^3 + X + 1)`** (passing degree-4!) silently constructs `GF(2^8, X^8 + X^4 + X^3 + X + 1)` (`poly = 0x11b`) with zero errors or warnings!
    2. **Off-by-One `0..=63` & Bare-Ident-Only Parser Hack:** `compiler/crates/proofoven-syntax/src/parser.rs:7507` runs `fold_gf2_poly` (`u64` bitmask, `exp in 0..=63`) **only** when the callee AST node is bare `Expr::Ident("GF")` with 2 positional arguments. For `n = 64` (explicitly supported by `compiler/crates/proofoven-eval/src/stdlib/math.rs:1577`), `exp = 64` falls outside `0..=63`, so `fold_gf2_poly` returns `None`: `GF(2^64, x^64 + x^4 + x^3 + x + 1)` fails static checking with `[E_NAME_UNDEFINED] undefined identifier 'x'` (whereas `GF(2^8, x^8 + x^4 + x^3 + x + 1)` succeeds!), and `std.math.GF(2^8, X^8 + X^8 + X^4 + X^3 + X + 1)` evaluates `+` as integer addition on `X = Int(2)` (`539 = 0x21b`, failing with degree 9) while bare `GF(2^8, X^8 + X^8 + X^4 + X^3 + X + 1)` folds mod 2 in the parser and succeeds!
- **Reproduction:**
  ```oven
  level L1

  module GfEdgeRepro:
    test "wrong_degree_1_accepted_for_gf16":
      // X + 1 has degree 1, NOT degree 4 — yet silently accepted as 0x13 (X^4 + X + 1)!
      F = GF(2^4, X + 1)
      assert(F.deg == 4)
      assert(F.poly == 0x13)

    test "std_math_gf_vs_bare_gf_divergence":
      // Bare GF folds X^8 + X^8 mod 2 -> succeeds:
      F_bare = GF(2^8, X^8 + X^8 + X^4 + X^3 + X + 1)
      assert(F_bare.poly == 0x11b)
      // Qualified std.math.GF evaluates X=2 over Z -> 539 (0x21b, degree 9) -> crashes!
      F_qual = std.math.GF(2^8, X^8 + X^8 + X^4 + X^3 + X + 1)
  ```
  - **Command:** `./compiler/target/release/oven --format plain test eval04_repro.oven`
  - **Output (`exit 1` — Test 1 passes accepting degree-1 `X + 1` for `GF(2^4)`, Test 2 crashes on `std.math.GF`):**
    ```text
    wrong_degree_1_accepted_for_gf16   ✓ PASS
    std_math_gf_vs_bare_gf_divergence  ✗ FAIL  GF(2^8) polynomial 0x21b has degree 9, expected degree 8
    ```
    *(And `GF(2^64, x^64 + x^4 + x^3 + x + 1)` fails static checking with `[E_NAME_UNDEFINED] undefined identifier 'x'` while `GF(2^8, x^8 + x^4 + x^3 + x + 1)` passes.)*
- **Control (1-delta: pass exact degree-4 `X^4 + X + 1` to `GF(2^4, ...)` and `0x1000000000000001b` / `X^64 + X^4 + X^3 + X + 1` without duplicate terms):**
  - **Command:** `./compiler/target/release/oven --format plain test eval04_ctl.oven`
  - **Output (`exit 0`, `✓ PASS`).**
- **Family Instances:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1583-1609` (`"GF"` missing `(&p_big & &top) == 0` rejection)
  - `compiler/crates/proofoven-syntax/src/parser.rs:7506-7513` (bare `Expr::Ident("GF")` check missing `std.math.GF`, named args, and `u128` degree-64 folding)
  - `compiler/crates/proofoven-syntax/src/parser.rs:8198-8243` (`fold_gf2_poly` / `eval_gf2_poly` `u64` / `0..=63` cap)
- **General Fix:** (1) In `math.rs` `"GF"`, enforce `(&p_big & &top) != BigInt::zero()` and return an explicit degree-mismatch error (`expected degree {deg}, got {actual_deg}`) whenever bit `deg` is absent. (2) Upgrade `fold_gf2_poly` / `eval_gf2_poly` from `u64` (`0..=63`) to `u128` (`0..=64`, emitting `Expr::BigInt`), trigger it on both `GF` and `std.math.GF` (including named `poly = ...` arguments), or represent `X` in the runtime prelude as a dedicated `Value::GfPolyIndeterminate` over $\mathbb{F}_2[X]$ so let-bound and qualified calls have identical $\mathbb{F}_2[X]$ semantics.

---

### `AUD-EVAL-05` — *(Incomplete `CHK-07` Fix)* `try_values_equal` Crashes on `x == None` / `x != None` Whenever `x` Is Non-`None`, Falsely Burning Honest Authenticated Decryption Wrappers (`E_SCHEME_ROUNDTRIP_FAILED`)

- **Class(es):** `SOUND-FN`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/mod.rs:406-410, 545-555, 984` (`try_values_equal`)
  ```rust
  // compiler/crates/proofoven-eval/src/stdlib/mod.rs:406-410 & 984
  pub fn try_values_equal(a: &Value, b: &Value) -> Result<bool, String> {
      match (a, b) {
          (Value::Unit, Value::Unit) => Ok(true),
          (Value::Bool(x), Value::Bool(y)) => Ok(x == y),
          ...
  // line 984:
  env.insert("None".to_string(), Value::Unit);
  ```
- **Observed vs. Expected:**
  - **Expected:** ProofOven's runtime prelude binds `None` to `Value::Unit` (`compiler/crates/proofoven-eval/src/stdlib/mod.rs:984`) and uses `T | None` (`Value::Bytes` / `Value::Map` on success, `Value::Unit` on failure `⊥`) as the documented decryption-failure / optional return convention across `Ascon.decrypt`, `Ascon.open`, `RSA_OAEP.decrypt` (`compiler/crates/proofoven-eval/src/stdlib/pk_sym_extra.rs:1193, 1446`), `ABE.decrypt`, `BroadcastEnc.decrypt`, `TraitorTracing.decrypt`, `PuncturedPRF.eval` (`compiler/crates/proofoven-eval/src/stdlib/frontier.rs:562-592`), `Lattice.modulus` (`compiler/crates/proofoven-eval/src/stdlib/lattice.rs:120`), and `io.read_json` (`compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:216`). Testing `pt == None` or `pt != None` must evaluate cleanly to `false` / `true` when `pt` is a valid decrypted `Bytes`/`Int`/`Map` value (just as `pt in {None}` already evaluates cleanly to `false` via `values_equal`!).
  - **Observed:** When `CHK-07` replaced `_ => false` with `Err(incomparable_values_error(a, b))` in `try_values_equal`, it matched `(Value::Unit, Value::Unit) => Ok(true)` **without** `(Value::Unit, _) | (_, Value::Unit) => Ok(false)`. Consequently:
    - When decryption **fails** (`pt == None`), `pt != None` compares `(Unit, Unit)` and returns `false` (works);
    - When decryption **succeeds** (`pt = Value::Bytes(...)`), `pt != None` or `pt == None` **crashes at runtime** with `cannot compare Bytes and Unit (incomparable types; convert explicitly with int()/bits(), e.g. int(x) or bits(x, n))` (and `int(None)` / `bits(None, n)` also crash!).
    - Wrapping `Ascon.decrypt` or `RSA_OAEP.decrypt` in a `scheme` with `verify pt != None else abort("tag verification failed")` passes `oven check` (`0 errors, 0 warnings`) and then **falsely burns in `oven bake` (`🔥 BURNT [E_SCHEME_ROUNDTRIP_FAILED]`, `exit 5`)** on Trial 1!
- **Reproduction:**
  ```oven
  level L2
  module AsconWrapperDemo:
    scheme CheckedAscon is SymEnc:
      keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      encrypt(k: Bits(128), m: Bits(128)):
        n <-$ Bits(128)
        (ct, tag) = Ascon.encrypt(key = k, nonce = n, aad = Hex(""), pt = m)
        return (n, ct, tag)
      decrypt(k: Bits(128), c) -> Bits(128):
        (n, ct, tag) = c
        pt = Ascon.decrypt(key = k, nonce = n, aad = Hex(""), ct = ct, tag = tag)
        verify pt != None else abort("tag verification failed")
        return pt
  ```
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean eval05_repro.oven`
  - **Output (`exit 5`, `🔥 BURNT`):**
    ```text
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [248ms]] ==
    Defect #1 · [E_SCHEME_ROUNDTRIP_FAILED] SchemeCorrectnessFailure · target `AsconWrapperDemo.CheckedAscon` · ✓ VERIFIED (re-executed)
      Summary: E_SCHEME_ROUNDTRIP_FAILED: AsconWrapperDemo.CheckedAscon round-trip check failed on trial 1
               (--seed 0xa1cf11066d523ac6): cannot compare Bytes and Unit (incomparable types; convert
               explicitly with int()/bits(), e.g. int(x) or bits(x, n))
    ```
- **Control (1-delta: replace `pt != None` with `not (pt in {None})`, which routes through `values_equal` instead of `try_values_equal`):**
  - **Command:** `./compiler/target/release/oven --format plain bake --no-lean eval05_ctl.oven`
  - **Output (`exit 0`, round-trip property passes on all trials):**
    ```text
    == ProofOven Bake — No Security Claims [○ NO CLAIMS [282ms]] ==
    Status   No security claims found to bake (0 unclaimed cryptanalysis witness(es) noted as warnings).
    ```
- **Family Instances:**
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:406-410` (`try_values_equal` missing `(Value::Unit, _) | (_, Value::Unit) => Ok(false)`)
  - `compiler/crates/proofoven-eval/src/vm.rs` (`BinOp::Eq` / `BinOp::Ne` calling `try_values_equal`)
- **General Fix:** Add `(Value::Unit, _) | (_, Value::Unit) => Ok(false)` immediately after `(Value::Unit, Value::Unit) => Ok(true)` in `try_values_equal` (or introduce a dedicated `Value::None` / `Option` variant that compares unequal to `Some(v)` / non-`None` values across both AST and bytecode VM evaluators, plus a user-visible `is_none(x)` stdlib predicate).

---

### `AUD-EVAL-06` — `ElGamal.encrypt` and `ElGamal.decrypt` Omit Identity-Key Rejection and Curve/Prime-Subgroup Validation, Enabling `sk = 0` Identity-PK Plaintext Recovery and Ristretto255 Small-Subgroup Key-Parity Oracles

- **Class(es):** `STDLIB-KAT`, `SOUND-FP`
- **Severity:** `HIGH`
- **Status:** `confirmed`
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/elgamal.oven:25-60`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7276-7315`
  ```oven
  // compiler/crates/proofoven-eval/stdlib/elgamal.oven:25-40 — checks only `__l0_ec_is_point(pk)`, never `pk != identity()` or `is_on_curve(pk)`!
  fn encrypt(pk, m: Int) -> Tuple:
    if not __l0_ec_is_point(pk):
      __l0_fail("ElGamal.encrypt pk must be an EC point")
    ...
    pkr = r * pk
    c2 = gm + pkr
    return (c1, c2)
  ```
- **Observed vs. Expected:**
  - *Distinct from Gate `G-A` §4.9 `DEEP-EVAL-05` (`is_on_curve` curve identity), `R2-STD-09` (`ABE`/`IPFE` identity-PK), and `DEEP-EVAL-21` (`ElGamal` `r=0` & 6.67% bias):* `compiler/crates/proofoven-ir/src/primitives.rs:1174` states that ProofOven's `Ristretto255` *"eliminates Curve25519 cofactor-8 small-subgroup attacks"*, and NIST SP 800-56A §5.6.2.3.2 / Project Wycheproof require public-key encryption and DH/ElGamal receivers to reject the point at infinity $\mathcal{O}$ and validate curve & prime-order subgroup membership.
  - While `BLS12_381.verify` (`compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7169`) explicitly rejects `pk.is_zero()` and `verify_dleq_proof` (`compiler/crates/proofoven-eval/src/stdlib/crypto.rs:4633`) explicitly checks `ec_is_on_curve(pt)`, **both** Layer-1 `compiler/crates/proofoven-eval/stdlib/elgamal.oven:25-60` and Layer-0 `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7276-7315` omit `pk != identity()` and `is_on_curve`:
    1. **Identity Public Key 100% Plaintext Leak (`pk = O`):** Passing `P256.identity()` or `Ristretto255.identity()` to `ElGamal.encrypt(pk, m)` succeeds without error and computes $c_2 = m \cdot G + r \cdot \mathcal{O} = m \cdot G$, allowing **any passive eavesdropper knowing zero secret key to call `ElGamal.decrypt(0, ct)` and recover `m` with 100% probability**.
    2. **Ristretto255 Small-Subgroup `sk mod 2` Key-Recovery Oracle:** Because `Ristretto255` points are represented internally as raw twisted-Edwards Ed25519 coordinate maps and `ec_scalar_mul` (`s * P`) skips `ec_is_on_curve`, passing the Ed25519 order-2 torsion point $T_2 = (0, 2^{255} - 20)$ (for which `Ristretto255.is_on_curve(T_2)` returns `false`) into `ElGamal.decrypt(sk, (T_2, O))` / `ElGamal.decrypt(sk, (T_2, T_2))` succeeds and leaks `sk mod 2` in a single query (classic Lim–Lee small-subgroup key-recovery oracle).
- **Reproduction:**
  ```oven
  // r8_elgamal_wycheproof_full.oven
  test "Wycheproof ElGamal: identity PK plaintext leak + Ristretto255 small-subgroup sk-parity oracle":
    ct_p256_id = ElGamal.encrypt(P256.identity(), 42)
    assert(ElGamal.decrypt(0, ct_p256_id) == 42)

    ct_rist_id = ElGamal.encrypt(Ristretto255.identity(), 137)
    assert(ElGamal.decrypt(0, ct_rist_id) == 137)

    p_ed = (2 ^ 255) - 19
    t2 = {"__type": "ECPoint", "curve": "Ristretto255", "inf": false, "x": 0, "y": p_ed - 1}
    assert(Ristretto255.is_on_curve(t2) == false)
    assert(ElGamal.decrypt(123456, (t2, Ristretto255.identity())) == 0)
    assert(ElGamal.decrypt(123457, (t2, t2)) == 0)
  ```
  - **Command:** `./compiler/target/release/oven --format plain test r8_elgamal_wycheproof_full.oven`
  - **Output (`exit 0`, all identity-PK plaintext leaks and small-subgroup oracle assertions succeed):**
    ```text
    == ProofOven Test [✓ 1 PASSED] ==
     r8_elgamal_wycheproof_full.oven | Wycheproof ElGamal: identity PK plaintext leak + Ristretto255 small-subgroup sk-parity oracle | ✓ PASS
    ```
- **Control (1-delta: `BLS12_381.verify(BLS12_381.identity_g2(), "msg", BLS12_381.identity_g1())` properly checks `if pk.is_zero()` and rejects with `false`, and honest `ElGamal.keygen(P256)` generates `pk != P256.identity()`):**
  - **Control Command:** `./compiler/target/release/oven --format plain test r8_elgamal_identity_pk.oven`
  - **Control Output (`exit 0`):** `good_pk != P256.identity()` passes and `BLS12_381.verify` returns `false` on `identity_g2()`.
- **Family Instances:**
  - `compiler/crates/proofoven-eval/stdlib/elgamal.oven:25-60` (`ElGamal.encrypt` and `ElGamal.decrypt` missing `is_on_curve` and `pk != identity()`)
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7276-7315` (Layer-0 `ElGamal.encrypt` and `ElGamal.decrypt` missing `ec_is_on_curve` and `!ec_points_equal(pk, &curve_identity(curve))`)
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs` (`EdPoint::from_value` / `P256Point::from_value` deserializing untrusted `Value::Map` coordinates into `ec_scalar_mul` / `ec_add` without enforcing curve & prime-order subgroup invariants, or exposing raw `"__type": "ECPoint"` maps instead of opaque validated point handles)
- **General Fix:** Enforce `ec_is_on_curve` (full curve equation + prime-order-`l` subgroup membership on `Ristretto255`) inside `EdPoint::from_value` / `P256Point::from_value` (or seal `ECPoint` as an unforgeable `Value::EcPoint` variant rather than a user-mutable `Value::Map`), reject `pk == curve_identity(curve)` in both `elgamal.oven` and `crypto.rs` `ElGamal.encrypt`, and validate `c1`/`c2` on the same curve and prime subgroup in `ElGamal.decrypt`.

---

## 3. Coverage & Negative Results (Hypotheses Tested That Turned Out Clean)

### Crates & Files Audited
- **Lean 4 Kernel, Metatheory, Measure, Quantum & Interop (`lean/ProofOven/`):**
  - `Kernel/PRHL.lean` (full), `Kernel/TreeForking.lean` (full), `Kernel/Agm.lean` (full), `Kernel/Lrat.lean` (full), `Kernel/StatePkg.lean` (full), `Kernel/HCoeff.lean` (full), `Kernel/Indiff.lean` (full), `Kernel/CostExpr.lean` (full), `Kernel/Cert.lean` (full), `Kernel/CoreV3.lean`, `Kernel/CoreV3Mac.lean` (full), `Kernel/CoreV3Sim.lean` (full), `Kernel/CoreV3Hybrid.lean` (full), `Kernel/CoreV3Correct.lean`, `Measure.lean` (full), `Quantum.lean` (full), `Metatheory/RewriteSoundness.lean` (full), `Interop/AeneasCertCheck.lean` (full), `Interop/EcosystemBridges.lean` (full).
- **Rust Lean Bridges, CertCheck, Rewrite & Prover (`compiler/crates/`):**
  - `proofoven-lean-bridge/src/{certcheck_v3_bridge.rs, certcheck_v3_slices234.rs, correct_v3.rs}` (full).
  - `proofoven-certcheck/src/{core_v3.rs, core_v3_mac.rs, core_v3_sim.rs, core_v3_hybrid.rs, core_v3_correct.rs, lrat.rs, rat.rs}` (full).
  - `proofoven-rewrite/src/{engine.rs, finite_verify.rs, rules.rs}`.
  - `proofoven-prover/src/{prover.rs, bound_algebra.rs, estimator.rs, assumption_resolve.rs, keyspace.rs, notions_lib.rs, recurrence.rs}`.
- **Syntax, IR, Evaluator & Stdlib Crypto (`compiler/crates/`):**
  - `proofoven-syntax/src/{lexer.rs, parser.rs}`.
  - `proofoven-ir/src/{adequacy.rs, assumptions.rs, bigo.rs, flow.rs, freshness.rs, invert.rs, limits.rs, primitives.rs, protocol_check.rs, resolve.rs, schemes.rs, stdlib_api.rs, threat.rs, type_canon.rs, typecheck.rs}`.
  - `proofoven-eval/src/{ct_audit.rs, eval.rs, runner.rs, vm.rs}` and `src/stdlib/{crypto.rs, dist.rs, frontier.rs, lattice.rs, legacy.rs, math.rs, mod.rs, pk_sym_extra.rs, self_hosted.rs, text_bytes.rs}` + embedded `stdlib/*.oven`.
- **Solvers, Lattice, Estimators & Cryptanalysis (`compiler/crates/`):**
  - `proofoven-solver/src/{bundled.rs, bv.rs, lrat.rs, qf_ff.rs, sat.rs, uf_lia.rs}` (full).
  - `proofoven-lattice/src/{bkz.rs, boneh_durfee.rs, constructions.rs, dlog.rs, enum_svp.rs, hnp.rs, lll.rs, rsa_audit.rs, sampling.rs, structure.rs}` (full).
  - `proofoven-estimators/src/{lib.rs, lpn.rs, lwe.rs, mq.rs, sd.rs}` (full).
  - `proofoven-cryptanalysis/src/{proto_falsify.rs, reduction_falsify.rs, smt_z3.rs, symmetric_trails.rs, targeted.rs, trace_equiv.rs, zk_detectors.rs}`.
- **Core CLI Verdicts (`compiler/crates/proofoven-cli/src/`):**
  - `audit.rs`, `bake.rs`, `compile.rs`, `estimate.rs`, `roast.rs`, `scheme_correct.rs`.

### Deprioritized / Skipped Per Gate `G-A` Instructions
- Peripheral UI, packaging, and editor surfaces (`website/`, `studio/`, `editors/`, `pantry`, `tui`, `diff.rs`, `exotic.rs`, `kernel.rs`, `proofoven-latex`, `proofoven-wasm`) were deprioritized per Gate `G-A` §3 instructions in favor of deep core language, kernel, prover, solver, estimator, and runtime cryptographic verification.

### Hypotheses Tested That Turned Out NOT to Be Bugs (Clean / Negative Results)
1. **Kim–Barbulescu Tower NFS on `BN254` vs. Generic Pollard-Rho (`compiler/crates/proofoven-prover/src/estimator.rs:619`):**
   - *Hypothesis:* Did `oven estimate --scheme bn254` naively assign `254 / 2 = 127` bits Pollard-rho instead of the ~100-bit Kim–Barbulescu (CRYPTO 2016) Tower NFS cost?
   - *Evidence (Clean):* `./compiler/target/release/oven --format plain estimate --scheme bn254` reported `100.0 b classical / 0.0 b quantum` (`TNFS(BN254)`), `Status: ⚠ BELOW TARGET`, `⚠ BURNT (WEAK)`, `exit 4`.
2. **`BLS12_381` `127.5` Display Rounding Split-Brain (`compiler/crates/proofoven-prover/src/estimator.rs:618, 1848`):**
   - *Hypothesis:* Because `0.5 * 255.0 = 127.5`, did `round1(127.5)` round up to `128.0` in the display header while failing `127.5 < 128.0` internally?
   - *Evidence (Clean):* `round1` rounds to 1 decimal place (`127.5`), so `oven --format plain estimate` consistently displayed `Provable: 127.5 b · Target: 128.0 b` with `⚠ WEAK` (`exit 4`) and `[E_COMPLEX_BELOW_TARGET]`.
3. **Baillie–PSW Primality Test `is_prime` (`compiler/crates/proofoven-eval/src/stdlib/math.rs:163-280`):**
   - *Hypothesis:* Could Carmichael numbers, strong Miller–Rabin pseudoprimes to fixed bases, or Lucas pseudoprimes fool `is_prime`?
   - *Evidence (Clean):* Live `oven roast` test passed every boundary (`-7, 0, 1, 2, 97, 101`), Carmichael numbers (`561`, `41041`), multi-base Miller–Rabin strong pseudoprimes (`2047`, `1373653`, `3215031751`, `3825123056546413051`, `318665857834031151167461`), and Selfridge Lucas pseudoprimes (`5777`, `10877`).
4. **NIST SP 800-38D `AES_GCM` Non-96-Bit IV `GHASH` & 32-Bit Counter Wrap (`compiler/crates/proofoven-eval/src/stdlib/crypto.rs:5845-6027`):**
   - *Hypothesis:* Did `AES_GCM` mishandle non-12-byte IVs (`J_0 = GHASH(H, {}, IV || 0^s || [len(IV)_bits]_64)`) or carry `inc_32` across the 32-bit boundary into byte 11?
   - *Evidence (Clean):* Matched NIST SP 800-38D Test Case 4 (60-byte non-96-bit IV + 20-byte AAD + 60-byte PT) bit-for-bit on both ciphertext and tag (`0x619cc5aefffe0bfa462af43c1699d050`), uses exact 32-bit big-endian `u32::wrapping_add(1)` on bytes `12..16`, and uses constant-time `ct_eq_bytes` tag verification.
5. **RFC 8439 `ChaCha20_Poly1305`, RFC 4493 `AES_CMAC`, NIST SP 800-232 `Ascon`, NSA `SPECK`, and FIPS 203 `MLKEM` (`crypto.rs`, `pk_sym_extra.rs`):**
   - *Evidence (Clean):* `ChaCha20_Poly1305` matched OpenSSL `ChaCha20Poly1305` bit-for-bit on 114-byte RFC 8439 §2.8.2 plaintext + AAD with exact `r`-clamping and $2^{130}-5$ reduction; `AES_CMAC` matched RFC 4493 §4 KATs (0B, 16B, 40B); `Ascon` matched finalized NIST SP 800-232 little-endian `Ascon-AEAD128`/`Ascon-Hash256` IVs; `SPECK` matched official ePrint 2013/404 Appendix C KATs; `MLKEM` `Compress_d` Barrett multiplier `10_321_340`, `ByteDecode_12 < 3329` modulus check on `ek` prior to hashing, and FO implicit rejection `J(z || c)` all audited clean.
6. **Lean 4 `Lrat.lean`, `HCoeff.lean`, `StatePkg.lean`, and `AeneasCertCheck.lean` Internal Proofs:**
   - *Evidence (Clean):* Verified zero `sorry`, zero `native_decide`, and zero custom axioms across all four Lean 4 files; `Lrat.lean`'s RAT resolution proof over integer literals, `HCoeff.lean`'s Patarin H-coefficient inequality over `FinDist`, and `StatePkg.lean`'s modular package composition theorems are internally sound in Lean 4 (distinct from the prover/bridge wiring gaps already listed in Gate `G-A` §4).
7. **`q_ary_perp` HNF Basis Construction Over Composite & Rank-Deficient Matrices (`compiler/crates/proofoven-lattice/src/constructions.rs:12-65`):**
   - *Evidence (Clean):* Verified the $(n+k)\times(k+n)$ block matrix $W = \begin{bmatrix} A^T \bmod q & I_n \\ q I_k & 0 \end{bmatrix}$ has exact determinant $q^k$ regardless of $\gcd(\det(A), q)$ or rank deficiency, and `hnf_mod_det(&w, &q^k)` extracts the exact canonical $n \times n$ HNF basis of $\Lambda_q^\perp(A)$.
8. **Pratt Parser Precedence & Right-Associativity (`compiler/crates/proofoven-syntax/src/parser.rs:7035-7235`):**
   - *Hypothesis:* Did `^` or logical implication `==>` parse left-associatively (`(2^3)^2 = 64` or `(false ==> false) ==> false = false`), or did `-2^2`, `3 & 1 == 1`, or `1 << 2 + 1` violate standard mathematical/Rust/Lean precedence?
   - *Evidence (Clean):* Live `oven test` confirmed `2 ^ 3 ^ 2 == 512`, `-2 ^ 2 == -4`, `false ==> false ==> false == true` (right-associative `(1, 1)` binding power), `3 & 1 == 1 == true`, and `1 << 2 + 1 == 8`.
9. **Pure-Rust Solver Kernels (`bv.rs`, `lrat.rs`, `sat.rs`, `qf_ff.rs`, `uf_lia.rs`):**
   - *Evidence (Clean):* Audited `bv.rs` (signed/unsigned division-by-zero total semantics, overflow-free shifts, and model re-verification), `lrat.rs` & `sat.rs` (1-based clause ID alignment, tautology/duplicate-literal ingestion, level-0 conflict hint generation, and independent `verify_lrat`), `qf_ff.rs` (`x^p - x mod f` + Cantor–Zassenhaus splitting, `p == 2` special case, Rabinovitch `aux * (v - w1[v]) - 1 == 0` disequality witness uniqueness, and `verify_qfff_model`), and `uf_lia.rs` (exact `DeltaRat` Bland's-rule Simplex + Nelson–Oppen `lt`/`gt` splitting with full `UfliaModel::verify` post-check). Every solver independently re-verifies `Sat` models before returning.
10. **Layer-1 Self-Hosted `ABE` (BSW07 CP-ABE), `FROST` Lagrange Binding, and `ntt`/`intt` Mod-3329 Negative Coefficients (`frontier_advanced.oven`, `math.rs`):**
    - *Evidence (Clean):* Verified BSW07 pairing cancellation $e(D, C) \cdot \prod (e(D_{a_i}^{-\lambda_i}, C_i) e(C'_i{}^{\lambda_i}, D'_{a_i})) = e(g_1, g_2)^{\alpha s}$ in `ABE.decrypt`, degree-$(t-1)$ polynomial binding in `FROST`, and exact mod-3329 round-trip `intt(ntt([-1, 1, -2, 0, ...])) == [3328, 1, 3327, 0, ...]`.
11. **Lean 4 Tier-B & Interop Modules (`Measure.lean`, `Quantum.lean`, `Indiff.lean`, `CostExpr.lean`, `Cert.lean`, `EcosystemBridges.lean`):**
    - *Evidence (Clean):* Audited all six modules in full (zero `sorry`, zero custom axioms — Spec 16 `PC-06`'s custom QROM axioms in `Quantum.lean` were cleanly converted into explicit named hypotheses `QromSemiclassicalO2HBound` and `QromUnruhO2HBound`). Verified `(ε, δ)`-DP sequential/parallel/post-processing theorems, Laplace/Gaussian sufficiency, CKKS multiplicative-depth noise bounds, MRH04 indifferentiability composition, BDPA08 sponge & CDMP05 chop-MD bounds, `Alpha26` codec bijection, and `VCVio`/`SampCert`/`CompPoly`/`ArkLib` bridge invariants.
12. **Independent `proofoven-certcheck` Mirrors & Exact Rationals (`rat.rs`, `lrat.rs`, `core_v3_{mac,sim,hybrid}.rs`):**
    - *Evidence (Clean):* Verified `NonNegRat` / `RatBound` exact reduced `BigUint` arithmetic (`MAX_DESER_DECIMAL_DIGITS = 20_000`, strict duplicate-JSON-key rejection), `lrat.rs` (`lit == 0 || lit == i64::MIN` guard, strict monotonic IDs, RUP unit propagation, and final empty-clause requirement), and 1-to-1 parity between `core_v3_{mac,sim,hybrid}.rs` and `CoreV3{Mac,Sim,Hybrid}.lean`.
13. **Bundled Industrial Solvers & Lattice Number-Theoretic Kernels (`bundled.rs`, `lll.rs`, `bkz.rs`, `hnp.rs`, `dlog.rs`, `boneh_durfee.rs`, `rsa_audit.rs`, `structure.rs`):**
    - *Evidence (Clean):* Verified `solve_cnf_cadical` checks every `Sat` assignment via `formula.eval` and every `Unsat` LRAT trace via `verify_lrat` (falling back to pure-RUP CaDiCaL and pure-Rust CDCL when RAT inprocessing occurs); verified `lll_with_transform`, `bkz_with_transform` (`|det(U)| == 1`), Bareiss `det_sq`/`dual_scaled` (`denom^2 == det_sq` for unimodular-GCD lattices), and concrete candidate re-verification in `solve_hnp_lattice`, `bsgs_mod_p`, `pollard_rho_mod_p`, `boneh_durfee_factor`, `wiener_continued_fraction_check`, and `hastad_crt_root_check`.
14. **Round 5 Multi-Surface Algebra & Public-Key Convergence Battery (`BLS12_381`, `P256`, `P384`, `Ristretto255`, `RSA_OAEP`, `RSA_PSS`, `Paillier`, `Shamir`, `GF(2^64)`, `Matrix(Z(p))`):**
    - *Evidence (Clean):* Live `oven test` / `oven eval` battery verified `BLS12_381.verify` subgroup and identity-PK (`pk == 0_G2`) rejection, `BLS12_381.pairing_check` bilinearity, `P384` compressed serialization round-trips, RFC 8017 `RSA_OAEP` wrong-label rejection & constant-time unpadding (`ct_audit_rsa_oaep_unpad`), RFC 8017 `RSA_PSS` top-bit masking & wrong-salt-length rejection, `Paillier` additive homomorphism mod $n^2$, `Shamir` 3-of-5 Lagrange reconstruction over $\mathbb{F}_{65537}$, full-width `GF(2^64, 0x1000000000000001b)` distributivity and inversion, and exact modular `Matrix(Z(257), [[2, 1], [5, 3]])^-1`.
15. **Round 6 Creative Block-Cipher Modes, Long-Key HMAC, Time-Lock Puzzles, and Frontier Collusion/Revocation/ORAM Battery (`AES_CTR`, `AES_CFB`, `AES_OFB`, `HMAC_SHA256`, `GoldwasserMicali`, `LatticeTLP`, `PuncturedPRF`, `ABE`, `BroadcastEnc`, `TraitorTracing`, `PathORAM`):**
    - *Evidence (Clean):* Live `oven test` battery verified `AES_CTR` 128-bit counter wrap across `0xff..ff -> 0x00..00`, `AES_CFB` and `AES_OFB` 37-byte multi-block + partial-tail encryption/decryption, `AES_CMAC` subkey doubling when $\text{MSB}(L) = 1$, RFC 4231 Test Case 6 131-byte key `HMAC_SHA256` (`0x60e43159...f0ee37f54`), `GoldwasserMicali` quadratic-residuosity round-trips, `LatticeTLP` sequential `unlock` vs $O(1)$ `trapdoor_unlock` parity, `PuncturedPRF` GGM copath evaluation and `None` return at the punctured point, `ABE` (BSW07) collusion resistance when mixing `sk_Alice["D"]` + `sk_Alice["attr_keys"]["A"]` with `sk_Bob["attr_keys"]["B"]` against a 2-of-2 policy, `BroadcastEnc` NNL01 revoked-user rejection under tampered `recipient_set`, `TraitorTracing` PLBE black-box tracing of colluding keys `[sk_2, sk_4]`, and `PathORAM` oblivious write/read persistence.
16. **Rounds 7–8 Literature & Wycheproof Negative Controls (`CoreV3Hybrid` Zero-Bound Cancellation, `Z(2)` Runtime Modular Addition, and `BLS12_381.verify` Rogue Zero-Key Rejection):**
    - *Evidence (Clean):* Verified that Slice 4 `HybridPKE` with cancelled zero bound `Adv(IND_CPA(K)) + Adv(OT_IND(D)) + (0 - Adv(IND_CPA(K)) - Adv(OT_IND(D)))` is caught at Stage 3 before reaching `extract_hybrid_bound_coeffs` (`[E_REDUCTION_FALSIFIED] claimed zero advantage bound (0), but proof hops accumulate non-zero loss`, `exit 5`); verified that `a <-$ Z(2); a + 100` evaluates in `ZMod(2)` (`0 (mod 2)` rather than raw integer `100..101`); and verified that `BLS12_381.verify(BLS12_381.identity_g2(), msg, BLS12_381.identity_g1())` explicitly checks `pk.is_zero()` (`compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7169`) and returns `false` against CVE-2022-39253-class zero-key universal forgeries.

---

## 4. Anything That Could Not Be Verified

1. **Live CLI Triggering of `TreeForking.lean`, `Agm.lean`, `PRHL.lean`, and `mq.rs` Underdetermined `(n > m)` (`AUD-KRN-07..09`, `AUD-EST-03`):**
   - Currently, V2 Lean emission (`certcheck_v2_bridge.rs`) does not invoke `TreeForking.checkTreeForkingClaim` or `Agm.bls_multisig_agm_sound` (already tracked as `S17-A-02` in Gate `G-A` §4.4), and `oven estimate --scheme` exposes only the 3 square presets `mq-128`/`192`/`256` (`n == m`) rather than parameterized `MQ(n, m, q)`. Those four findings were verified mathematically against their exact Lean 4 / Rust definitions and marked `(read-only)`.
2. **External Tier-2 Toolchains (Tamarin / ProVerif / SageMath / cvc5):**
   - Not required or invoked; all checks ran against the self-contained pure-Rust + Lean 4.16.0 workspace (`compiler/target/release/oven`).

---

## 5. Randomized Exploration Log

1. *Q: What happens if a user writes Step 8b-mandated named arguments `AES128.encrypt(pt = k, key = m)` in swapped order inside a V3 Slice 2 MAC or Slice 4 Hybrid PKE, or uses `@roles(msg = "m", pk = "pk")` on Slice 1 ElGamal?*
   - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-01`)** — all three V3 bridges ignore `CallArg.name` and `@roles`, certifying key-leaking/IND-CPA-broken schemes in live Lean 4 (`✓ BAKED`) while falsely rejecting honest named/`@roles` implementations!
2. *Q: What if a V3 Slice 2 MAC has a 128-bit key (`keygen() -> Bits(128)`) but returns a 1-bit tag typed as `Z_2` instead of `Bits(1)`?*
   - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-02`)** — `extract_bits_width(ret)` returns `None` for `Z_2` and falls back to `extract_bits_width(keygen_ret) = Some(128)`, certifying a 1-bit MAC with bound `q_V / 2^128` (`124 bits`, `✓ BAKED`) via live Lean 4!
3. *Q: Does Slice 2 `CoreV3Mac` actually verify the body of `reduction R_Mac(A)`, or can `distinguish(f): return not (0 in {})` pass live Lean 4?*
   - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-03`)** — `R_Mac` is never lowered; any `not (_ in _)` anywhere in `distinguish` sets `checks_fresh_msg = true` and bakes to `✓ BAKED`!
4. *Q: In Slice 3 `CoreV3Sim`, what happens if Round 1 sends raw plaintext (`ct = msg; Sender -> Receiver: ct`) and Round 2 overwrites local variable `ct = (msg + pad) % 257` without sending it?*
   - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-04`)** — `info.all_assigns` overwrites Round 1's `ct` with Round 2's expression, so Lean 4 certifies a plaintext-transmitting protocol as `TVD = 0`, `∞ (IT) b`, `✓ BAKED`!
5. *Q: Can an honest Slice 1 ElGamal V3 `.cert.json` verify with `oven verify-cert --source --both` against a modified `.oven` file whose `decrypt` returns `c1 ^ sk` (never reading `c2`)?*
   - **Result:** **Confirmed (`AUD-KRN-05`, materially broader than §4.5)** — `decrypt` is completely absent from Slice 1 lowering and `core_blake3`, producing an identical BLAKE3 digest and `✓ ACCEPTED`!
6. *Q: What happens in L3 `CoreV3Correct` when `verify false else abort(...)` appears inside an `if c == c:` branch of `decrypt`?*
   - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-06`)** — `lower_block` clones `pre_t`/`pre_e` for `Stmt::If` and drops both on return, proving unconditional correctness in live Lean 4 (`✓ proved`) for an always-aborting `decrypt`!
7. *Q: Does `TreeForking.lean` reject `branching > challengeSize` (e.g., extracting 3 distinct challenges when `|C| = 2`), and does it include the `(Q + 1)` random-oracle query factor for Fiat–Shamir?*
   - **Result:** **Novel `HIGH` kernel bug (`AUD-KRN-07`, `(read-only)`)** — `r.branching - 1 ≤ r.challengeSize` allows `branching = challengeSize + 1` (making `exactTreeError = 1` vacuous!) and `TreeForkingSpec` omits `Q` (`q_H`) completely.
8. *Q: Does `Agm.lean`'s `bls_multisig_agm_sound` enforce Proof-of-Possession / BDN18 weights or check `1 + a_1 != 0 mod p` against the classic rogue-key representation `pk* = g * pk_1^-1`?*
   - **Result:** **Novel `HIGH` kernel bug (`AUD-KRN-08`, `(read-only)`)** — no `1 + a_1 != 0` check; docstring falsely claims plain `pk_agg = pk_honest * pk*` has zero rogue-key cancellation gap.
9. *Q: Does `BoundExpr::check_le` remain sound on strictly non-negative bounds when the same assumption or variable appears multiple times (`Adv(ddh(G)) + Adv(DDH(G))` or `(q_H + q_H + q_H + q_H)^2 / 2^lambda`)?*
   - **Result:** **Novel `CRITICAL` bug (`AUD-PRV-01`)** — unconsumed claimed terms + set-inclusion `numer_dominated_by` allow `3 * Adv(DDH(G)) <= Adv(DDH(G))` in Stage 3 and `16 * q_H^2 / 2^lambda <= (q_H + 1)^2 / 2^lambda` in both Stage 3 and `certcheck`!
10. *Q: How does `oven estimate` evaluate a compound statistical bound `(q_H^2 * delta) / 2^lambda` when `q_H = 2^30, delta = 2^70, lambda = 128` (true advantage `4 >= 1`, 0 bits)?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-EST-01`)** — `split_base_pow` splits at the `^` in `q_H^2 * delta`, fails `parse::<usize>()` on `"2 * delta"`, defaults exponent to `1`, drops `* delta` (and any undefined identifiers after `^`!), and reports `98.0 b ✓ OK`!
11. *Q: How does `oven estimate` rate finite-field `DDH(2048)` vs `RSA(2048)`, `BN254`, `BLS12_381`, and `BDH(Curve.P256)`?*
    - **Result:** `BN254` (`100.0 b` TNFS `⚠ WEAK`) and `BLS12_381` (`127.5 b ⚠ WEAK`) were **clean**; `DDH(2048)` (`1024.0 b ✓ OK` instead of `~110.1 b` GNFS) and `BDH(Curve.P256)` (`128.0 b ✓ OK` on a non-pairing curve) uncovered **novel `CRITICAL` bug (`AUD-EST-02`)**!
12. *Q: Does `Lattice.cvp_exact` return the true closest vector for a rank-2 lattice embedded in $\mathbb{Z}^3$ when the target has a non-zero orthogonal 3rd coordinate $[1, 5, 2^{520}]$?*
    - **Result:** **Novel `HIGH` bug (`AUD-LAT-01`)** — `rel_norm_sq` divides by `ref_dist_sq` ($\approx 2^{1040}$), underflows `<= 1e-300` on node 1, and silently returns `[0, 0, 0]` instead of `[5, 8, 0]` with zero warnings!
13. *Q: Does Stage 2's new `[BRK-22]` generic brute-force key search catch a 1-bit key on a realistic 3-argument nonce-based `SymEnc` (`encrypt(key: Bits(1), nonce: Bits(96), pt: Bytes)`), and how does Stage 2 treat private helper functions inside a `scheme`?*
    - **Result:** **Novel `HIGH` bug (`AUD-CA-01`)** — 3-arg `encrypt` is completely skipped (`NO WITNESS`), while private helper functions (`cand.method_role() == None`) inside a secure `AES128` scheme are attacked as top-level ciphers and falsely burn the scheme!
14. *Q: What happens when a `zk_tx` or circuit function uses `if sel == 0: verify out == a else: verify out == a + 10` under `oven attack --pillar zk`?*
    - **Result:** **Novel `HIGH` bug (`AUD-CA-02`)** — both branches are flattened into a single conjunctive RREF system over `F_65537`, emitting a false `re-executed` `E_ZK_OVERCONSTRAINED_INCONSISTENT` (`0 == 10 mod 65537`)!
15. *Q: Does `freshness.rs` catch a static `state:` pad/nonce reused across `on query(m):` oracle handlers in a reactive protocol or game?*
    - **Result:** **Novel `HIGH` bug (`AUD-IR-01`)** — `OnHandler` clones `henv` at `loop_depth = 0` and discards `henv` without merging uses back into `env`, passing `oven check` (`0 errors, 0 warnings`) and `oven attack` (`NO WITNESS`)!
16. *Q: Do `std.linalg.inv(M)` and `M^-1` agree on `Matrix(GF(2^8), ...)` (e.g. AES MixColumns or singular $\text{GF}(2^8)$ matrices), and are official KATs for `is_prime`, `AES_GCM` (NIST SP 800-38D TC4), `ChaCha20_Poly1305` (RFC 8439), `AES_CMAC` (RFC 4493), `Ascon` (SP 800-232), `SPECK`, and `MLKEM` (FIPS 203) bit-exact?*
    - **Result:** Official crypto KATs and Baillie–PSW `is_prime` all passed bit-for-bit (**clean**), while `std.linalg.{inv, rref, mat_mul}` uncovered **novel `HIGH` bug (`AUD-EVAL-01`)** (erasing `GF(2^8)`/`Z(p)` to BN254 + silently dropping named arguments `p = 17`), `stub F -> Byte` uncovered **`AUD-EVAL-02`**, and `AdaptorSig.extract` uncovered **`AUD-EVAL-03`**.
17. *Q (Round 2): Does Slice 4 `CoreV3Hybrid` check the argument passed to `K.encaps(...)` or reject reusing a One-Time `OT_IND(D)` DEM key `ss` across two `D.encrypt(ss, ...)` calls inside `HybridPKE.encrypt`?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-10`)** — `K.encaps(m)` (leaking secret plaintext `m` as the KEM public key!) and `c_kem <- D.encrypt(ss, m); c_dem <- D.encrypt(ss, m)` (Two-Time reuse of a One-Time DEM key + dropping `c_kem`) both produce the exact same `core_blake3` digest and bake to `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `128 bits classical`)!
18. *Q (Round 2): What happens when L3 `CoreV3Correct` proves `XorScalar` on `encrypt(k: Bits(128), m: Bits(8)) -> Bits(8): return m xor k`, where `k` and `m` have different bit widths?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-KRN-11`)** — `canon_to_domain` erases `Bits(128)` to `AnyNat` and `Bits(8)` to `Nat(256)`, and `verify-cert --both --source` dual-certifies `MismatchedOtpNoAuto_correct` in live Lean 4 (`✓ ACCEPTED`) for a scheme that crashes on 100% of runtime inputs (`expected Byte/Int, got Bytes` / `xor_bytes requires equal-length byte strings`)!
19. *Q (Round 2): Can a theorem in Stage 3 cite itself circularly (`theorem T ... by egg(T)`), cite a non-lemma `protocol`/`game` (`by egg(ActiveLeakProto)`), or cite an unrelated reflexivity `lemma` (`G_Triv === G_Triv`) to discharge `case corrupt(...)` of a plaintext-leaking protocol?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-PRV-02`)** — `self.known_decls` contains all top-level declarations, `check_cited_lemma_proved` skips all non-`Lemma` symbols, `headers.claim` is discarded, and `in_declared_sim_case` sets `mechanically_verified = true`, baking `P1 -> P2: declassify(secret)` to `◌ PROOFED` (`Provable: ∞ (IT) b`, `0` admits)!
20. *Q (Round 2): Are `2^3^2`, `-2^2`, and `false ==> false ==> false` parsed with mathematically sound associativity/precedence, and how does `GF(2^n, poly)` handle wrong-degree polynomials (`GF(2^4, X + 1)`) or `GF(2^64, x^64 + x^4 + x^3 + x + 1)`?*
    - **Result:** Precedence and right-associativity of `^` and `==>` were **clean**, while `GF(2^n, poly)` uncovered **novel `HIGH` bug (`AUD-EVAL-04`)** (silently inventing an implied $X^n$ term for degree-$<n$ polynomials like `GF(2^4, X + 1)`, failing with `E_NAME_UNDEFINED` on lowercase `x^64`, and diverging between `GF(...)` and `std.math.GF(...)`).
21. *Q (Round 3): What happens in `oven attack --pillar zk` (both `UnderConstrainedCircuitDetector` and Pillar 6.4b Linear-First `AC4`) when a `@zk_circuit` function reassigns an accumulator variable (`acc = wit_w1; acc = acc + wit_w2` or `x = pub_in; x = x + 1`)?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-CA-03`)** — non-SSA lowering emits `acc - (acc + wit_w2) = 0`, cancelling `acc - acc` to `wit_w2 = 0` and certifying a 65,537-collision split circuit as `✓ AC4 linear-first verified unique witness` (`NO ATTACK FOUND WITHIN MODEL`, `exit 0`), while falsely burning valid `x = pub_in; x = x + 1; assert(wit_w == x)` as `OVER-CONSTRAINED UNSAT` (`exit 5`)!
22. *Q (Round 3): How does `keyspace.rs` / `assumption_resolve.rs` estimate key entropy when a game passes `key = k xor k` (0 bits), `key = k[0..1] || 0:120` (8 bits), `key = b || b || ... || b` (8 bits), or when `keygen() -> (pk: Bits(248), sk: Bits(8))` returns a public/secret key tuple?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-EST-04`)** — all four 0-bit and 8-bit keys are rated at `128.0 b ✓ OK` (`exit 0`, +120 to +128 bits inflation), including counting public-key bits `pk` as secret-key entropy!
23. *Q (Round 3): Why did `Classic-McEliece-348864`, `BIKE-L1`, and `HQC-128` report `Stern/Dumer ISD` as the bottleneck instead of `BJMM ISD`?*
    - **Result:** **Novel `HIGH` bug (`AUD-EST-05`)** — asymmetric `extra = log2(n)` in `bjmm_attack` (vs `0.0` in `stern_attack`) plus restricted `p >= 4, l >= 8` and unsplit base lists make `BJMM ISD` report `+12.6 b` classical and `+18.2 b` quantum *more* work than `Stern/Dumer` on `HQC-128` (`93.5 b` quantum > 1962 `Prange ISD = 80.3 b`!).
24. *Q (Round 3): Can `sat.rs`, `qf_ff.rs`, or `uf_lia.rs` return an unverified `Sat` witness or mishandle `p = 2` / non-integer branch-and-bound / duplicate CNF literals?*
    - **Result:** **Clean** — all three pure-Rust solvers independently re-verify every `Sat` model against all original input constraints (`formula.eval`, `verify_qfff_model`, `UfliaModel::verify`) before returning, and `sat.rs` emits valid LRAT proofs verified by `verify_lrat`.
25. *Q (Round 4): What happens if a user queries `oven estimate --scheme` on broken `sha-0`, 80-bit `present-80` (whose `"present"` prefix is explicitly whitelisted in `compiler/crates/proofoven-cli/src/estimate.rs:240`), or 112-bit `sha224`/`sha3-224`?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-EST-06`, incomplete Spec 16 `ES-08` fix)** — `estimate_classical_fallback` matches `starts_with("aes" | "sha" | "chacha" | "ascon" | "present")` and `estimate_symmetric` falls back to `GenericSymmetric/Grover` (`128.0 b ✓ MEETS TARGET`, `exit 0`) for every uncatalogued name under those prefixes!
26. *Q (Round 4): What happens if an AEAD protocol derives per-record nonces per RFC 8446 §5.3 (TLS 1.3) / NIST SP 800-38D §8.2.1 (`nonce_i = static_iv xor pad_be(seq_i)` or `base_iv + ctr_i`), or if a deterministic `SymEnc` includes an unreachable `if false: r <-$ Bits(128); return r`?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-IR-03`)** — `freshness.rs`, `flow.rs`, and `BRK-25` conflate every `xor`/`xor_bytes`/`+`/`-` on a `<-$` sample with Vernam OTP encryption, falsely burning TLS 1.3 / Ascon per-record AEAD nonce schedules (`🔥 BURNT`, `exit 5`) across `check`, `attack`, and `bake`, while `flow.rs`'s MAY-union silences `W_SCHEME_DETERMINISTIC_ENCRYPT` on dead-branch deterministic `SymEnc`!
27. *Q (Round 4): What happens when a user checks `pt != None` or `pt == None` on the result of `Ascon.decrypt` or `RSA_OAEP.decrypt` (which return `Bytes` on valid ciphertexts and `None` / `Value::Unit` on invalid ciphertexts)?*
    - **Result:** **Novel `HIGH` bug (`AUD-EVAL-05`, incomplete `CHK-07` fix)** — `try_values_equal` handles `(Unit, Unit)` without `(Unit, _) | (_, Unit) => Ok(false)`, crashing on every valid ciphertext (`cannot compare Bytes and Unit`) and falsely burning honest AEAD wrappers in `oven bake` (`🔥 BURNT [E_SCHEME_ROUNDTRIP_FAILED]`)!
28. *Q (Round 5): Do `Measure.lean`, `Quantum.lean`, `Indiff.lean`, `CostExpr.lean`, `Cert.lean`, or `EcosystemBridges.lean` contain any remaining custom axioms, `sorry`s, or vacuous arithmetic bounds?*
    - **Result:** **Clean (`0 CRITICAL / 0 HIGH`)** — all six Lean 4 files compile with zero `sorry` and zero custom axioms, and their rational inequalities (DP composition, Laplace/Gaussian sufficiency, CKKS noise envelope, MRH04 indifferentiability, BDPA08/CDMP05 bounds, `QueryBound` max-queries) hold without vacuity.
29. *Q (Round 5): Do `proofoven-certcheck` (`rat.rs`, `lrat.rs`, `core_v3_{mac,sim,hybrid}.rs`), `bundled.rs` (`CaDiCaL` + `HiGHS` + FBBT), or `proofoven-lattice` (`lll`, `bkz`, `hnp`, `dlog`, `boneh_durfee`, `rsa_audit`, `structure`) exhibit any overflow, unverified witness, or Rust↔Lean checker divergence?*
    - **Result:** **Clean (`0 CRITICAL / 0 HIGH`)** — `lrat.rs` explicitly rejects `i64::MIN` and trailing hints, `CaDiCaL` independently verifies both `Sat` models and `Unsat` LRAT proofs, and every lattice/number-theoretic solver re-verifies recovered witnesses and unimodular transforms (`|det(U)| == 1`).
30. *Q (Round 5): Do `BLS12_381.verify` (identity PK `0_G2`, wrong message, subgroup check), `P384` compressed point round-trips, RFC 8017 `RSA_OAEP` / `RSA_PSS` (wrong label, wrong salt length, top-bit masking), `Paillier` additive homomorphism, `GF(2^64)` full-width inversion, and `Matrix(Z(257))^-1` all hold under live randomized testing?*
    - **Result:** **Clean (`0 CRITICAL / 0 HIGH`)** — all Round 5 differential and algebraic probes passed with zero novel defects.
31. *Q (Round 6): How do `parse_bound_ast`, `"forking"`, and `estimator.rs` interact on Pointcheval–Stern / Bellare–Neven square-root bounds `sqrt(q_H * Adv(DLOG(G)))`, `check_bound 1048576 * sqrt(Adv) <= sqrt(1048576 * Adv)`, `by forking(...) | loss: Adv(...)`, and multi-hop theorems combining `by forking(DLOG(Curve.P521))` with `by reduce PRF(AES128)`?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-PRV-03`)** — `parse_bound_ast` leaves coefficients un-square-rooted inside `sqrt(c * Adv)` (baking a false $1,024\times$ L3 `check_bound` to `◌ PROOFED`, `exit 0`, while double-charging `log2(q_H)` on `sqrt(q_H * Adv)`), `"forking"` accepts linear `loss: Adv(...)` without `sqrt`, and theorem-wide `has_forking` halves unrelated `PRF(AES128)` bounds from `128.0 b` to `64.0 b` (`32.0 b` quantum)!
32. *Q (Round 6): What happens under `oven bake --certify-both` on the simplest possible `level L3` 1-byte `SymEnc` cipher (`encrypt(k: Bits(8), m: Bits(8)) -> Bits(8): return m xor k`) vs 9-bit `Bits(9)`?*
    - **Result:** **Novel `HIGH` bug (`AUD-KRN-12`)** — `Bits(9)` selects `XorScalar` and passes live Lean 4 in `1.0s` (`exit 0`), whereas `Bits(8)` (`256 * 256 = 65,536 <= 100,000`) is forced onto `CorrectProof::Exhaustive`, accepted by Rust `proofoven-certcheck`, and rejected after `28.3s` by Lean 4 with a deterministic `whnf` 200,000-heartbeat timeout (`sorryAx`, `◔ UNDERBAKED`, `exit 3`)!
33. *Q (Round 6): Can two colluding `ABE` users mix secret-key components (`D` from Alice + `attr_keys["B"]` from Bob) to break a 2-of-2 BSW07 policy, can a revoked `BroadcastEnc` user tamper with `recipient_set`, or do `AES_CTR` ($2^{128}-1$ wrap), `AES_CFB`/`AES_OFB` (partial blocks), RFC 4231 131-byte-key `HMAC_SHA256`, `LatticeTLP`, `PuncturedPRF`, `TraitorTracing`, or `PathORAM` fail adversarial edge cases?*
    - **Result:** **Clean (`0 CRITICAL / 0 HIGH`)** — all 11 primitives in the Round 6 adversarial stdlib/frontier battery passed (`3/3` test suites green).
34. *Q (Round 7 — `egg` Semilattice & Binder Pitfalls): What happens in `by egg` when an algebraic identity cancellation (`k xor k -> 0`, `m xor 0 -> m`) precedes a distributional One-Time-Pad elimination (`k xor m -> k`), or when a user proves modular OTP over `Z(257)` / `Z_257` / `ZMod(257)`?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-PRV-04`)** — `CryptoAnalysis::merge_data` erases `m`'s `BitVec(128)` domain to `None` on `m xor 0 -> m`, `alpha_normalize` leaks `$t$b$128` onto De Bruijn binders and crashes `replay_trace_with_facts` with `🔥 BURNT [E_PROVER_REWRITE_FAIL]` (`exit 5`) on a valid zero-TVD `level L3` theorem, and `Z(257)` (runtime-only) vs `Z_257` (untyped) vs `ZMod(257)` (prover-only, `% 257` burns `exit 5`) makes modular OTP unprovable in `by egg`!
35. *Q (Round 7 — Picus/Circomspect ZK Pitfalls): How does `oven attack --pillar zk` handle a standard 2-to-1 Merkle/note commitment `commitment == Poseidon2(secret, nullifier)` vs an under-constrained 65,536-witness bilinear product `wit_x * wit_y == pub_prod` accompanied by a public-only check `pub_tag == Poseidon2(pub_prod)`?*
    - **Result:** **Novel `HIGH` bug (`AUD-CA-04`)** — `non_range_eq_count < num_private` falsely burns valid `commitment == Poseidon2(secret, nullifier)` (`exit 5`), whereas public-only `pub_tag == Poseidon2(pub_prod)` satisfies `non_range_eq_count == 2 == num_private` and sets `non_poly_stmts = 1 > 0` in `bake.rs`, blinding both `oven attack --pillar zk` (`NO WITNESS`, `exit 0`) and `oven bake` (`◌ PROOFED`, `exit 0`)!
36. *Q (Round 8 — `lattice-estimator` FHE Pitfalls): Does `LWE(n=1300, q=1073741824, sigma=3.2, m=2600, secret_sigma=0.5)` in `refine ... estimators:` pass `m` and binary-secret `secret_sigma = 0.5` through to `proofoven-estimators`'s Bai–Galbraith rebalancing and Hybrid MITM attacks?*
    - **Result:** **Novel `CRITICAL` bug (`AUD-EST-07`)** — `eval_estimator_directive` and `estimate_lwe_params_core_svp` silently discard `m` and `secret_sigma`, hardcoding `m = n` and `secret_sigma = sigma = 3.2` and certifying a `< 116.5 b` binary-secret FHE parameter set at `132.3 b ✓ OK` (`exit 0`)!
37. *Q (Round 8 — Quantum Hash/PRF Notion Pitfalls): How does `oven estimate` under `target: quantum 128 bits` score `CR(HMAC_SHA256)` vs 256-bit keyed `PRF(BLAKE3)` and preimage `OWF(SHA256)`?*
    - **Result:** **Novel `HIGH` bug (`AUD-EST-08`)** — `estimate_catalogued_symmetric` ignores the security notion wrapper, certifying `CR(HMAC_SHA256)` at `128.0 b ✓ OK` (`exit 0`, above the $85.3\text{ b}$ BHT collision bound) while falsely burning 256-bit keyed `PRF(BLAKE3)` and `OWF(SHA256)` at `85.0 b ⚠ BURNT (WEAK)` (`exit 4`)!
38. *Q (Round 8 — Project Wycheproof Identity-Key & Small-Subgroup Pitfalls): Do `BLS12_381.verify` and `ElGamal.{encrypt, decrypt}` reject point-at-infinity public keys (`0_G2`, `P256.identity()`, `Ristretto255.identity()`) and cofactor-8 small-subgroup torsion points `(0, 2^255 - 20)` on `Ristretto255`?*
    - **Result:** `BLS12_381.verify` properly checked `pk.is_zero()` (**clean**), whereas `ElGamal` uncovered **novel `HIGH` bug (`AUD-EVAL-06`)** — `ElGamal.encrypt` accepts `P256.identity()` and `Ristretto255.identity()` (`ElGamal.decrypt(0, ct)` recovers 100% of plaintexts without a secret key!), and `ElGamal.decrypt` accepts `Ristretto255.is_on_curve == false` order-2 torsion points as a 1-query Lim–Lee `sk mod 2` key-recovery oracle!

---

## 6. Audited Commit & Auditor Metadata

- **Repository Branch:** `spec17-verified-reliability`
- **Audited Gate Commit:** `65f8ea3` (base codebase commit `488acf9`, `oven 0.5.1`)
- **Auditor Model:** Gemini Carbon
