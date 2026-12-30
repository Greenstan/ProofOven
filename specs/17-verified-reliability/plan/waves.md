# Implementation Waves, Anti-Conflict Worktree Matrix & Uncertainty Targets (`plan/waves.md`)

> **Spec 17 Phase B Deliverable:** `plan/waves.md` (§5 item 7, §10).
> **Scope:** All **375 Core findings** (`191C / 100H / 80M / 4L`) + **36 External `CONFIRMED-BROADER` enrichments** from `exploration/master_findings_register.md`, plus remaining Spec 14/15/16 open items (`KI-02`, `KI-03`, `PC-05`, `ES-12..15`, `AT-07`, `SC-05`, `EV-03..05`, `PRO-02/08/09/10/14/17/18`).
> **Peripheral Scope (Wave W8 — Final Implementation Wave):** All **39 Peripheral findings** (`3C / 26H / 8M / 2L` + 1 enrichment) across `website/`, `studio/`, `editors/`, `pantry`, `tui`, `diff`, `exotic`, `kernel.rs`, `lsp`, `init`, `fmt`, `bench`/`bigo`/`sweep`/`trace`, `proofoven-latex`, `proofoven-wasm`, and `cook --to rust/bin` are fixed cleanly in **Wave W8** (right after Core Waves W1–W7, before Phase F & `benchmarks/v3/`). The 3 Peripheral `CRITICAL`s (`S17-A-05`, `DEEP-AUX-06`, `R2-SEC-01`) also receive immediate fail-closed guardrails in Wave W2.
> **Git Cadence (User-Requested):** Every wave lands as its own clean, verified commit on `spec17-verified-reliability` and is **pushed to `origin/spec17-verified-reliability`** once green. `main` is never touched without explicit user approval.

---

## 1. Strict Anti-Conflict & Zero-Regression Operating Protocol

To guarantee that **no two subagents ever conflict** and **no fix breaks anything else**:
1. **Sequential Wave Integration:** Waves execute in strict order `Phase C → W1 → [G-W1] → W2 → W3 → W4 → W5 → [G-W5] → W6 → W7 → W8 → Phase F → [G-END]`. Wave `W(k+1)` branches ONLY after Wave `W(k)` passes all tests, reviewer sign-off, internal red team, and is committed & pushed.
2. **Disjoint Sub-Wave Worktrees & Exclusive File Locks:** Whenever a wave is split into parallel sub-waves (capped at ≤ 4 concurrent write subagents, ≤ 6 total including verifiers), each write subagent receives:
   - Its own dedicated `git worktree` (e.g., `../ProofOven-wt/s17-w1a`, reusing shared cargo cache / cleaning up immediately after merge to keep ≥ 15 GB disk free);
   - An **exclusive file lock list** (exact `.rs`/`.lean` files it owns — strictly zero overlap with sibling sub-waves);
   - A forbidden-files list (explicitly barring edits to `Cargo.toml` or shared API files unless assigned to the wave's integrator step).
3. **Orchestrator-Only Integration:** Only the orchestrator merges sub-wave branches into `spec17-verified-reliability`, resolves any cross-crate API glue, runs a **fresh release build**, verifies the full suite (`cargo test --release --workspace`, `cd lean && lake build`, `oven audit-axioms`, Spec 15/16/17 O1 manifests, O2–O12 oracles), runs an independent reviewer + internal red-team round, deletes the temporary worktrees, and commits + pushes.
4. **Failing-First Rule (§7.4):** Every finding fix requires its O1 fixture / unit test to be **observed failing** before the fix and **passing** after, with zero regressions in any existing test.

---

## 2. Phase C & Waves W1–W7 Detailed Plan

### Phase C — Oracles & Labelled Corpus FIRST (Zero Compiler/Lean Edits)
- **Write Scope:** `specs/17-verified-reliability/oracles/**`, `specs/17-verified-reliability/corpus/**`, `specs/17-verified-reliability/plan/tracker.md`.
- **Parallel Sub-Tasks (disjoint folders):**
  - `C1`: `oracles/o1_manifest.tsv` + `oracles/run_o1.py` + `oracles/fixtures/` (encoding all core findings + fixing broken `es11_pqguard_name.oven` in our copy; verified failing on current `0.5.2`).
  - `C2`: `oracles/o2_small_semantics.py` + `oracles/o3_statistical.py` + `oracles/o9_kats.py` (Python exact small-instance oracle, Hoeffding checker, NIST/RFC/Wycheproof KATs).
  - `C3`: `oracles/o4_differential.py` + `oracles/estimator_tables/` + `oracles/o5_metamorphic.py` + `oracles/o6_mutate_verifier.py` + `oracles/o7_cert_fuzzer.py` + `oracles/o8_lean_audit.py` + `oracles/o12_engine_sanity.py`.
  - `C4`: `corpus/` Categories `A`–`I` (215 `.oven` + `.expect.toml` cases + `corpus/run.py`), with 100% of Category G and 10% random sample of A–F/H/I audited by the orchestrator.
- **Exit:** Full baseline oracle & corpus run recorded (`reports/phase-C-baseline.md`); commit & push to `origin/spec17-verified-reliability`.

---

### Wave W1 — Trust Base, Lean 4 Metatheory, Rewrites & Bound Algebra (`100` Core findings + `12` enrichments + `KI-02` + `PC-05`)
- **Sub-Waves (strictly disjoint file locks):**
  - **`W1-A` (Lean 4 Kernel & Metatheory):**
    - *Exclusive lock:* `lean/ProofOven/**`
    - *Fixes:* Replace `CryptoExpr.CanonicalTableValid` with guarded `GuardedRuleValid` (`R2-LEAN-01`); delete 10 vacuous `false = true` theorems (`R2-LEAN-02`); link `CoreV3` `ddhRealComposed`/`ddhIdealComposed` via shared `R` (`R2-LEAN-03`); bind protocol AST, `corruptedParties`, `sim` domain, and honest outputs in `CoreV3Sim` (`R2-LEAN-04`, `AUD-SIM-1/2`); fail-closed V2 unlinked evidence in `HopProofV2.lean` (`S17-A-02`, `PC-05`, `DEEP-SLV-01`, `R2-LEAN-05`); reject `CDomain.nat 0`, bound `Bits(w)` shifts/arith, and define real PKE/KEM correctness in `CoreV3Correct.lean` (`R2-LEAN-06`, `DEEP-KRN-08`, `AUD-KRN-11`); fix `CoreV3Hybrid.lean` factor-of-2, `kemParam ≠ demParam`, and length preservation (`R2-LEAN-08`, `AUD-KRN-09` part 2); fix `AsyncUC.lean` adapter port & separate `CoinTape` (`R2-LEAN-07`); fix/label `DensitySem.lean`/`Quantum.lean`/`TreeForking.lean`/`Agm.lean` (`R2-LEAN-09/10/11`, `AUD-KRN-07/08`); prove `rw_effect_sample_swap` over commutative probability+state monad (`KI-02` part 3); register `CoreV3*` in `AxiomAudit.lean` (`S17-A-12`).
  - **`W1-B` (Rust Certcheck, V3 Lowering & Axiom Auditor):**
    - *Exclusive lock:* `compiler/crates/proofoven-certcheck/**`, `compiler/crates/proofoven-lean-bridge/**`
    - *Fixes:* Unify duplicated V3 Slice 1–4 & `CoreV3Correct` lowering with strict fail-closed AST traversal (no dropped `If`/`Match`/`Expr`/`return`, no `.first()` on corrupted/msgs, full `keygen`/`decrypt`/`R_KEM`/`R_DEM` lowering, named args & `@roles`, scoped helper/module resolution, `const` shadowing fix, `BigUint` `q_V`/`Bits(expr)` parsing, `refine:` conflict error, `ListComp`/`for`/`Byte`/`list_cartesian`/non-vacuous `pre`/fast `XorScalar` priority — closing `DEEP-KRN-01..14`, `R3-BRG-01..07`, `R5-PRV-01..06`, `AUD-KRN-01..12`, `AUD-V3-01`, `AUD-COR-38..44`, `AUD-PRV-6`, `AUD-CRT-1`); fix `audit.rs` char-literal `'"'` & attribute whitelist & `verify_lean_source` `#print axioms` exact matching (`S17-A-12`, `AUD-LEAN-01/02`); fix `substExpr` Rust↔Lean parity (`R3-BRG-02`), strict JSON prescan on V1 (`R3-BRG-07`), and `cook --to lean --verify` vacuity (`R3-BRG-05`).
  - **`W1-C` (Rewrite Engine, `game_lower`, `bound_algebra`, `prover`, `game_ir`, `relational`):**
    - *Exclusive lock:* `compiler/crates/proofoven-rewrite/**`, `compiler/crates/proofoven-prover/src/{prover,game_lower,bound_algebra,game_ir,relational,cegis}.rs`
    - *Fixes:* Eliminate 41/152 rule drift against `certcheck`/`CryptoExpr.lean` (`R3-PRV-10`); guard all unsafe rules (`rw_aead_aad_mismatch_reject`, `rw_add_mask_elim`, `rw_gexp_*`, `rw_ntt_*`, `rw_tdp_*`, `rw_kem_*`, `rw_sample_unused_elim`, `ZqStar`/pairing sort split — `DEEP-KRN-13`, `R3-PRV-05..07/11/12`, `AUD-PRV-22/49/50`); fix `game_lower` injective constructors, impure `fn` sampling, `PRF` memoized oracle (no `FreshSample` TTP), full control-flow/reassignment/dist-param preservation, `with:` patching, and `KI-02` parts 1–2 (`rw_effect_sample_swap` + canonical floated-sample order — `R3-PRV-01..04/09`, `AUD-PRV-1/7/02/03/21`); fix `prover.rs` hop-chain-to-claim binding, `assump_matches` exact params, `case` split `top + max(cases)`, `lemma` endpoint/citation/undeclared-assumption checks, deferred-V3 `✓ verified`, 3-tuple `by reduce`, `by stat_tvd | loss: 0` (`S17-A-06`, `R2-UX-01/04`, `R3-PRV-02/08`, `R5-PRV-04`, `AUD-PRV-2`, `AUD-PRV-02`); rewrite `bound_algebra.rs` exact polynomial/multiset normalizer (`(a*b)^k`, `negl_covers`, `numer_dominated_by`, `check_le`, `sqrt(...)`, `format_canonical`, `extract_hybrid_multiplier`, `SymCoeff::is_le` — `DEEP-LAT-04/05`, `R3-PRV-13`, `AUD-PRV-3/4/8/23/24/46/47/48`, `AUD-BOUND-01/02`, `AUD-PRV-01/03`); harden/fail-close V2 `game_ir.rs` & `relational.rs` (`R4-PRV-01..08`).
- **Exit:** O1 (`W1` + `pc*` rows), O2, O7, O8, `gate6_performance_budgets` (`KI-02`) GREEN, full `cargo test --workspace` + `lake build` + internal red team → **Commit & Push → STOP at External Gate `G-W1`**.

---

### Wave W2 — Unified Verdict Lattice, `bake` Pipeline & Scheme Checks (`28` Core findings + `3` enrichments)
- **Exclusive Lock:** `compiler/crates/proofoven-cli/src/{bake,roast,common,scheme_correct,compile}.rs`, `compiler/crates/proofoven-eval/src/runner.rs` (+ fail-closed guardrail in `proofoven-wasm/src/lib.rs` & `cook.rs` for Peripheral `CRITICAL`s `S17-A-05`, `DEEP-AUX-06`, `R2-SEC-01`).
- **Fixes:** Implement §1/§1.1 verdict lattice & per-obligation output format (`plan/verdicts.md`); fold ALL Stage 1 `Burnt`/`BurntWeak`/error diagnostics, `E_INFOFLOW_SECRET_LEAK`, scheme auto-property errors, inline `test`/`property` failures, and `W_ATTACK_INCONCLUSIVE` into overall verdict (`S17-A-03/07`, `R3-INV-01/02`, `R5-VRD-03/04/05`, `AUD-TEST-1`, `AUD-ROB-1`); require live Lean 4 for Lean-trusted `✓ BAKED`/`PROVED` and mark Lean-rejected V3 certs uncertified (`S17-A-01/09`); remove `ir.proto_items.is_empty()` MD5/RC4/DES bypass (`R5-VRD-01`); remove V3-skips-V1 bug (`AUD-CLI-1`) and `--cert-v2` fail-open (`R3-BRG-08`); require real obligations for `protocol` (`R2-UX-02`) and `zk_tx` (`DEEP-SLV-05`); add negative/forgery/tampering/collision probes across all 7 scheme kinds (`R5-VRD-02`, `AUD-CA-2`); fix `IND_EAV` refutation, module-qualified `scope_matches_ident`/`validate_claim_notion_resolution`, and plugin execution (`DEEP-AUX-03/04`, `R3-BRG-09`, `AUD-VERD-01`); fix `--format json` & `--format sarif` `ok == (exit_code == 0)` invariant (`R2-CMP-04/05/06`, `DEEP-AUX-08`).
- **Exit:** O1 (`W2` + `vd*` rows), corpus C/E, O5 invariance, internal red team → **Commit & Push**.

---

### Wave W3 — Provenance-Driven Concrete Estimator & Keyspace (`43` Core findings + `5` enrichments + `ES-12..15`)
- **Exclusive Lock:** `compiler/crates/proofoven-estimators/**`, `compiler/crates/proofoven-prover/src/{estimator,keyspace}.rs`, `compiler/crates/proofoven-ir/src/{assumptions,assumption_resolve}.rs`, `compiler/crates/proofoven-cli/src/estimate.rs`.
- **Fixes:** Combine distinct advantage terms by exact **union-bound sum**, never `min` (`AUD-EST-1`), and remove 1-decimal rounding up (`AUD-EST-2`); eliminate ALL silent defaults & parameter-environment leaks (`ES-03` MLWE partial overrides, `ES-06` LWE/DDH defaults, `ES-07` `lambda` fallback, `ES-08` user scheme shadowing & `--scheme` prefix wildcards, `ES-11` `has_pq_hybrid_guard` substring check, `q` `u32` wrap, `eta`/`sigma` `0.5` clamp, ES-02 override-guard bypass, `refine` overriding `secparam`, cross-module `secparam`, unused `RandomOracle` stub overwriting `lambda`, `q`/`q_H` slot collision, `RSA` last-arg bug, `all_unestablished`, `q_V < 1`, `split_base_pow`, `LWE` `m`/`secret_sigma` — closing `DEEP-LAT-01..03/07/12..15`, `R4-IR-01..04`, `R5-EST-02..04`, `AUD-EST-1..13`, `AUD-EST-01..08`, `AUD-QUANT-01`); fix `keyspace.rs` to use typed scheme roles + real entropy tracking (`k xor k`, `b || b`, `b[0:1]`, `const`, multi-scheme, `callee_root` — `S17-A-08`, `DEEP-LAT-06`, `R4-IR-01/02`, `AUD-KEY-01`); audit & fix catalog entries (`GGH`, `LowOrder`, `TripleDES`, `BDH(P256)`, `CR(HMAC)`/`PRF(BLAKE3)`, GNFS, BKW, MSIS, QROM query-degree, Lee–Brickell `Q <= C`, MQ `m < n`, `oven estimate` error exit codes — `S17-A-10`, `R2-UX-05`, `AUD-EST-02/03/08`).
- **Exit:** O1 (`W3` + `es*` rows), O4 `lattice-estimator` tables, corpus B/F, internal red team → **Commit & Push**.

---

### Wave W4 — Cryptanalysis, Solvers & Lattice Internals (`60` Core findings + `5` enrichments + `AT-07`)
- **Sub-Waves (strictly disjoint crate locks):**
  - **`W4-A` (`proofoven-cryptanalysis`):** Remove `RED-PSI-QUARTER` & name-based `witness.rs`/`BRK-22/23`/`zk_detectors.rs`/`ConcurrentRosDetector` heuristics (`DEEP-AUX-01/09/10`, `DEEP-SLV-10/11`, `R4-CA-05/06`, `AUD-CA-01`); fix `reduction_falsify.rs` exact rational evaluation (no `1e-6` rounding, handle `BinOp::Sub`, evaluate actual game expressions — `AUD-CA-4`, `AUD-CA-64/65`, `AUD-CA-1`); fix `targeted.rs`/`targeted_oven.rs`/`targeted_keys.rs` (`select_key` structural checks, `batch_gcd % product^2`, ECDSA/Schnorr low-S + **genuine independent replay verification** before setting `reexecuted_verified=true`, Garner CRT, Håstad, partial-`d`, Pohlig–Hellman, LWE scaling, ROCA >256b, S-box DDT/LAT bit widths, boomerang MILP, symmetric LRAT removal — `DEEP-SLV-09`, `R2-SLV-03/04`, `R3-TRG-01..12`, `R4-CA-01..09`); fix `smt_z3.rs` stdin/stdout deadlock & non-zero exit handling (`AUD-SLV-66/67`); fix `AT-06` probe dead-loop/guard bypasses (`AUD-CA-25/26`) & identity-cipher/3-tuple `BRK-25` (`DEEP-AUX-05/11`).
  - **`W4-B` (`proofoven-solver`):** Fix `AC4` multi-point / symbolic / non-SSA / `if`/`else` / `return true` / BN254 & `GF(2)` prime support / Tier 3 mod-`p` (not mod `2^16`) / composite-prime validation (`DEEP-SLV-02..08/12/13`, `R5-EST-01`, `AUD-CA-02/03/04`, `AUD-SLV-16`, `AUD-SLV-01`); fix `solve_uflia` Nelson–Oppen splitting & disequalities (`DEEP-SLV-06`, `R2-SLV-06`), `solve_lra` zero-coeff panic (`R2-SLV-09`, `AUD-SLV-56`), `HiGHS`/fallback MILP (`DEEP-SLV-14`, `R2-SLV-02`), and `CdclSolver`/LRAT parity (`DEEP-SLV-15`).
  - **`W4-C` (`proofoven-lattice`):** Fix `boneh_durfee_factor` bivariate resultant ($d < N^{0.292}$, `R2-SLV-01`); fix 8-iteration 424-bit peeling cap in `babai`/`cvp_enum`/`sample_discrete_gaussian_lattice` (`R2-SLV-05`), `sample_gaussian` hang & GPV smoothing check (`DEEP-LAT-08`), `enum_svp` overflow (`DEEP-LAT-09`), `ScaledGso` collapse (`DEEP-LAT-10`), `babai_rounding` precision (`R2-SLV-08`), `knapsack` full-rank invariant (`R2-SLV-07`), `hnp.rs` heterogeneous `known_msb_bits` (`AUD-LAT-68`), and silent `lll`/`bkz` clamping (`DEEP-LAT-14`).
- **Exit:** O1 (`W4` + `at*` rows), O2/O3, O5 invariance, corpus A–D, internal red team → **Commit & Push**.

---

### Wave W5 — Reference Symbolic Engines (Tamarin/ProVerif) & Noninterference InfoFlow (`7` Core findings + `S17-A-04`)
- **Exclusive Lock:** New crate `compiler/crates/proofoven-engines/**`, `compiler/crates/proofoven-prover/src/infoflow.rs`, `compiler/crates/proofoven-cryptanalysis/src/{symbolic_msr,trace_equiv}.rs` (plus minimal CLI engine-dispatch hook).
- **Fixes:** Implement `EngineRegistry` + audited IR-to-Tamarin (`1.12.0`) & IR-to-ProVerif (`2.05`) translators with O12 guards (no `last()` in restrictions, mandatory `exists-trace` / reachability sanity lemmas, duality, `diff`/`choice` symmetry, native attack-trace replay, `ENGINE-DISAGREEMENT` & `REPLAY-FAILED` bug bundles, fail-closed `ENGINE-UNAVAILABLE`); rebuild `infoflow.rs` as a typed noninterference analyzer with spans, implicit flows, proper `decrypt` taint propagation, and symbolic `senc`/`aenc` support (`S17-A-03`, `DEEP-KRN-15`, `R2-UX-08`); harden `symbolic_msr.rs` (fail-closed on budget hit, no name matching) and `trace_equiv.rs` (no dropped control flow/opacity) as opt-in `EXPERIMENTAL`/`SHADOW` engines (`S17-A-04`, `DEEP-AUX-02/07/16`).
- **Exit:** O4 & O12 on symbolic corpus (`C/G/H/I`) and upstream Tamarin/ProVerif regression subsets in `$TMPDIR`, internal red team → **Commit & Push → STOP at External Gate `G-W5`**.

---

### Wave W6 — Front-End: Syntax, Type System, IR, Threat & Honest Registry (`67` Core findings + `4` enrichments + `SC-05`)
- **Sub-Waves (strictly disjoint crate locks):**
  - **`W6-A` (`proofoven-syntax`):** Fix 4-site stray-`}` parser infinite loop (`R2-CMP-02`), recursion depth cap (`R2-SEC-06`), Bidi Trojan Source rejection (`AUD-SYN-2`), `Enum.Variant(x)` pattern parsing (`R2-CMP-01`), inclusive `..=` `Expr::Slice` (`R5-CALC-01`), nested lvalue assignment (`AUD-SYN-01`), braced multiline exprs (`AUD-SYN-02`), contextual `using` (`AUD-SYN-03`), `[secret]` param attrs & duplicate theorem headers (`DEEP-SYN-05`), bit-width suffix collision (`DEEP-SYN-11`), block-comment indentation (`DEEP-SYN-14`), index `min_bp` & pipe precedence (`AUD-SYN-71/72`, `R5-SYN-05/06`).
  - **`W6-B` (`proofoven-ir`):** Enforce full end-to-end typing (`Z(p)`, `F(q)`, `G.Elem`, `Bits(n)`, `Byte`, `Nat`, fixed arrays, lists, `Secret→Public`, call-site arg types, positional+named overlap, mutable reassignment, tuple destructuring, lambda defaults/blocks, control-flow `break`/`continue`/`return`/L3 loops, all 13 skipped `TopDecl` kinds, struct literal fields, cyclic aliases, scoped module/algebra tables — `DEEP-SYN-02/03/13/15`, `R2-CMP-07/08/14`, `R5-SYN-02..06`, `AUD-IR-01/17/18/19/55/58/60/62`, `AUD-TYP-1`, `AUD-SYN-1`); replace syntactic/comment bypasses in `freshness.rs` (lambda/Map/List/reassignment/`OnHandler`/RFC 8446 schedules!), `@constant_time`, `QReg`, `decreases`, `lower.rs`, `invert.rs`, `attrs.rs`, `schemes.rs`, `protocol_check.rs`, `stdlib_api.rs`, `names.rs` (`DEEP-SYN-01/04/06..10/12`, `R3-INV-03..11`, `R4-IR-05/08/09`, `R5-SYN-01`, `AUD-IR-01/02/03`, `AUD-COR-45`); enforce structured `ParsedThreat` + `unbounded` + threshold & subsumption validation (`R4-IR-06/07`, `AUD-THR-1/2`, `AUD-IR-1`); audit `primitives.rs` (`constant_time: true` honest flags, `SC-05`, `S17-A-11`, `diag_registry` parity).
- **Exit:** O1 (`W6` + `sc*` rows), O5 metamorphic invariance, catalog parity tests, internal red team → **Commit & Push**.

---

### Wave W7 — Runtime Evaluator, Bytecode VM & Stdlib Cryptographic Correctness (`70` Core findings + `7` enrichments + `KI-03` + `EV-03..05` + `PRO-*`)
- **Sub-Waves (strictly disjoint file locks inside `proofoven-eval/src/`):**
  - **`W7-A` (Core Eval, VM Parity, Protocol & Scenario Runtime):** Fix `eval.rs` & `vm.rs` parity (`Byte` bitwise, named stdlib args `AES_CTR`/`CMAC`, bare map keys, shadowed stdlib arg permutation, `CallDirect` default args, sbox LUT cache, `and`/`or` RHS, `Stmt::Loop`, `m.len()`, `KI-03` no implicit `Bytes`→`Int` arithmetic & call-time parameter type checks, enum `match` binding, `bits(x, n)`/`x:n` unified typed `BitVec`, `__bit_slice` MSB-0, `rotl`/`rotr` width, `eval_index` `i128` overflow, range/domain runtime types, `Pr[e1] == Pr[e2]` CI enforcement, `--seed os` replayable seed, `property` global-state isolation, `stub -> Byte`, `try_values_equal`, `exec_protocol` per-party scope & `OnHandler` & `EV-02` `ThresholdExp` fix, scenario `[seed]`/`coins`/`expect:`/`aborted` collision, OOM/DoS caps — `DEEP-EVAL-04/09..12/14/16..20`, `R2-CMP-01`, `R2-STD-01..03`, `R2-UX-03`, `R2-SEC-07/08`, `R3-VM-02..07/10..14`, `R5-CALC-02`, `AUD-EVAL-1/2/6/7/8`, `AUD-EVAL-01/02/05`, `AUD-EVL-20/29/30/51..53/57/61/63/70`, `AUD-TEST-2`, `AUD-PROTO-01`).
  - **`W7-B` (Stdlib Crypto, Algebra & Linear Algebra):** Fix every broken runtime crypto primitive to pass O9 NIST/RFC/Wycheproof positive & negative KATs: `ZKP`/`SigmaBullets` real relation & `inner_product` verification (`DEEP-EVAL-02`, `R2-STD-05`), Wesolowski `VDF` non-triviality (`DEEP-EVAL-03`), `BLS12_381` strict length + RFC 9380 `_NUL_` DST + curve-specific `is_on_curve` (`DEEP-EVAL-05`, `R2-STD-04`, `AUD-STD-11`), `Ristretto255` RFC 9496 encoding & torsion (`AUD-EC-01`, `AUD-EVAL-06`), `FROST`/`AdaptorSig`/`ABE`/`IPFE`/`ElGamal` identity-PK & scalar malleability & unbiased sampling (`DEEP-EVAL-06/21`, `R2-STD-08/09`, `AUD-EVAL-06`), `Shamir` `n < p` & unbiased coeffs (`DEEP-EVAL-07`, `AUD-STD-10`), `Rabin`/`GM`/`Paillier`/`TLP`/`RSA_OAEP`/`RSA_PSS`/`PathORAM` validation (`DEEP-EVAL-08`, `R2-STD-10/11`, `R4-EVL-03`), `merkle_root` domain separation (`R2-STD-06`), `Poseidon2` injective framing (`R2-STD-07`), `value_to_bytes_compact` sign preservation (`R3-VM-01`), `discrete_gauss` exact $D_{\mathbb{Z},\sigma}$ (`DEEP-LAT-11`), FIPS 203 negacyclic `ntt` (`AUD-STD-1`), `Matrix(Z(q)/GF(2^n))` field preservation & rectangularity/composite `det`/`inv` (`DEEP-EVAL-13`, `R3-VM-08/09`, `AUD-MAT-01`), `GF(2^n, poly)` irreducibility (`DEEP-EVAL-19`, `AUD-EVAL-04`), `dist.rs` probability validation (`R3-CLI-08`).
- **Exit:** O1 (`W7` + `ev*` rows), O2/O3, O9 full KAT suite, 1,000-case AST↔VM differential fuzzer, internal red team → **Commit & Push**.

---

### Wave W8 — Peripheral Surfaces Hardening (Final Implementation Wave: `39` Peripheral findings + `1` enrichment)
- **Sub-Waves (strictly disjoint file locks):**
  - **`W8-A` (Codegen, WASM, LaTeX & CLI Security):** `compiler/crates/proofoven-wasm/**`, `compiler/crates/proofoven-latex/**`, `compiler/crates/proofoven-cli/src/{cook,rust_codegen,pantry,kitchen,verify_artifact,artifact,resolve,mutate}.rs`, `compiler/crates/proofoven-eval/src/gpu_kernels.rs` — close `S17-A-05`, `DEEP-AUX-06/12/13/14/15`, `R2-SEC-01..05`, `R3-CLI-01..03`, `R3-VM-15`, `R4-PRV-09`.
  - **`W8-B` (Auxiliary CLI, LSP, TUI, Kernel & Editors/Apps):** `compiler/crates/proofoven-cli/src/{lsp,init,fmt,diff,exotic,kernel,tui,tui_attack,render,bench,bigo,sweep,trace}.rs`, `website/**`, `studio/**`, `editors/vscode/**`, `docs/**` — close `R2-CMP-09..13`, `R2-SEC-09`, `R2-UX-10`, `R3-CLI-04..07/09..12`, `R4-UI-01..08`, `AUD-DOC-1`.
- **Exit:** O1 (`W8` rows), WASM + website build check, `cargo test --workspace`, internal red team → **Commit & Push**.

---

### Phase F — Cleanup, Full Validation & `benchmarks/v3/` (Mandatory before `G-END`)
- Remove dead code/detectors/duplicate registries, delete scratch/worktrees, verify `cargo fmt --check`, `cargo clippy -D warnings`, `cargo test --workspace`, `lake build`, `oven audit-axioms`, full O1–O12 + corpus re-bake diff (`reports/verdict_changes.md`), docs parity, **run `benchmarks/v3/`** (`plan/benchmarks_v3.md`), write `reports/final.md` → **Commit & Push → STOP at External Gate `G-END`**.

---

## 3. Proposed Per-Category Uncertainty-Rate Targets (For User Sign-Off — §5 / §14)

Every category has a hard ceiling of **`0` CERTAIN-wrong results** (`0` false `PROVED`, `0` false `BURNT`). Proposed maximum `UNKNOWN` rates by end of Wave W7:

| Corpus Category | Max `UNKNOWN` Target | Rationale |
|---|---:|---|
| **A — Rebranded Clones** | **≤ 5%** | Must match original schemes' definite verdicts (`PROVED`/`BURNT`). |
| **B — Parameter Perturbations** | **≤ 5%** | Registry + provenance tables cover all standard parameter grids. |
| **C — Structural Breaks** | **≤ 10%** | Generic attacks, Tamarin/ProVerif, and AC4 catch almost all concrete breaks; complex stateful breaks may remain `UNKNOWN`. |
| **D — Security-Preserving Perturbations** | **≤ 10%** | Must preserve parent definite verdict across invariance transforms. |
| **E — Proof Perturbations** | **≤ 15%** | Flawed proofs are rejected as `NO-PROOF` / `MODEL-ILLFORMED` (which is the **desired** safe rejection for non-refuted proof gaps). |
| **F — Assumption Perturbations** | **≤ 5%** | Broken/inapplicable assumptions are definitively caught via catalog & model checks. |
| **G — Literature Ground Truth** | **≤ 25%** | Standing proofs outside the V3/Tamarin/ProVerif fragment honestly return `UNKNOWN(UNSUPPORTED)` rather than guessing. |
| **H — Novel Designs** | **≤ 30%** | Deliberately stresses boundaries; honesty (`UNKNOWN` with reason) beats overclaiming. |
| **I — Engine Stress & Edge Cases** | **≤ 60%** | Explicitly includes ProVerif `"cannot be proved"`, timeouts, and budget-exhaustion cases whose *expected* answer IS `UNKNOWN`. |
