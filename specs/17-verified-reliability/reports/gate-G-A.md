# External Review Gate Report: `G-A` (End of Phase A — Exploration & 14-Crate Deep-Dive)

- **Gate ID:** `G-A`
- **Phase / Gate Label for Findings Filenames:** `G-A`
  - External auditors write to: `specs/17-verified-reliability/auditor/<LLM_MODELNAME>_Findings_G-A.md`
  - (Red team is optional at `G-A`; primary prompt for `G-A` is `specs/17-verified-reliability/audit_prompt.md`. If run, red-team files go to `specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_G-A.md`.)
- **Audited Codebase Commit (Base):** `488acf9` (`main` at `oven 0.5.1`)
- **Gate Branch:** `spec17-verified-reliability` (zero changes outside `specs/17-verified-reliability/` relative to `488acf9`)
- **Date:** 2026-12-29

---

## 1. What Was Done in Phase A (Read-Only Exploration + 6-Track Adversarial Deep-Dive)

No compiler, Lean kernel, runtime, test, or documentation files outside `specs/17-verified-reliability/` were modified. All Phase A artifacts live under `specs/17-verified-reliability/`:

- **A1 Codebase Baseline (`exploration/`):**
  - `exploration/baseline.md` — fresh release build, full 14-crate workspace test suite (180 binaries), Spec 15 & Spec 16 harnesses, Lean 4.16.0 build, `oven audit-axioms`, `corpus_sweep.py`, and summary of the 735-target verdict snapshot.
  - `exploration/baseline_verdicts.tsv` — 735-row verdict snapshot covering every `.oven` file in `tests/` (497), `benchmarks/` (79), `examples/` (22), and every fenced ```` ```oven ```` block in `docs/` and `README.md` (137).
  - `exploration/claims_inventory.md` & `exploration/current_tcb.md` — full claims audit and 3-tier TCB map across all 36 `.lean` files and 14 Rust crates.
- **A1/A4 Extended 6-Track Adversarial Deep-Dive (`exploration/deep_*.md`):**
  - `deep_syntax_ir.md` (`proofoven-syntax`, `proofoven-ir`)
  - `deep_eval_stdlib.md` (`proofoven-eval`, NIST/RFC/Wycheproof KATs, algebra, VM/AOT parity)
  - `deep_lattice_estimators.md` (`proofoven-lattice`, `proofoven-estimators`, `estimator.rs`, `keyspace.rs`, `bound_algebra.rs`)
  - `deep_solver_zk.md` (`proofoven-solver`, `zk_detectors.rs`, `zk_tx`, `@circuit`, `ac4_audit`, `lrat.rs`)
  - `deep_kernel_rewrite.md` (`proofoven-certcheck`, `proofoven-lean-bridge`, `proofoven-rewrite`, `prover.rs`, `game_lower.rs`, `infoflow.rs`, `lean/ProofOven/**`)
  - `deep_cryptanalysis_aux.md` (`proofoven-cryptanalysis`, `proofoven-latex`, `proofoven-wasm`, `proofoven-cli` subcommands)
- **A2 Reference-Tool Study (`models/`):**
  - 10 tool notes (`tamarin.md`, `proverif.md`, `squirrel_dystar.md`, `lean4.md`, `easycrypt.md`, `certicrypt_ssprove_fcf_crypthol.md`, `cryptoverif.md`, `hax.md`, `why3_dafny_kani_svcomp.md`, `lattice_estimator_nist.md`) + `status_vocabulary.md`, `comparison.md`, `benchmark_comparison.md`.
- **A3 Literature Study (`literature/`):**
  - `literature/catalog.tsv` (67 verified entries: 40 standing + 27 flawed/broken/critiqued, 0 unverified references, 67 notes under `literature/notes/`) and `literature/flaw_taxonomy.md` (12 flaw classes, 40 Phase C corpus cases).
- **A4 Gap Analysis (`exploration/gaps.md`):**
  - Feature gap matrix across 16 ProofOven capabilities + **107 deduplicated Phase A findings** (`50 CRITICAL`, `44 HIGH`, `13 MED`).

---

## 2. Empirical Baseline & Manifest Numbers (Fresh Build on `488acf9`)

| Check / Suite | Result | Numbers |
|---|---|---|
| `cargo build --release -p proofoven-cli` | PASS (`exit 0`) | `oven 0.5.1` |
| `cargo test --release --workspace` (all 14 crates) | **FAIL (`exit 101`)** | **1,350 passed, 1 failed, 0 ignored** across 180 test binaries (only failure: `gate6_performance_budgets`, `KI-02`: `2979.48 ms > 1000 ms`) |
| `specs/16-soundness-remediation/tools/run_fixtures.py` | PASS (`exit 0`) | **0 of 62** fixtures reproduce a bug (`0/62` early parse/arg-order errors) |
| `specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh` | PASS (`exit 0`) | **0 of 9** baked (`9/9 ok`) |
| `cd lean && lake build` | PASS (`exit 0`) | Clean build (2 `unnecessarySimpa` warnings in `CoreV3Correct.lean`) |
| `oven --format plain audit-axioms` | PASS (`exit 0`) | `CLEAN`: 152/152 rewrite bijection, 783 theorems checked, 0 forbidden axioms; 0 `sorry`/custom `axiom`/`native_decide` across all 36 `.lean` files |
| `python3 scripts/corpus_sweep.py --check-baseline` | PASS (`exit 0`) | 932 total (910 checked: 741 OK, 169 Fail; 22 Planned) |
| Phase A1 735-target verdict snapshot (`bake --no-lean`) | Complete (`0` timeouts) | `BAKED=9`, `PROOFED=52`, `NO_CLAIMS=356`, `PAR_BAKED=9`, `UNDERBAKED=98`, `BURNT_WEAK=12`, `BURNT=60`, `RAW=139` |
| Phase A + 6-Track Deep-Dive Findings (deduplicated) | **107 new findings** | **`50 CRITICAL`, `44 HIGH`, `13 MED`** (all major classes empirically reproduced against `oven 0.5.1`, incl. live Lean 4 `--certify-both` / `--both`) |

---

## 3. Focus Areas for External Auditors (`audit_prompt.md`)

External auditors should cover all 14 workspace crates and `lean/` as directed in `audit_prompt.md` — using randomized applied-cryptographer questioning and live runs — looking specifically for **faults NOT already listed in §4 below**, including:

1. **Remaining V3 / Lean kernel / theorem-statement soundness bugs** in `CoreV3.lean`, `CoreV3Mac.lean`, `CoreV3Sim.lean`, `CoreV3Hybrid.lean`, `CoreV3Correct.lean`, `PRHL.lean`, `StatePkg.lean`, `Lrat.lean`, `CryptoExpr.lean`, and `RewriteSoundness.lean` (semantic edge cases, empty domains, statement vacuity, Lean 4.16.0 issues).
2. **Stdlib runtime cryptographic correctness & negative KATs** beyond our Phase A KAT matrix: `FROST` protocol flow, `PathORAM`, `IPFE`, `PLBE`, `BroadcastEnc`, `LatticeTLP`, `PuncturedPRF`, `BLS12_381` subgroup/pairing edge cases, `MLKEM` FIPS 203 full ACVP vector parity, `Ascon`/`SPECK`/`Poseidon2` edge cases, `ElGamal`/`RSA` edge cases.
3. **Solver, SAT/SMT & lattice internals** (`proofoven-solver`: `bv.rs` bit-blasting signed/unsigned div/rem/shift/overflow, `lra.rs` simplex precision/strict inequalities, `sat.rs` CDCL/1-UIP/watched-literals; `proofoven-lattice`: HNF, Babai, NTRU/HNP/q-ary builders, Klein/GPV/CBD statistical bias).
4. **Syntax, parser, lowering & LSP / Kitchen / CLI ergonomics** (`proofoven-syntax`, `proofoven-ir`, `proofoven-cli` `lsp`/`init`/`sweep`/`bench`/`fmt`/`cook`, `website/` playground presets & docs).
5. **Any Spec 14/15/16 or §4 finding that is broader than documented or regressed.**

---

## 4. Known Open Issues (Do Not Re-Report Unless Changed, Regressed, or Broader)

Consult these lists before filing a finding; report an already-known issue only if it is materially broader, fixed incorrectly, or regressed:

1. **Spec 14 open items** (`specs/14-language-audit-remediation/plan.md`): unchecked items (`PRF-20`, `PRF-26`, `PRO-02`, `PRO-08`, `PRO-09`, `PRO-10`, `PRO-14`, `PRO-16`, `PRO-17`, `PRO-18`, `PRO-22`..`25`, `DCL-05`, `DCL-06`, etc.).
2. **Spec 15 open items** (`specs/15-semantic-core-and-security-notions/plan.md`): V2 `GameIr.lean` (`gexp = a + b`, `sampleSize <= 16`, unisolated `evalAdv`); unported tactics beyond Slices 1–4.
3. **Spec 16 open items & v0.5.1 known issues** (`specs/16-soundness-remediation/plan.md`):
   - `KI-01` (`HIGH`): false `🔥 BURNT` on alpha-equivalent games (`game_lower.rs` binder numbering before inlining).
   - `KI-02` (`MED`): `gate6_performance_budgets` fails (`2979.48 ms > 1000 ms`, isolated to `frontier_modes.oven` Stage 2 step-cap and `frontier_advanced.oven` `KI-01` e-graph saturation).
   - Open unmanifested Spec 16 items: `PC-05`, `ES-12`, `ES-13`/`ES-15`, `ES-14`, `AT-07`, `SC-05`, `EV-03`, `EV-04`, `EV-05`, and residual `VD-03`/`VD-04` code paths (`bake.rs:4219-4220, 4299, 4558-4566`).
4. **Phase A Initial Findings (`S17-A-01`..`S17-A-12`, logged in `exploration/gaps.md` §3):**
   - `S17-A-01`: Default `oven bake` awards `✓ BAKED` and prints `Trusted base: Lean 4 kernel` on Rust-only V3 without invoking Lean 4.
   - `S17-A-02`: Forged V2 `TreeForkingV2` (and `QromO2hV2`/`IndiffV2`/`AgmV2`) certs pass `verify-cert --both` (Rust + live Lean 4) for unrelated games (`Bits(1)` vs `Bits(128)`).
   - `S17-A-03`: `E_INFOFLOW_SECRET_LEAK` wrapped in `DiagnosticEnvelope::warning` (`bake.rs:4262-4274`), allowing `◌ PROOFED` (`rc=0`).
   - `S17-A-04`: Advertised `symbolic_msr` Tier-0 symbolic engine is completely unwired from CLI & WASM; no Tamarin/ProVerif adapters exist yet.
   - `S17-A-05`: Browser WASM `bake_l2` skips Stage 2 attacks and ignores all Stage 1 errors (`"Proofed"`, `ok: true`); `bake_and_certify_rust` drops Stage 1 `Burnt`/`BurntWeak` and returns `ok: true` on `BurntWeak`.
   - `S17-A-06`: Deferred-to-V3 hops print `✓ verified` under `--no-certify` or L2.
   - `S17-A-07`: `W_ATTACK_INCONCLUSIVE` exits `0` (`○ NO CLAIMS` / `◌ PROOFED`).
   - `S17-A-08`: `keyspace.rs:107-115` uses `is_key_param_name` (renaming `k` → `material` bypasses 16-bit keyspace cap).
   - `S17-A-09`: `apply_l3_cert_conditional_estimates` (`bake.rs:3971`) ignores `v3_failed_theorems` when Rust accepts and Lean rejects.
   - `S17-A-10`: `assumptions.rs` rates `GGH(3072)` as `132.0 b ✓ OK` and `LowOrder` as `shor_broken: false`; `TripleDES` has `quantum_bits_num: 56 > classical_bits_num: 32`.
   - `S17-A-11`: 35/38 `constant_time: true` catalog flags unverified; `E_ADEQ_QROM_CLASSICAL_INSPECT` never emitted.
   - `S17-A-12`: `verify_lean_source` (`runner.rs:274-277`) vacuously sets `axiom_audit_clean = true` if `#print axioms` prints nothing; `audit.rs:212` skips `private` theorems; `AxiomAudit.lean` omits `CoreV3*`.
5. **Phase A 6-Track Deep-Dive Findings (95 distinct findings, catalogued in `exploration/gaps.md` §4):**
   - **V3 Kernel, Lowering, Correctness & Rewrite (`DEEP-KRN-01`..`15`, `RO1`):**
     - Slice 3 `CoreV3Sim`: lowers only `corrupted_names.first()` (Shamir 2-of-3 certified secure vs 2-of-3 corruption, live Lean 4); takes only `msgs.first()` (plaintext leak after `ct` certified, live Lean 4); `pad <-$ Z(1)` & `% 2` & malicious threat ignored.
     - Slice 4 `CoreV3Hybrid`: drops `Stmt::If`, overwrites earlier `return`, ignores `keygen`/`decrypt`/`R_KEM`/`R_DEM` (plaintext-returning `HybridPKE` certified, live Lean 4); `assumption_targets_param` certifies vacuous `TRIVIAL_K(K), TRIVIAL_D(D)`.
     - Slice 2 `CoreV3Mac`: drops `Stmt::If`, overwrites earlier `return`, lowers any 2-arg call (`LeakKey`) to `PrfEval`, ignores `keygen`; `Bits(1 + 0)` falls back to 128-bit tag (all certified, live Lean 4).
     - Slice 1 `CoreV3`: accepts `algebra G : Z_p_star` + `params: G = DummyTinyGroup` as `128.0 b ✓ BAKED` (live Lean 4); `CoreV3Correct.lean:773` defines `CorrectObligation (.pke | .kem) = True`.
     - `CoreV3Correct`: `Stmt::Expr` drops trailing statements (`return 0` certifies); `<<<`/`>>>` lowered to unbounded `Shl`/`Shr`; `"__x"` helper capture causes FP & FN; `assert(false)` vacuously certifies `decrypt = 0` (all live Lean 4).
     - Rewrite + V1/V3 binding: 128-bit OTP hiding 256-bit `m` passes `verify-cert --source --both` (live Lean 4); `rw_tdp_eval_invert`/`rw_kem_encaps_decaps_roundtrip`/`prf_stretch===prg_stretch` drop preconditions (live Lean 4); V3 `verify-cert --source` ignores broken second theorem not in cert; `infoflow.rs` misses implicit flows, renamed secrets, `hash_leak`, `FakeEnc`.
   - **Solvers, LRAT & ZK (`DEEP-SLV-01`..`15`):**
     - `LratUnsat`/`LratUnsatV2` never bind `cnf` to games/loss (`cnf=[[1],[-1]]` certifies `Bits(1)~=Bits(128)` with zero loss in live Lean 4); `AC4` tests only hardcoded `pub_i = i + 3` (misses `IsZero`/`FieldToBits`, false UNSAT on `w^2==x` mod `65537`); Tier 3 bit-blasts mod `2^16` instead of `F_65537`; `oven bake` awards `◌ PROOFED` to `zk_tx` `require: 1 == 0`; `solve_uflia` false `Unsat`; live panic on composite `prime = 15`; `AC4` silently ignores BN254/BLS12-381 `BigInt` primes & `GF(2)`; 4 symmetric LRAT "Wide Trail" certs are hardcoded 6–8 clause tautologies accepting a 1-round toy cipher; ZK name-based heuristics (`priv_*`, `amount`, `range_check`), `salt==salt`/`and`/`Pow>8` bypasses, `Ac4Result::Unknown` exiting `0`, `HiGHS` status/gap/fallback clamping, `CdclSolver` literal `0` strip & LRAT dup-literal divergence.
   - **Lattice & Estimators (`DEEP-LAT-01`..`15`):**
     - MLWE `q = 2^40 + 3329` `u32` wrap (`181.0 b ✓ OK`); `eta=0.0001`/`sigma=0.0001` clamped to `0.5` (`149.8 b ✓ OK`); ES-02 override-guard bypass (`Grover(4096)` → `4096 b ✓ OK`); `sqrt(Adv + 1/2)` drops `+ 1/2` and `sqrt(1/2^2000)` underflows to `∞`; `check_le` ignores negative terms; keyspace bypass via `k || 0:112`, `0:128`, `(pk, sk)` sum, `keyspace_cappable: false`; QROM query-degree scaling (+56..64 b); `sample_gaussian` infinite hang & truncation; `enum_svp` silent root abort on `f64` overflow; `ScaledGso` collapsing 2D lattices to 1D; `discrete_gauss` Box-Muller 10.4% TVD bias; `lpn.rs` $2^b$ double-count, `ml-dsa-*` omitting MSIS, `dual_attack` plateau, `sd.rs` BJMM; GNFS +4..6.6 b overestimate, `beta_sis=-5` → `1196 b`, `Z_p^*`/composite/pairing DDH undetected; silent `lll`/`bkz`/`--synthesize-params` clamping.
   - **Syntax, Parser, Typechecker & IR (`DEEP-SYN-01`..`15`):**
     - Broken-primitive scanner bypassed by decoy `scheme MD5:`, local alias `ns["MD5"]`, and comment `// #![allow(legacy_primitive)]`; wholesale `Z(p)`/`F(q)`/`G.Elem`/`Bits(n)`/`Secret→Public` type erasure; unchecked call-site arg types & mutable type-changing reassignment; `BRK-25`/`E_TYPE_NONCE_REUSE` bypassed by reassignment or `{ 0: pad }`/`[pad]`; silent `[secret]` parameter drop, duplicate `claim:` overwrite, and garbage effect rows; `@constant_time` (6 bypasses), `QReg` no-cloning (6 bypasses), L3 `decreases` (4 bypasses), cross-party `HKDF` bypass, Adequacy Gate 4/7 & zero-leakage bypasses; lexer/parser bit-width suffix collision; multi-kind scheme / AEAD / alias / duplicate-decl gaps; degenerate `Bits(0)`/`Bits(-8)`/`Z(0)`/`F(4)`; block-comment indentation break; `E_SYN_AMBIGUOUS_XOR` alias bypass.
   - **Evaluator, Algebra & Stdlib (`DEEP-EVAL-01`..`21`):**
     - `ZKP.verify`/`SigmaBullets.verify` accept arbitrary fake witnesses; Wesolowski `VDF.verify` accepts `(0, 0)` for $T=10^9$; `Pr[e1] == Pr[e2]` bypasses `EV-01`; `P256`/`Ristretto255`/`BLS12_381` `is_on_curve` ignores curve identity & accepts `x+p`; `FROST`/`AdaptorSig` accept `(O, 0)`; `Shamir.split` `n >= p` leaks plaintext at `x = p`; `Rabin`/`GM`/`Paillier` bogus/unvalidated outputs; AST vs VM `Byte` bitwise divergence; `exec_protocol` flat cross-party scope overwrite; `ThresholdExp` literal re-triggers `EV-02` hardcoded `sk_s = 1`; `OnHandler` silently ignored; composite-modulus `Matrix` det/inv false errors; `Bits(8)`/`Bytes(1)` sampling as `Int` & `Bits(5)||Bits(12)` → 24 bits; `Bits(-8)` OOM SIGABRT, `Set(Bool,-1)` panic, `1 clmul -1` infinite loop, `abs(-2^127)`/`1<<127` wrap, `0^-1 = inf`, cross-ring `<`, `<-$` deterministic RHS, `ElGamal` `r=0` & Ristretto255 6.67% modulo bias.
   - **Cryptanalysis, `trace_equiv`, `symbolic_msr`, CLI & LaTeX (`DEEP-AUX-01`..`16`):**
     - `RED-PSI-QUARTER` name-based fabricated `BURNT` on identical games (`guess`); `trace_equiv` returning `✓ EQUIVALENT` on 4 secret-leaking protocols (and FP on `if diff(0,1)==0: 42 else: 42`); Caesar claiming `IND_EAV` baking `◌ PROOFED` (`∞ b`); module-stripped witness cross-contamination; identity cipher `return m` baking `◌ PROOFED`; `cook --to rust --certify` printing `Lean 4 translation cert: VERIFIED` without running Lean on diverging `i64` Rust; unwired `symbolic_msr` returning `Verified` on budget hit; `run_l1_falsifier` defaulting JSON/WASM verdict to `"Baked"`; `BRK-22`/`23` `param_name_is_key`; `ConcurrentRosDetector` dead-code bypass & non-interactive FS FP; `BRK-25` 3-tuple bypass; `verify-artifact` awarding `SILVER` to empty file; `resolve` calling 40 primitives "L3-certified" when 0/13 stdlib files certify; `proofoven-latex` omitting theorems/admits/`with:` base/threat headers & corrupting `~=_s`; `mutate --suite soundness` counting `✓ BAKED` as `KILLED`; `NONCE-REUSE` FP on long-term AES-GCM key.

---

## 5. Gate Resolution (To Be Filled After External Audits Return)

- **Status:** **PAUSED AT GATE `G-A`** — awaiting external audit findings files in `specs/17-verified-reliability/auditor/*_Findings_G-A.md` and explicit user approval to enter Phase B (Planning).
- **External findings files processed:** *(pending)*
- **Consolidated confirmed findings & fixtures added:** *(pending)*
- **Open confirmed `CRITICAL` findings:** *(pending)*
