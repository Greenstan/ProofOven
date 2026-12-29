# Orchestrator Severity Calibration, Deduplication & Core-vs-Peripheral Audit (Phase A, Rounds 0–5)

- **Spec / Phase:** Spec 17 (`17-verified-reliability`), End of Phase A (Gate `G-A`)
- **Scope:** Complete orchestrator audit of all **318 raw findings** reported across 28 Phase A exploration reports (`S17-A-01..12` + Round 1 `deep_*.md` + Round 2 `r2_*.md` + Round 3 `r3_*.md` + Round 4 `r4_*.md` + Round 5 `r5_*.md`).
- **Rubric Applied Uniformly (`specs/17-verified-reliability/orchestrator_prompt.md` §6):**
  - **`CRITICAL`** — *can directly change a ProofOven security verdict or certificate* (false `✓ BAKED` / `◌ PROOFED` / `✓ MEETS TARGET` / `✓ ACCEPTED` / `✓ EQUIVALENT`; false `🔥 BURNT` / `◔ UNDERBAKED` on valid crypto/proofs; unsound Lean 4 kernel metatheory theorem invalidating certificates; broken cryptographic `verify`/collision/forgery stdlib primitive flipping security verdicts; or cryptanalytic attack emitting fabricated `reexecuted_verified=true` / `verified=true` witnesses).
  - **`HIGH`** — *misleading output, broken documented feature, live panic/infinite-loop DoS, or host/supply-chain security bug outside ProofOven's verdict/certificate computation* (host/supply-chain bugs are additionally tagged `[HOST-SEC]` / `[SUPPLY-CHAIN]` so they remain prioritized without conflating them with §6 verdict-forging `CRITICAL`s).
  - **`MED`** — *wrong but contained* (narrow edge case, silent precision clamping, contained completeness bug, minor CLI/diagnostic drift).
  - **`LOW`** — *cosmetic or hygiene* (typos, display width, packaging stubs).
- **Partitioning Rule (User Priority):**
  - **`CORE`** — core language syntax/lexer/parser/typechecker/IR; core calculations/algebra/VM↔AST/stdlib crypto; core prover/rewrites/certcheck/Lean 4 kernel/solvers/lattice/estimators; core `check`/`test`/`roast`/`attack`/`bake`/`estimate` verdicts and diagnostics (Phase D Waves W1–W7).
  - **`PERIPHERAL`** — surfaces that depend on the core and can be scheduled in later phases/specs (`website/`, `studio/`, `editors/`, `pantry`, `tui`, `kernel.rs`, `exotic.rs`, `diff.rs`, `lsp`/`init`/`fmt`/`bench`/`bigo`/`sweep`/`trace`/`completions`, `proofoven-latex`, `proofoven-wasm`, `cook --to rust/bin`, `verify-artifact`, `resolve`, `mutate`, `gpu_kernels`, `docs/`/`examples/` drift).

---

## 1. Executive Summary & Convergence Curve

| Round | Focus | Reports | Raw (`C / H / M / L`) | Merges | Calibrated Total (`C / H / M / L`) | Calibrated **CORE** (`C / H / M / L`) | Calibrated **PERIPHERAL** |
|---|---|---:|---|---:|---|---|---|
| **A1/A4 (R0)** | Baseline, claims & TCB audit | `gaps.md` §3 | `12` (`4 / 8 / 0 / 0`) | 0 | `12` (`9 / 3 / 0 / 0`) | **`11` (`8 / 3 / 0 / 0`)** | `1` (`1C`) |
| **Round 1** | First full 14-crate + Lean deep-dive | 6 `deep_*.md` | `98` (`47 / 37 / 14 / 0`) | −3 | `95` (`48 / 33 / 14 / 0`) | **`90` (`47 / 29 / 14 / 0`)** | `5` (`1C / 4H`) |
| **Round 2** | Fresh angles, Lean metatheory, workflows, KATs, security | 6 `r2_*.md` | `69` (`25 / 31 / 13 / 0`) | −1 | `68` (`25 / 30 / 13 / 0`) | **`56` (`24 / 20 / 12 / 0`)** | `12` (`1C / 10H / 1M`) |
| **Round 3** | Remaining ~60k LOC big modules (152 rules, bridge, VM, invert, targeted, pantry) | 6 `r3_*.md` | `74` (`20 / 38 / 16 / 0`) | 0 | `74` (`30 / 28 / 15 / 1`) | **`62` (`30 / 21 / 11 / 0`)** | `12` (`0C / 7H / 4M / 1L`) |
| **Round 4** | Final ~18.5k LOC 0–3-mention files (`game_ir`, `threat`, `pk_sym_extra`, `targeted_oven`, CLI UI) | 5 `r4_*.md` | `40` (`8 / 21 / 10 / 1`) | −3 | `37` (`14 / 13 / 9 / 1`) | **`28` (`14 / 8 / 6 / 0`)** | `9` (`0C / 5H / 3M / 1L`) |
| **Round 5** | **Core-only convergence & >2,900 differential/fuzz cases** | 5 `r5_*.md` | **`25` (`6 / 10 / 9 / 0`)** | 0 | **`25` (`10 / 6 / 9 / 0`)** | **`25` (`10 / 6 / 9 / 0`)** | `0` |
| **TOTAL** | **Full ProofOven toolchain** | **28** | **`318` (`110 / 145 / 62 / 1`)** | **−7** | **`311` (`136 / 113 / 60 / 2`)** | **`272` (`133 / 87 / 52 / 0`)** | **`39` (`3 / 26 / 8 / 2`)** |

**Key Takeaways from the Orchestrator Calibration Pass:**
1. **Subagent severity bias was asymmetric:**
   - **15 over-estimations (downgraded):** Subagents repeatedly rated live panics/infinite loops, host/supply-chain bugs (`pantry`, `allow_io`, Rust codegen), peripheral tools (`oven diff`, `exotic-scorecard`), unwired code (`symbolic_msr`), and completeness FNs (`boneh_durfee`, WASM MILP fallback) as `CRITICAL` even when they do not change a ProofOven verdict or certificate under §6.
   - **41 under-estimations (upgraded):** Subagents conservatively rated false `🔥 BURNT` verdicts on valid proofs/keys (`R2-UX-01`, `R2-UX-04`, `R3-PRV-10`, `R4-IR-07`, `R4-CA-05/06`, `R3-TRG-04`), false `✓ BAKED`/`◌ PROOFED`/`✓ MEETS TARGET` verdicts (`S17-A-01/06/08/09/10`, `R2-UX-05`, `R2-CMP-06`, `DEEP-AUX-08`, `R3-BRG-04/05/08`, `R3-INV-08`, `R4-IR-03/06`, `R5-PRV-04`, `R5-EST-01`, `R5-VRD-03/04`), Lean 4 metatheory/rewrite-soundness defects (`R2-LEAN-08`, `R3-PRV-09/11/12/13`, `R4-PRV-06/07`), fabricated `verified=true` attack witnesses (`R4-CA-03`, `R3-TRG-09/10`), and forged stdlib crypto verification/decryption primitives (`DEEP-EVAL-06`, `R2-STD-08/09`, `R2-UX-08`, `DEEP-LAT-12/13`) as `HIGH` instead of `CRITICAL`.
2. **Convergence assessment (why Gate `G-A` is ready now rather than Round 6):**
   - Core Calculations/VM↔AST (`1,010` differential cases): **0** new calibrated `CRITICAL`s (`2H`).
   - Core Syntax/Types (`464` fuzz cases): **1** new calibrated `CRITICAL` (`R5-SYN-01` lambda bypass of `freshness.rs`).
   - Core Solvers/Lattice/Estimators (`1,240+` fuzz cases): **1** new calibrated `CRITICAL` (`R5-EST-01` `return true` skipping AC4; `0` raw `CRITICAL`s).
   - The remaining **8** Round-5 calibrated `CRITICAL`s (`R5-PRV-01..04`, `R5-VRD-01..04`) are **additional manifestations of two already-diagnosed architectural root causes** that Phase D Waves W1–W2 will replace structurally (the duplicated ~15k LOC V3 bridge/`refine` lowering seams, and the non-lattice `bake.rs` verdict aggregation & scheme-check pipeline).
   - Bringing in independent external auditor models at Gate `G-A` now provides model diversity rather than diminishing same-model returns.

---

## 2. Cross-Round Exact & Near-Duplicate Merges (7 Merged: `318 → 311`)

| Dropped / Merged ID | Canonical ID | Overlap Basis |
|---|---|---|
| `DEEP-EVAL-01` (`CRITICAL`) | `DEEP-AUX-06` (`CRITICAL`) | Both report `oven cook --to rust --certify` tautological `.cert.lean` + semantic `i64` codegen divergence. |
| `DEEP-EVAL-15` (`HIGH`) | `DEEP-LAT-11` (`HIGH`) | Both report `discrete_gauss(sigma)` Box-Muller rounded continuous Gaussian (10.4% TVD bias). |
| `DEEP-SLV-11` (`HIGH`) | `DEEP-AUX-10` (`HIGH`) | Both report `ConcurrentRosDetector` silenced by dead `H(sid)`; `DEEP-SLV-11` adds non-interactive FS FP (preserved in notes). |
| `R2-UX-07` (`HIGH`) | `R2-STD-01` (`HIGH` after cal.) | Exact duplicate: `eval.rs:5958-5968` OS-entropy default seed silently overrides scenario `[seed = ...]` on every run. |
| `R4-EVL-01` (`HIGH`) | `R3-CLI-06` (`HIGH`) | Both report `oven trace --into-primitives` scanning raw source text (dead `if false:` branches, zero/empty substituted inputs). |
| `R4-EVL-02` (`HIGH`) | `R3-CLI-08` (`HIGH`) | Both report `stdlib/dist.rs` accepting negative probabilities (`entropy = -2`, `min_entropy = -1`, `tvd > 1`); `R4-EVL-02`'s `tvd(s, hist(s)) == 1.0` & `choose` truncation are retained under the merged item. |
| `R4-EVL-04` (`MED`) | `R3-CLI-05` (`HIGH`) | Exact duplicate: `--redact-secrets` leaks secrets in `print`, `log`, `outputs`, and traces. |

*(Partial sub-clause overlaps kept distinct with cross-references: `R3-INV-01` is the live-confirmed repro of residual Spec 16 `VD-03`; `R5-VRD-03(d)` overlaps `R3-INV-02` on `@correctness(delta >= 1)` while `(a)(b)(c)` are new; `R4-IR-06` expands `DEEP-SYN-10` Gate 7; `R3-BRG-03` expands `DEEP-KRN-14` across V1/V2/V3Correct.)*

---

## 3. Orchestrator Severity Downgrades (15 Findings Over-Estimated by Subagents)

| ID | Scope | Raw → Calibrated | Extra Tag | §6 Calibration Rationale |
|---|---|---|---|---|
| `R2-CMP-02` | Core | `CRITICAL → HIGH` | `[DoS]` | 4-site parser infinite loop on stray `}` is a severe `ROBUSTNESS` DoS, not a verdict/certificate forgery. |
| `DEEP-SLV-07` | Core | `CRITICAL → HIGH` | `[CRASH]` | Live panic (`rc=101`) on composite `prime = 15` fails closed (crash) rather than forging a verdict/certificate. |
| `R2-STD-01` *(+`R2-UX-07`)* | Core | `CRITICAL → HIGH` | — | Scenario `[seed = ...]` override breaks documented reproducibility (`HIGH`), not security verdicts. |
| `R2-SLV-01` | Core | `CRITICAL → HIGH` | — | `boneh_durfee_factor` missing $N^{0.25} \le d < N^{0.292}$ is a broken cryptanalytic feature (`SOUND-FN`), matching `R2-SLV-03`, `R2-SLV-04`, `R3-TRG-06`, `R3-TRG-07` (`HIGH`). |
| `R2-SLV-02` | Core | `CRITICAL → HIGH` | — | `solve_milp_fallback` false `Infeasible` is WASM/no-HiGHS-only and read-only, matching `DEEP-SLV-14` (`HIGH`). |
| `R2-CMP-03` | Core | `CRITICAL → HIGH` | — | `ProofOven.kitchen` accepting explicit user-supplied `target_bits = 0` & ignoring `[project] level` / 9 dead settings is a missing config guardrail / broken feature. |
| `DEEP-AUX-07` | Core | `CRITICAL → HIGH` | `[W5-BLOCKER]` | `symbolic_msr.rs` returning `Verified` on budget hit is currently 100% unwired from CLI/WASM (`S17-A-04`); becomes `CRITICAL` the moment it is wired in W5. |
| `R2-SEC-02` | Peripheral | `CRITICAL → HIGH` | `[HOST-SEC]` | Rust codegen newline injection in `cook --to rust/bin` is a severe host-security bug, outside ProofOven's verification verdict/certificate pipeline. |
| `R2-SEC-03` | Peripheral | `CRITICAL → HIGH` | `[HOST-SEC]` | Pantry path traversal (`publish`/`vendor`/`install --mirror`) is a severe host-filesystem vulnerability, outside ProofOven's verdict/certificate pipeline. |
| `R2-SEC-04` | Peripheral | `CRITICAL → HIGH` | `[HOST-SEC]` | `allow_io` / `allow_io_dirs` sandbox bypass is a severe host-security bug, outside ProofOven's verdict/certificate pipeline. |
| `R3-CLI-01` | Peripheral | `CRITICAL → HIGH` | `[SUPPLY-CHAIN]` | `oven pantry audit` no-op pack digest check & stripped-lockfile bypass is a severe supply-chain defect in the peripheral package manager. |
| `R3-CLI-02` | Peripheral | `CRITICAL → HIGH` | `[HOST-SEC]` | `pantry install --mirror` symlink overwrite, self-attested SHA-256, and `pantry update`/`oven lock` wiping digests are severe peripheral package-manager defects. |
| `R4-UI-01` | Peripheral | `CRITICAL → HIGH` | — | `oven diff` reporting `[IDENTICAL]` on sabotaged files is misleading peripheral diff tooling, not a verifier verdict/certificate. |
| `R4-UI-02` | Peripheral | `CRITICAL → HIGH` | — | `oven exotic-scorecard` awarding `18/20 PASS` to 0-byte file is a broken internal benchmark-scoring wrapper, not a core verifier verdict. |
| `R3-CLI-12` | Peripheral | `MED → LOW` | — | VS Code extension declaring LSP settings without a client entrypoint is an unfinished packaging stub. |

---

## 4. Orchestrator Severity Upgrades (41 Findings Under-Estimated by Subagents)

All 41 upgraded findings were rated `HIGH` by subagents despite directly changing a ProofOven security verdict (`✓ BAKED` / `◌ PROOFED` / `✓ MEETS TARGET` / `🔥 BURNT`), a Lean 4 certificate/theorem bound, a `verified=true` attack witness, or a cryptographic `verify`/decryption primitive:

| ID | Scope | Raw → Calibrated | §6 Calibration Rationale (Direct Verdict / Certificate Impact) |
|---|---|---|---|
| `S17-A-01` | Core | `HIGH → CRITICAL` | Default `oven bake` awards `✓ BAKED` and prints `Trusted base: Lean 4 kernel` without invoking Lean 4. |
| `S17-A-06` | Core | `HIGH → CRITICAL` | Deferred-to-V3 hops print `✓ verified` and award `◌ PROOFED` (`rc=0`) under `--no-certify` or L2 without running V3. |
| `S17-A-08` | Core | `HIGH → CRITICAL` | `keyspace.rs` `is_key_param_name` flips `oven estimate` from `16.0 b BURNT WEAK (rc=4)` to `128.0 b MEETS TARGET (rc=0)` on rename `k → material` (same class as `DEEP-LAT-06`, `R4-IR-01`). |
| `S17-A-09` | Core | `HIGH → CRITICAL` | `bake.rs:3971` marks a Lean-rejected V3 certificate as certified in Stage 5 concrete estimates. |
| `S17-A-10` | Core | `HIGH → CRITICAL` | Broken `GGH(3072)` rated `132.0 b ✓ OK (rc=0)` and Shor-broken `LowOrder(G)` passes `--quantum` without error. |
| `DEEP-EVAL-06` | Core | `HIGH → CRITICAL` | `FROST.verify` & `AdaptorSig.verify` accept forged `(O, 0)` under identity PK `O` on arbitrary messages (consistent with `DEEP-EVAL-02/03/05`, `R2-STD-04/05`). |
| `DEEP-LAT-12` | Core | `HIGH → CRITICAL` | BKW double-count inflates LPN-128 from `95 b` (fail) to `214 b ✓ OK` (pass); `ml-dsa-*` omits MSIS — directly flips `✓ MEETS TARGET`. |
| `DEEP-LAT-13` | Core | `HIGH → CRITICAL` | GNFS rates `RSA-2900` as `128.6 b ✓ OK`; `beta_sis = -5` rates `1196.0 b ✓ OK` — directly flips `✓ MEETS TARGET`. |
| `DEEP-AUX-08` | Core | `HIGH → CRITICAL` | `run_l1_falsifier` defaults JSON/WASM verdict to `"Baked"` (`ok: true`) even with 0 proofs or `W_ATTACK_INCONCLUSIVE`. |
| `R2-CMP-06` | Core | `HIGH → CRITICAL` | `oven --format json compile` emits `"ok": true, "verdict": "Baked"` (`rc=0`) on `Severity::Error` + `Burnt` (`E_TYPE_NONCE_REUSE`). |
| `R2-STD-08` | Core | `HIGH → CRITICAL` | `FROST`/`AdaptorSig` scalar malleability `z ± order` and forged `pre_verify(O, O, {R: O, T: O, s_hat: 0})` break SUF-CMA verification. |
| `R2-STD-09` | Core | `HIGH → CRITICAL` | `ABE.encrypt` and `IPFE.encrypt` accept identity PKs, allowing zero-secret forged keys to decrypt arbitrary ciphertexts without `msk`. |
| `R2-LEAN-08` | Core | `HIGH → CRITICAL` | `CoreV3Hybrid.lean::checkHybridCertV3_sound` mixes `[0, 1/2]` bit-guessing with `[0, 1]` KEM/DEM advantage (factor-of-2 soundness bug in live Lean 4 kernel theorem). |
| `R2-UX-01` | Core | `HIGH → CRITICAL` | `by reduce` on any 3+-tuple game (incl. official guide's textbook ElGamal reduction) falsely rejects its own cert as `🔥 BURNT`. |
| `R2-UX-04` | Core | `HIGH → CRITICAL` | `by stat_tvd \| loss: 0` on valid perfect-secrecy `===` claims (`examples/17`) falsely returns `🔥 BURNT` (`rc=5`). |
| `R2-UX-05` | Core | `HIGH → CRITICAL` | `oven estimate` ignores compile errors and prints `[✓ MEETS TARGET]` (`rc=0`) on 0-theorem / erroring files. |
| `R2-UX-08` | Core | `HIGH → CRITICAL` | `infoflow.rs` treats `decrypt*` as hiding (hiding plaintext leaks) and false-fires `E_INFOFLOW_SECRET_LEAK` on every symbolic `senc`/`aenc`. |
| `R3-INV-08` | Core | `HIGH → CRITICAL` | `// two_time_pad` comment on `@allow(legacy_primitive)` suppresses `E_TYPE_NONCE_REUSE` file-wide (`rc=5 → rc=0`). |
| `R3-TRG-04` | Core | `HIGH → CRITICAL` | Inverted Garner CRT formula in `rsa_crt_checks` falsely burns valid small RSA CRT keys (`BRK-RSA-CRT`) while being dead code on all real keys. |
| `R3-TRG-09` | Core | `HIGH → CRITICAL` | `analyze_boomerang_bct` emits an impossible 5-round AES trail marked `verified=true` and errs 256× on `ToySpn16`. |
| `R3-TRG-10` | Core | `HIGH → CRITICAL` | `compute_ddt`/`compute_lat` discard output bits `>= log2(len)`, passing 100%-linear S-boxes (`S(x) = x << 4`) and leaking S-boxes. |
| `R3-PRV-09` | Core | `HIGH → CRITICAL` | `game H2 = H1 with:` appends `k = 0:128` after `c = m xor k` as dead code, dual-certifying a "zero-key" cipher in live Lean 4. |
| `R3-PRV-10` | Core | `HIGH → CRITICAL` | 41/152 rewrite rules diverge between `rules.rs` and `certcheck`/`CryptoExpr.lean`, causing valid `aead_dec(aead_enc(...)) === m` to falsely burn (`🔥 BURNT`) in Stage 4. |
| `R3-PRV-11` | Core | `HIGH → CRITICAL` | Under-guarded rewrite rules (`rw_kem_implicit_reject_uniform` 1-bit `s` at loss 0, `rw_sample_unused_elim` empty dist, homomorphic rules) enable false rewrite proofs. |
| `R3-PRV-12` | Core | `HIGH → CRITICAL` | `replay_trace` passes `facts = None`, failing open (`true`) on all relational guards (`fresh`, `indep`, `disjoint`, `!reused`). |
| `R3-PRV-13` | Core | `HIGH → CRITICAL` | `extract_hybrid_multiplier` undercounts `0..=N` (`N+1`) and `-5..N` (`N+5`) as `N`, certifying strictly too-small hybrid bounds. |
| `R3-BRG-04` | Core | `HIGH → CRITICAL` | Rust `CoreV3Correct` `Shl`/`Shr` overflow divergence causes Rust certcheck to accept (`rc=0`) a broken cipher that Lean 4 rejects (`rc=3`). |
| `R3-BRG-05` | Core | `HIGH → CRITICAL` | `oven cook --to lean --verify` vacuously certifies L3 0-theorem secret-leaking protocols and L0–L2 `🔥 BURNT` admitted files in live Lean 4 (`rc=0`). |
| `R3-BRG-08` | Core | `HIGH → CRITICAL` | `oven bake --cert-v2` fails open to `◌ PROOFED` (`rc=0`) even when BOTH Rust V2 and live Lean 4 explicitly print `REJECTED certificate(s)`. |
| `R4-IR-03` | Core | `HIGH → CRITICAL` | `RSA(8)`, `const SMALL_N = 512; RSA(SMALL_N)`, and undeclared `PRF(NaN)` silently rate `132.0 b` / `128.0 b ✓ MEETS TARGET` (`rc=0`). |
| `R4-IR-06` | Core | `HIGH → CRITICAL` | `threat.rs` accepts impossible thresholds (`5-of-2`, `1-of-0`, `Mobile(0)` → `◌ PROOFED`, `rc=0`) and omits protocol-vs-theorem threat subsumption. |
| `R4-IR-07` | Core | `HIGH → CRITICAL` | Raw-string threat scanning on `label "..."` falsely burns (`🔥 BURNT`, `0.0 b`, `rc=5`) valid classical `DDH(P256)` and `QPT` `MLWE` theorems. |
| `R4-CA-03` | Core | `HIGH → CRITICAL` | `targeted_oven.rs` ignores explicit `curve_order_q`/`secp256k1` and emits fabricated wrong private keys marked `reexecuted_verified=true` (`rc=5`). |
| `R4-CA-05` | Core | `HIGH → CRITICAL` | `witness.rs` name-based `parse_claim_profile` flips valid schemes to `🔥 BURNT` (`rc=5`) on identifier rename (`CleanFeistel_enc → IndCcaFeistel_enc`). |
| `R4-CA-06` | Core | `HIGH → CRITICAL` | `witness_refutes_claim` lets pure `Distinguisher` (`BRK-21`) falsely burn `OW_CPA` (`rc=5`), ignores `passive_only_threat` and `reexecuted_verified`. |
| `R4-PRV-06` | Core | `HIGH → CRITICAL` | `is_identical_until_bad` bypassed in `verify-cert` by dead `SetFlag` after `Return` or `bad_flag ∈ params`. |
| `R4-PRV-07` | Core | `HIGH → CRITICAL` | `relational.rs` omits `OpaqueCall` from `is_effectful_node`, letting `oven bake` delete adversary oracle calls via `rw_game_dead_assign_elim`. |
| `R5-PRV-04` | Core | `HIGH → CRITICAL` | Citing a `lemma` using an undeclared assumption (`DDH(G)` in a `PRF` theorem) without `| loss:` bypasses `E_PROVER_UNSAT_OBLIGATION` (`rc=0`, `191–192 b ✓ OK`). |
| `R5-EST-01` | Core | `HIGH → CRITICAL` | Idiomatic `return true` in `@circuit fn ... -> Bool:` silently disables AC4, flipping 7/7 under-constrained circuits from `rc=5` to `rc=0` (`NO WITNESS`). |
| `R5-VRD-03` | Core | `HIGH → CRITICAL` | `oven bake --strict` ignores failing inline `test: assert(false)`, `level L0` skips auto-properties, `@no_auto_test` bypasses round-trip falsification on broken schemes. |
| `R5-VRD-04` | Core | `HIGH → CRITICAL` | `OvenVerdict::Baked.exit_code(strict=true) == 0` awards `✓ BAKED` (`rc=0`) under `--strict` alongside `W_BROKEN_PRIMITIVE` (MD5), `W_SMALL_KEYSPACE` (32-bit key), `W_HEURISTIC_FINDING`, and `W_UNCLAIMED_ATTACK_FOUND`. |

---

## 5. Peripheral / Deferred Findings Partition (39 Unique Findings)

Per user direction, these 39 findings live in secondary surfaces (`website/`, `studio/`, `editors/`, `pantry`, `tui`, `kernel.rs`, `exotic.rs`, `diff.rs`, `lsp`/`init`/`fmt`/`bench`/`bigo`/`sweep`/`trace`/`completions`, `latex`, `wasm`, `cook --to rust/bin`, `verify-artifact`, `resolve`, `mutate`, `gpu_kernels`, `docs/`/`examples/`) and can be scheduled after core Waves W1–W7 (with the 3 `CRITICAL`s and 5 `[HOST-SEC]`/`[SUPPLY-CHAIN]` `HIGH`s highlighted for immediate guardrails/disabling if exposed):

- **Peripheral `CRITICAL` (3):** `S17-A-05` (`proofoven-wasm` `bake_l2`/`bake_and_certify_rust`), `DEEP-AUX-06` (`cook --to rust --certify` tautological cert + `i64` divergence), `R2-SEC-01` (live Lean 4 injection in `cook --to rust --certify`).
- **Peripheral `HIGH` (26):**
  - `[HOST-SEC]` / `[SUPPLY-CHAIN]` (5): `R2-SEC-02` (Rust codegen injection), `R2-SEC-03` (Pantry path traversal), `R2-SEC-04` (`allow_io_dirs` sandbox bypass), `R3-CLI-01` (`pantry audit` bypass), `R3-CLI-02` (`pantry install --mirror` symlink overwrite / digest wipe).
  - Other Peripheral `HIGH` (21): `DEEP-AUX-12` (`verify-artifact` `SILVER`), `DEEP-AUX-13` (`resolve` "L3-certified"), `DEEP-AUX-14` (`proofoven-latex` drops theorems/admits), `DEEP-AUX-15` (`mutate --suite soundness`), `R2-CMP-09` (`lsp` panic), `R2-CMP-10` (`lsp` mojibake/`lint`), `R2-CMP-11` (`--format sarif` non-JSON on aux cmds), `R2-CMP-12` (`oven init` broken templates), `R2-SEC-05` (`proofoven-latex` injection), `R2-SEC-09` (`website/` playground `ParBaked` green + 19 broken snippets), `R2-UX-10` (`docs/` & `examples/` drift), `R3-CLI-03` (`pantry install` revoked/SecSemVer), `R3-CLI-04` (`oven bench` panic & Big-O misclass), `R3-CLI-05` (+`R4-EVL-04`, `--redact-secrets` leaks), `R3-CLI-06` (+`R4-EVL-01`, `trace --into-primitives`), `R3-CLI-07` (`studio/`), `R4-UI-01` (`oven diff`), `R4-UI-02` (`exotic-scorecard`), `R4-UI-03` (`oven kernel --stdio` panics), `R4-UI-04` (`AttackTuiApp`), `R4-UI-05` (`kernel --install-jupyter` & literate `.oven.md`).
- **Peripheral `MED` (8):** `R2-CMP-13` (`oven fmt` rewriting `scheme : SymEnc`), `R3-CLI-09` (`oven sweep`), `R3-CLI-10` (`oven bigo`), `R3-CLI-11` (`compile --show-derived` / `completions` `SIGPIPE`), `R3-VM-15` (GPU/WGSL kernels), `R4-UI-06` (`run_trace_tui`), `R4-UI-07` (`exotic.rs` path match), `R4-PRV-09` (`mutate --source`).
- **Peripheral `LOW` (2):** `R3-CLI-12` (`editors/vscode` stub), `R4-UI-08` (`render.rs` witness fold & UTF-8 underline).

---

## 6. Eight Core Architectural Root-Cause Families (272 Core Findings Collapse Into 8 Structural Fixes)

Although the calibrated register contains **272 Core findings** (`133C / 87H / 52M`), nearly all of them stem from **8 concentrated architectural root causes** that map 1-to-1 onto Spec 17 Phase D Waves W1–W7:

1. **Duplicated, fail-open AST lowering in V3 bridges (~15k LOC) & `game_lower.rs` (Wave W1):** Drops `If`/`Match`/`Abort`/`Leak`/`Loop`/reassignments, overwrites earlier `return`, uses `.first()` on corrupted parties/messages, ignores `keygen`/`decrypt`/`R_KEM`/`R_DEM`, replaces repeated PRF ideal calls with fresh samples, strips `% q` on `Mul`, defaults unparseable `q_V`/`Bits(1+0)`, and resolves cross-module names unqualified.
2. **Lean 4 metatheory statement defects & V1/V2/LRAT unlinked evidence (Wave W1):** `CryptoExpr.CanonicalTableValid` collapses all expressions; 10 soundness theorems proved vacuously from `false = true`; `CoreV3`/`CoreV3Sim`/`CoreV3Hybrid`/`CoreV3Correct`/`GameIrSoundness`/`AsyncUC`/`DensitySem` theorem statement gaps; 41/152 rewrite rules diverge from `certcheck`/`CryptoExpr.lean`; V2 `TreeForkingV2`/`IndiffV2`/`QromO2hV2`/`AgmV2`/`LeanWitnessV2`/`LratUnsatV2` and V2 `game_ir.rs` dual-certify unrelated games.
3. **Non-lattice verdict aggregation & silent fail-open paths in `bake.rs` / `prover.rs` / `runner.rs` (Wave W2):** Stage 1 `Burnt` (`E_TYPE_NONCE_REUSE`) and `E_INFOFLOW_SECRET_LEAK` leak to `PROOFED`; `ir.proto_items.is_empty()` bypasses `MD5`/`RC4`/`DES` even under `L3 --strict`; 0-theorem `protocol`s and `zk_tx` bake `PROOFED`; `bake --strict` ignores failing `test` blocks & severe warnings; 7 scheme kinds lack negative/forgery probes; default `bake` prints `Lean 4 kernel` without running Lean; `W_ATTACK_INCONCLUSIVE` / `Ac4Result::Unknown` exit `0`.
4. **Front-end type erasure, flat module scoping & syntactic security checks (Wave W6):** `Z(p)`/`F(q)`/`G.Elem`/`Bits(n)`/`Secret→Public` erasure; discarded call-site arg types; unqualified enum `match` catch-all; flat cross-module type/enum tables; `freshness.rs`/`@constant_time`/`QReg`/`decreases` bypassed by lambdas, reassignment, and containers; inclusive `..=` slice truncation.
5. **Estimator silent clamping, wraparound, missing provenance & name-based keyspace/threat logic (Wave W3):** MLWE `q` `u32` wrap; `eta`/`sigma` `0.5` clamp; ES-02 override bypass; `sqrt(+1/2)` drop & negative-term `check_le`; QROM query-degree bug; `keyspace.rs` name/const/multi-scheme bypasses; `GGH`/`LowOrder`/GNFS/BKW/MSIS catalog & formula errors; raw-string threat scanning.
6. **Unwired symbolic engines & unverified/name-based cryptanalysis (Waves W4–W5):** `symbolic_msr` unwired; no Tamarin/ProVerif reference adapters; `trace_equiv` drops control flow & returns `✓ EQUIVALENT`; `RED-PSI-QUARTER` & `witness.rs` name-based false `BURNT`; fabricated `reexecuted_verified=true` ECDSA/Schnorr witnesses; hardcoded 6-clause symmetric LRAT certs; missing `IND_EAV`/identity-cipher checks; `batch_gcd`/`rsa_crt`/`DDT`/`LAT`/`boomerang` math bugs.
7. **Solver & ZK AC4 soundness/domain defects (Waves W1 & W4):** `AC4` single hardcoded point `pub_i = i + 3`, `return true` skipping AC4, BN254/GF(2) ignored in favor of `F_65537`, Tier 3 mod `2^16` bit-blasting, `solve_uflia` false `Unsat`, `Highs`/`fallback` MILP bugs.
8. **Runtime crypto primitive & bitvector/hash serialization bugs (Wave W7):** `ZKP`/`SigmaBullets` dummy-scalar verify + unchecked `inner_product`; Wesolowski `VDF` `(0,0)` forgery; `BLS12_381` trailing-byte malleability; `FROST`/`AdaptorSig`/`ABE`/`IPFE` identity-PK & scalar malleability; `merkle_root` CVE-2012-2459; `Poseidon2` collisions; `H(-x) == H(x)` sign drop; `is_on_curve` ignoring curve identity; `bits(x, n)`/`x:n` width corruption; `discrete_gauss` 10.4% TVD bias; `Pr[e1] == Pr[e2]` bypassing `EV-01`.
