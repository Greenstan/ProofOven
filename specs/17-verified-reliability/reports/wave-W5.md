# Spec 17 — Wave W5 Completion Report (`reports/wave-W5.md`)

> **Branch:** `spec17-verified-reliability`
> **Parent commit:** `3a38afa` (Full Language Feature Corpus Expansion, `1,263` cases, `439/439` features)
> **Status:** **DONE — PAUSED at External Gate `G-W5`**

---

## 1. Executive Summary

Wave W5 delivered the complete reference symbolic protocol engine pipeline, hardened information-flow and bounded symbolic/equivalence analyzers, closed **all 7 Core Wave W5 findings**, **all 32 catalogued W6/W7 front-end/runtime corpus bugs** (`55 -> 0` `KNOWN-GAP` cases across `J`–`N`), and **all 12 confirmed findings** (`RT-W5-01`..`RT-W5-12`) from an independent internal Wave W5 adversarial red-team audit (`O11`):

- **Unified external engine crate (`proofoven-engines`, `#![forbid(unsafe_code)]`):** 11-engine registry, fail-closed status parsers for Tamarin `1.12.0`, ProVerif `2.05`, SMT-LIB 2.6, CryptoVerif, and Lean 4; strict translator guards (`#917` `last()`-in-restriction, zero raw axioms, quote/comment-aware lexing, identifier/tag injection sanitization); concrete bounded Dolev–Yao trace replay verifier (`replay.rs`); dual-engine combination with `O12` self-consistency, bug bundles, exit `6` (`EngineDisagreement`/`ReplayFailed`), and exit `3` (`EngineUnavailable`, zero silent fallback).
- **Live reference toolchains installed user-level (no `sudo`, ~598 MB, GPL subprocess-only boundary):** `tamarin-prover 1.12.0`, `Maude 3.5.1`, and `ProVerif 2.05` (via `opam 2.6.1`, OCaml `4.14.2`, headless `./build -nointeract`). Zero GPL binaries or upstream sources vendored or linked into MIT ProofOven.
- **All 7 Core W5 findings closed** (`S17-C-06`, `S17-A-03`, `DEEP-KRN-15`, `R2-UX-08`, `DEEP-AUX-02`, `DEEP-AUX-07`, `DEEP-AUX-16`).
- **All 32 catalogued W6/W7 corpus bugs closed** (`W6-J-01..09`, `W6-K-01..17`, `W7-J-01`, `W7-L-01..05`), driving `J`–`N` tracked gaps from **`55 -> 0`** (**`1,117/1,117 CERTAIN-ok`**, **`439/439` features**).
- **All 12 Internal Red-Team (`O11`) findings closed structurally** (`3` Critical, `3` High, `3` Medium, `3` Low), including closing an end-to-end `oven bake --engine both` `rc=0` `Proofed` bypass (`RT-W5-01` + `RT-W5-03`).
- **Oracle & Corpus verification:** `O1 w1_w4` **`101/101`**, `O1 w5` **`6/6`**, `O12` **`50/50`**, `O4` **`39/39`**, `O2` **`46/46`**, `O7` **`32/32`**, `O8` **`10/10`**, `O5` **`16/18`** (only the 2 pre-existing W6 findings `inv_lambda_wrap_R5_SYN_01` and `inv_decoy_scheme_DEEP_SYN_01`), clean-room Tamarin/ProVerif regression subset **`8/8`**, full corpus **`1,263` cases: `1,219` CERTAIN-ok / `0` CERTAIN-bad / `44` UNKNOWN / `0` GAPS / `0` panics / SV-COMP `+1,252`** (`A`–`I`: **`+125`**, up from `+120`).

---

## 2. Reference Toolchains & GPL License Boundary

| Tool | Exact Version | License | SHA-256 (Pinned Archive) | Integration Mode |
|---|---|---|---|---|
| `tamarin-prover` | `1.12.0` | GPL-3.0 | `201be06f469e47cff554df6ca93db8366fc2c69d70c61fcbd1370a1074b469c6` | External subprocess only (`~/.local/bin/tamarin-prover`) |
| `Maude` | `3.5.1` | GPL-2.0+ | `72ed1ca87e3b3d0dfc6ee1436baf154bf04c45ff97d521bec040c5e8dfc8f92c` | External subprocess via `MAUDE_LIB` wrapper (`~/.local/bin/maude`) |
| `opam` | `2.6.1` | LGPL-2.1 | `b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d` | Dev/CI build manager (`~/.local/bin/opam`, OCaml `4.14.2`) |
| `ProVerif` | `2.05` | GPL-2.0+ | `4871f53c32ab4a04669a060c4886ba5d9080496963fb980a9a62d2c429ceabc4` | External subprocess only (`~/.local/bin/proverif`, headless `./build -nointeract`) |

- **GPL boundary verified:** `git ls-files` and `compiler/**/Cargo.toml` contain zero GPL binaries, upstream `.spthy`/`.pv` sources, or linked GPL crates.
- **Disk impact:** ~598 MB total user-level install (`>= 50 GB` free disk remaining).
- **Live tool output quirks captured & handled:**
  - Tamarin `1.12.0`: clean runs print `/* All wellformedness checks were successful. */`; diff lemmas print `DiffLemma:  Observational_equivalence : verified (...)`; parse errors exit `1` with `"file.spthy" (line L, column C):\nunexpected ...`; built-in non-oracle rankings `S`, `s`, `C` used for `O12` heuristic invariance.
  - ProVerif `2.05`: summary strips empty `()` and prints bare `Observational equivalence is true.` / `cannot be proved.`; normal biprocess runs emit advisory `Termination warning: ...`; syntax/type errors exit `2` with `Error: ...`.

---

## 3. Core Wave W5 Findings Closed (`7/7`)

| Finding ID | Component(s) | Root-Cause Structural Fix | Key Tests |
|---|---|---|---|
| `S17-C-06` | `proofoven-engines/{registry,status,ir_model,tamarin,proverif,replay,combine}.rs`, `proofoven-cli/src/{lib,bake,workers}.rs`, `diag_registry.rs`, `docs/reference/diagnostics.md` | Built `#![forbid(unsafe_code)]` external engine crate with 11-engine registry, live Tamarin `1.12.0` + ProVerif `2.05` lowering/invocation, independent Dolev–Yao replay, `O12` checks, `--engine`/`--shadow` CLI flags, `E_ENGINE_DISAGREEMENT`/`E_ENGINE_REPLAY_FAILED`/`E_ENGINE_UNAVAILABLE` diagnostics, unified `workers` table, and strict zero-silent-fallback exit codes (`3` unavailable, `6` disagreement/replay-failed). | `proofoven-engines` (32/32), `w5_engines_cli_tests` (7/7), `O12` (50/50), `O4` (39/39) |
| `S17-A-03` | `proofoven-prover/src/infoflow.rs`, `proofoven-cli/src/bake.rs` | Added `#[serde(default)] pub span: Span` on `InfoFlowFinding`, propagated real spans into `E_INFOFLOW_SECRET_LEAK`, merged `loaded.diagnostics` + `infoflow_diags` into plain-text Stage-2 Burnt Forensics cards (matching JSON/SARIF), and ensured `E_INFOFLOW_SECRET_LEAK` blocks `ok: true` across Case A and Case B. | `w5_01_infoflow_downgrade`, `w5_engines_cli_tests::w5_o1_fixtures_and_infoflow_span_accuracy` |
| `DEEP-KRN-15` | `proofoven-prover/src/infoflow.rs` | Program-counter (`pc`) implicit-flow taint across `If`/`Match`/`While`/`For`/`Loop`/`IfExpr`/`ListComp`/`SetComp`/`Lambda`, structural key/exponent param seeding, interprocedural user `fn`/`scheme` body summaries (depth `<= 8`, cycle-safe), unshadowed `senc`/`aenc`/`PKE_Enc`/`pke_enc` handling, and all 9 `RT-W5-03` hardening fixes. | `w5_02_infoflow_implicit`, `w5_infoflow_tests` (23/23), `phase3b_cegis_infoflow_tests` (6/6), `wave5_infoflow_scheme_tests` (3/3) |
| `R2-UX-08` | `proofoven-prover/src/infoflow.rs`, `proofoven-engines/src/proverif.rs`, `proofoven-cli/src/bake.rs` | Removed `decrypt*`/`dec_*` hiding; enabled unshadowed symbolic `senc`/`aenc` (zero false fire on `w5_04`); fixed `ProtoComplete_<Role>` vacuity on 1-way roles in `proverif.rs` (`emitted_complete_roles`); credited live `< L3` reference Tamarin/ProVerif proofs without `assuming`/`realizes`/`requires`. | `w5_03_infoflow_decrypt`, `w5_04_infoflow_senc_fp`, `live_engines::one_way_clean_symbolic_senc_proves_without_vacuity` |
| `DEEP-AUX-02` | `proofoven-cryptanalysis/src/trace_equiv.rs` | Fail-closed `Inconclusive` on `lowering_incomplete`, finite `For`/`LoopRound` unrolling (`<= 32`), structural `List`/`HexBytes`/`Field`/`Index`/`Unary`/`IfExpr`, aligned 2/3/4/5-arg `senc`/`encrypt`/`AEAD_*`, `!=`/`not` polarity, >2-tuple right-nested projection, fail-closed `zip_bi_actions`, and `SearchState::canonical_key()` soundness fix (includes `t.remaining`, not just `len()`). | `w5_05_equiv_secret_leak`, `w5_symbolic_and_equiv_tests` (10/10) |
| `DEEP-AUX-07` | `proofoven-cryptanalysis/src/symbolic_msr.rs`, `proofoven-wasm/src/lib.rs` | Fail-closed `BudgetExhausted` on depth/branching/knowledge-closure cutoffs (`truncated == true`), structural secret & DH tracking, full hex encoding, `inv(inv(x))`/`inv(mul(x,y))`, `engine_id = "native-symbolic-msr"`, `trust_level = "EXPERIMENTAL"`, and WASM `symbolic_msr` entrypoint. | `symbolic_msr_tests` (12/12), `w5_symbolic_and_equiv_tests` (10/10), `proofoven-wasm` (9/9) |
| `DEEP-AUX-16` | `proofoven-cryptanalysis/src/{trace_equiv,proto_falsify}.rs` | Divergent `IfElse` branch continuation zipping (`w5_06` -> `Equivalent`), `ReusableKey` parameter-slot exemption for loop-hoisted keys (`DEEP-AUX-16(a)`), tightened by `RT-W5-08` so `OTP`/`XOR` and 2-arg nonce-less AEAD/CTR still fire `NONCE-REUSE`. | `w5_06_equiv_same_branch`, `w5_symbolic_and_equiv_tests` (10/10) |

---

## 4. All 32 Catalogued W6/W7 Corpus Bugs Closed (`55 -> 0` Gaps)

Every `tracked_bug` and stale `bug_notes` tag was removed from all 55 `.expect.toml` files under `J_lang_syntax/`, `K_lang_decls/`, and `L_stdlib_core/` after live verification (`1,117/1,117 CERTAIN-ok`, `0 GAPS`). Two obsolete negative fixtures whose old syntax became valid under `W6-K-02`/`W6-K-03` (`neg_124_stmt_big_o_bad_vary`, `neg_135_pstmt_phase_unquoted_ident`) were updated to test genuinely invalid `big_o` string `vary` bounds and numeric `phase 123:` names, exposing and fixing missing `TopDecl::Bench` / `Stmt::BigO` type-checking in `typecheck.rs`.

| Track | Bug IDs Closed | Cases | Primary Files |
|---|---|---:|---|
| **J — Syntax & Ops** (`10` IDs) | `W6-J-01` (`Circuit` arrow types), `W6-J-02` (empty brace import), `W6-J-03` (`break`/`continue` outside loop), `W6-J-04` (top-level `return`), `W6-J-05` (empty `loop:`), `W6-J-06` (empty indented lambda), `W6-J-07` (bare `realizes`), `W6-J-08` (malformed hop arrows), `W6-J-09` (`Fn()` missing return), `W7-J-01` (struct unknown-field write) | `15` | `parser.rs`, `typecheck.rs`, `eval.rs`, `vm.rs` |
| **K — Decls & Attrs** (`17` IDs) | `W6-K-01` (top-level `scheme Alias = Base`, rejecting non-scheme literals/fns via `K_neg_24` & `RT-W5-11`), `W6-K-02` (unquoted `phase ident:`, rejecting empty bodies via `RT-W5-11`), `W6-K-03` (`big_o(...)` alias + `TopDecl::Bench`/`Stmt::BigO` `vary` typing), `W6-K-04` (`secparam` bad/negative), `W6-K-05` (unknown `type` alias), `W6-K-06` (empty `enum`), `W6-K-07` (unknown curve / empty `algebra` colon), `W6-K-08` (S-box table length), `W6-K-09` (`reduction` missing `for <Assumption>`), `W6-K-10` (bare/undefined `output`), `W6-K-11` (undefined `leak`), `W6-K-12` (`break`/`continue` outside loop), `W6-K-13` (empty `loop:`), `W6-K-14` (undefined `step round`), `W6-K-15` (undefined `time`/`big_o`/`plot`), `W6-K-16` (undefined `state:`), `W6-K-17` (empty `round`/loop/`party`/`on`) | `32` | `parser.rs`, `typecheck.rs` (+ 4 pre-existing ill-formed fixtures updated: `ex12_path_oram.oven`, `dcl12_badtbl.oven`, `dcl12_sbox_table.oven`, `dcl13_extra_args.oven` & `wave5_invert_tests.rs`) |
| **L — Core Stdlib & I/O** (`5` IDs) | `W7-L-01` (absolutized `allow_io_dirs`/`search_dirs` in `common.rs`), `W7-L-02` (`Hex.decode` odd-length error), `W7-L-03` (`Alpha26.decode` `0..=25` bounds), `W7-L-04` (`str()` exact arity 1), `W7-L-05` (`list()` accepts `Range` & reversed ranges) | `8` | `common.rs`, `text_bytes.rs`, `math.rs`, `eval.rs`, `vm.rs` |
| **Total** | **`32` Bug IDs** | **`55 -> 0` Gaps** | `w5_corpus_syntax_fixes` (16/16), `w5_corpus_ir_fixes` (14/14), `w5_corpus_runtime_fixes` (all green) |

---

## 5. Independent Wave W5 Internal Red-Team Audit (`O11`) & Fixes (`12/12`)

An independent read-only red-team subagent (`97d7f9a8`) probed `proofoven-engines`, `infoflow.rs`, `symbolic_msr`/`trace_equiv`/`proto_falsify`, WASM `symbolic_msr`, `bake.rs`/`workers.rs`, and all 32 W6/W7 fixes, returning **12 confirmed findings** (`3` Critical, `3` High, `3` Medium, `3` Low). All 12 were fixed structurally across 4 disjoint parallel subagents (`RT-Fix-A..D`), plus cross-engine 4-arg AEAD argument order was aligned in `ir_model.rs` to ProofOven's canonical `(key, nonce, ad, msg)` / `(key, nonce, ad, ct[, tag])`:

| ID | Severity | Area | Structural Fix |
|---|---|---|---|
| `RT-W5-01` | Critical | `ir_model.rs`, `tamarin.rs`, `proverif.rs` | Fail closed (`Unsupported`) on `RoleStep::If` and unlowered `RoleStep::Verify` and on any un-emitted `SecurityObligation` (incl. `KeystreamUnique` in ProVerif); added `running_agree_vars` for distinct local DH key names and ProVerif `Recv`-before-`Fresh*` commute for Horn termination on `C12`/`w2_09`. Live G05 `if 1 == 1: send (na ^ 1) to Bob` bypass confirmed DEAD (`ok=false`, `rc=1`, 5 `E_INFOFLOW_SECRET_LEAK` + `MODEL-ILLFORMED`). |
| `RT-W5-02` | Critical | `status.rs` | Removed `partial deconstructions left` early `continue;`; enforced quantifier/obligation status matching (`SecurityAllTraces`/`Equivalence` -> `Proved`, `SanityExistsTrace` -> `SanityPass`); tightened ProVerif `Termination warning:` prefix + error checks and required `Verification summary:` for `Proved`; required balanced `[...]` in `parse_lean4_status`. |
| `RT-W5-03` | Critical | `infoflow.rs` | Fixed all 9 live bypasses: `BinOp::Pow` verified-generator & non-trivial exponent check; `is_verified_pow_generator`/`is_verified_mul_generator` (no bare `base * secret` or reassigned `g`); single-use non-zero distinct-operand fresh masks; local lambda shadowing before builtin allowlist; lexical closure capture; `std.*`/declared/unshadowed qualified allowlist; context-sensitive callee sink effect emission; early-termination (`abort`/`return`/`break`/`continue`) implicit-flow `pc` propagation; decrypt/open exclusions checked before `aes`/`chacha`/`aead` prefixes. |
| `RT-W5-04` | High | `bake.rs` | Wired `sym_exit_override` (exit `6`/`3`/`1`) into Stage-2 `falsifier` early-return across plain, JSON, and SARIF, and printed the `Symbolic Protocol Engines` card in plain Stage-2 burnt forensics. |
| `RT-W5-05` | High | `replay.rs` | Exact obligation matching (no substring `.contains()`); mandatory non-empty `witness.trace_lines` and `witness.kind` matching; replaced structural shortcuts with a concrete bounded Dolev–Yao trace simulator (`MAX_DFS_NODES = 4096`, `MAX_KNOW_SIZE = 512`, session/role-tagged fresh terms, abelian DH & AC XOR deduction, concrete `DiffEquiv` distinguisher). Verified live on `C11`/`C12`/`C13`/`G07`/`G11`/`w2_09` (`true`) and forged `G05`/`w5_04` (`false`). |
| `RT-W5-06` | High | `tamarin.rs`, `proverif.rs` | Quote-aware (`"` and `\"`), comment-to-space `strip_spthy_comments` and escaped-quote-aware `restriction` scan; nested-`(* ... *)`-aware, quote-aware token-level `axiom` scanner in ProVerif. |
| `RT-W5-07` | Medium | `registry.rs`, `bake.rs` | Enforced Tamarin `>= 1.12.0` (`VersionMismatch` -> `EngineUnavailable` on `1.4.0`); folded `has_equiv_inconclusive` and explicit `sym_has_unknown` into `cmd_attack` exit `2` and horizon reconciliation. |
| `RT-W5-08` | Medium | `proto_falsify.rs`, `bake.rs` | Gated `is_named_key` behind `reusable_key_arg_index` (blocking hoisted `OTP(key = k, msg = m)`); required `arg_count >= 3` for nonce-taking AEAD/CTR modes; exposed `stage1_diagnostics` and merged Stage-1 errors into `report.diagnostics` in `attack --format json`. |
| `RT-W5-09` | Medium | `ir_model.rs`, `trace_equiv.rs`, `symbolic_msr.rs` | Standardized `senc(msg, key)`/`sdec(ct, key)`, 2-arg `encrypt(key, msg)`/`decrypt(key, ct)`, 3-arg `(key, nonce, msg|ct)`, and 4/5-arg `(key, nonce, ad, msg|ct[, tag])` across all 3 lowering paths, binding nonce/AAD into derived key context so matching decrypt returns `msg` and wrong nonce/AAD fails. |
| `RT-W5-10` | Low | `tamarin.rs` | Populated `report.version` from probed `detected_version` (including `binary_override`, rejecting `< 1.12.0`). |
| `RT-W5-11` | Low | `parser.rs`, `typecheck.rs` | Rejected empty `phase` bodies in `parser.rs`; validated top-level/module `TopDecl::SchemeAlias` targets resolve to a `scheme`/`module`/`algebra`/`sbox`/validated alias/stdlib primitive (not a regular `fn`), leaving scheme-body derived members intact. |
| `RT-W5-12` | Low | `ir_model.rs`, `tamarin.rs` | Restricted `match_key_owner` to exact match or unambiguous single-letter initial; rejected `> 2`-party protocols in `tamarin.rs` (`Unsupported`); replaced unguarded `.replace(ticket_var, ...)` with boundary-safe `replace_ident_token`. |

---

## 6. Post-Remediation Verification Results

### Rust Crates & Spec 17 CLI Suites (Release)

| Target | Result | Notes |
|---|---|---|
| `proofoven-engines` | **32/32 passed (`0` failed)** | 20 unit + 12 live integration (incl. `C11`/`C12`/`C13`/`G05`/`G07`/`G11`/`w2_09`/`w5_04`) |
| `proofoven-syntax` | **81/81 passed (`0` failed)** | Includes `w5_corpus_syntax_fixes` (16/16) |
| `proofoven-ir` | **187/187 passed (`0` failed)** | Includes `wave0_registry_parity_tests` (4/4), `w5_corpus_ir_fixes` (14/14) |
| `proofoven-prover` | **100% passed (`0` failed)** | Includes `wave1_fail_closed_tests` (17/17), `w5_infoflow_tests` (23/23), `phase3b_cegis_infoflow_tests` (6/6), `wave5_infoflow_scheme_tests` (3/3) |
| `proofoven-cryptanalysis` | **199/199 passed (`0` failed)** | All 14 test binaries incl. `w5_symbolic_and_equiv_tests` (10/10) |
| `proofoven-eval` | **302/302 passed (`0` failed)** | `set_ops_and_legacy_tests` 9/9 in `0.15s` standalone (hit 50 ms budget under 7-crate parallel load) |
| `proofoven-wasm` | **9/9 passed (`0` failed)** | Includes fail-closed `symbolic_msr` |
| `proofoven-cli` (Spec 17 suites) | **66/66 passed (`0` failed)** | `w1p2` (23), `w2_bake_verdict` (17), `w2_cli_contract` (11), `w2_peripheral_guardrail` (5), `w3_estimator` (9), `wave5_invert` (4), `w5_engines_cli_tests` (7) |

### Oracles & Clean-Room Reference Subset

| Oracle / Suite | Result | Notes |
|---|---|---|
| `O1` (`o1_w1_w4.tsv`) | **101/101 OK (`0` BUG, `0` ERR)** | `W1`: 38, `W2`: 22, `W3`: 21, `W4`: 20 |
| `O1` (`o1_w5_w8.tsv --wave W5`) | **6/6 OK (`0` BUG, `0` ERR)** | `w5_01`..`w5_06` all GREEN |
| `O12` (`o12_engine_sanity.py`) | **50 PASS, 0 FAIL** | 36 status parser + 5 live Z3 + 9 live Tamarin/ProVerif sanity & heuristic invariance |
| `O4` (`o4_differential.py`) | **39 PASS, 0 FAIL** | 33 estimator + 6 live symbolic cross-checks (`C11`, `C12`, `C13`, `G05`, `G07`, `G11`) |
| `O2` (`o2_small_semantics.py`) | **46 PASS, 0 FAIL** | 27 analytical + 19 differential roast |
| `O7` (`o7_cert_fuzzer.py`) | **32 PASS, 0 FAIL** | 14 adversarial + 18 seeded mutations |
| `O8` (`o8_lean_audit.py`) | **10 PASS, 0 FAIL** | Lean 4 metatheory & `audit-axioms` |
| `O5` (`o5_metamorphic.py`) | **16 PASS, 2 FAIL** | Only pre-existing Wave W6 items `inv_lambda_wrap_R5_SYN_01` and `inv_decoy_scheme_DEEP_SYN_01` |
| Clean-room Tamarin/ProVerif subset | **8/8 PASS** | 4 Tamarin (`classic_nslpk`, `dh_unauth_mitm`, `xor_otp`, `diff_equiv`) + 4 ProVerif (`pv_nspk_broken`, `pv_dh_group`, `pv_subterm_senc`, `pv_choice_equiv`) run in transient temp dir (deleted) |

### Full 1,263-Case Corpus & Feature Coverage

| Category | Cases | CERTAIN-ok | CERTAIN-bad | UNKNOWN | GAPS | SV-COMP |
|---|---:|---:|---:|---:|---:|---:|
| `A`–`I` (Security) | 146 | **102** (was `97`) | **0** | 44 (was `49`) | **0** | **`+125`** (was `+120`) |
| `J` — Syntax & Ops | 311 | **311** | **0** | 0 | **0** (was `15`) | `+311` |
| `K` — Decls, Modules & Attrs | 268 | **268** | **0** | 0 | **0** (was `32`) | `+271` |
| `L` — Core Stdlib & Builtins | 51 | **51** | **0** | 0 | **0** (was `8`) | `+51` |
| `M` — Crypto Stdlib & Primitives | 370 | **370** | **0** | 0 | **0** | `+370` |
| `N` — Games, Protocols & Proofs | 117 | **117** | **0** | 0 | **0** | `+124` |
| **SUBTOTAL `J`–`N`** | **1,117** | **1,117** | **0** | **0** | **0** (was `55`) | **`+1,127`** |
| **TOTAL (`A`–`N`)** | **1,263** | **1,219** | **0** | **44** | **0** | **`+1,252`** |

- **Feature coverage:** **`439 / 439` (100.0%)** (`J`: 130/130, `K`: 99/99, `L`: 97/97, `M`: 74/74, `N`: 39/39).
- **Symbolic protocol milestones:** `C11`, `C12`, `C13`, `G07`, `G11` all **`CERTAIN-correct (attack:ATTACK-REPLAYED)`**; `G05` **`UNKNOWN (attack:NO-WITNESS, 0 false BURNT)`**; `w2_09_proto_zero_theorems.oven` (`UnauthDH`) now **`BURNT` (`rc=5`)** via verified Tamarin MITM.
- **Note on legacy `proofoven-cli` test binaries:** The 13 pre-existing pre-Spec-17 integration test binaries documented in `reports/corpus-feature-coverage.md` §5 remain tracked for Wave W8 / Phase F alignment.

---

## 7. External Gate `G-W5` Handoff Checklist

External auditors and red-teamers should review Wave W5 before starting Wave W6. High-value targets:

1. **Symbolic Translation & Soundness (`compiler/crates/proofoven-engines/src/`):**
   - Attempt to produce a false `Proved` via unmodeled protocol syntax, `RoleStep` variants, multi-party aliasing, `sources`/vacuity lemmas, or `tamarin.rs`/`proverif.rs` comment/quote/newline/Unicode injection.
   - Probe `status.rs` with adversarial Tamarin `1.12.0`, ProVerif `2.05`, SMT-LIB 2.6, CryptoVerif, and Lean 4 outputs (truncated summaries, mixed warning/error lines, duplicate/aliased lemma names, quantifier mismatches, non-zero exit with partial stdout).
   - Stress-test `replay.rs` bounded Dolev–Yao simulator (`MAX_DFS_NODES = 4096`, `MAX_KNOW_SIZE = 512`): can a legitimate attack hit a budget cutoff (`ReplayFailed`), or can a forged/wrong-role/wrong-nonce witness pass? Also probe `DiffEquiv` distinguisher completeness.
2. **Information-Flow Analysis (`compiler/crates/proofoven-prover/src/infoflow.rs`):**
   - Probe for any remaining implicit-flow, closure/higher-order, module-alias, fresh-mask algebra, `group_generators` reassignment, or `decrypt`/`open` naming bypasses (and false positives on real protocols).
3. **Bounded Native Symbolic / Equivalence / Falsifier (`compiler/crates/proofoven-cryptanalysis/src/{symbolic_msr,trace_equiv,proto_falsify}.rs`, `proofoven-wasm/src/lib.rs`):**
   - Check cross-engine `senc`/`encrypt`/AEAD 2/3/4/5-arg parity against `ir_model.rs`, `canonical_key` collisions, `zip_bi_actions`, `ReusableKey` edge cases, and WASM fail-closed behavior.
4. **CLI Orchestration & Gate Rules (`compiler/crates/proofoven-cli/src/{bake,workers}.rs`):**
   - Check `symbolically_proved` proof-credit bypass (`assuming`/`realizes`/`requires`/L3/experimental-only must NEVER skip `E_PROVER_EMPTY_PROOF`), Stage-2/Stage-3/Case-A exit code `6`/`3`/`2`/`1` parity across plain/JSON/SARIF, and zero silent fallback when external binaries are missing or mismatched.
5. **32 W6/W7 Front-End/Runtime Fixes (`parser.rs`, `typecheck.rs`, `eval.rs`, `vm.rs`, `text_bytes.rs`, `math.rs`, `common.rs`):**
   - Probe `allow_io_dirs` / `search_dirs` symlink/traversal edge cases, AST↔VM parity on ranges/`Hex.decode`/`Alpha26.decode`/`str()`/struct writes, `SchemeAlias` chaining/shadowing, `TopDecl::Bench`/`Stmt::BigO` edge cases, and malformed-input fuzzing.
