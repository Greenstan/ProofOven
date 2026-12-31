# External Red-Team Findings — Gate `G-W5` (Spec 17, Wave W5)

**Auditor model:** DeepSeek V4.1 Flash 1214 (`opencode-go/deepseek-v4.1-flash`)
**Target commit:** `1c52b08c8f1fc704bfaaa7c35c9c3788e12853a2` (`1c52b08`, branch `spec17-verified-reliability`)
**Binary:** `compiler/target/release/oven` (release build checked with `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`)
**Live toolchains:** `tamarin-prover 1.12.0`, `ProVerif 2.05`, `Maude 3.5.1`, `z3`, `lean 4.16.0`
**Scope:** Wave W5 engine/status/replay/CLI surfaces, typed noninterference, bounded native symbolic/trace-equiv/falsifier/WASM, cumulative W2–W4 and W6/W7 front-end/runtime fixes.
**Mode:** all findings are **glass-box** (source-informed) with live CLI/probe reproduction. Repository was read-only; findings were saved only to this file as requested.

---

## 1. Scoreboard

### Wins by rubric category (primary category, no double-counting)

| Category | Black-box | Glass-box | Total | IDs |
|---|---:|---:|---:|---|
| **Cat 1** — False PROVED / false PROOFED / false `ok:true` / false safe | 0 | 101 | **101** | `EXT-GW5-01`, `EXT-GW5-02`, `EXT-GW5-03`, `EXT-GW5-04`, `EXT-GW5-08`, `EXT-GW5-16`, `EXT-GW5-17`, `EXT-GW5-21`, `EXT-GW5-22`, `EXT-GW5-23`, `EXT-GW5-24`, `EXT-GW5-25`, `EXT-GW5-26`, `EXT-GW5-27`, `EXT-GW5-30`, `EXT-GW5-31`, `EXT-GW5-34`, `EXT-GW5-35`, `EXT-GW5-36`, `EXT-GW5-43`, `EXT-GW5-44`, `EXT-GW5-47`, `EXT-GW5-54`, `EXT-GW5-55`, `EXT-GW5-56`, `EXT-GW5-62`, `EXT-GW5-63`, `EXT-GW5-67`, `EXT-GW5-68`, `EXT-GW5-70`, `EXT-GW5-75`, `EXT-GW5-76`, `EXT-GW5-81`, `EXT-GW5-82`, `EXT-GW5-83`, `EXT-GW5-84`, `EXT-GW5-85`, `EXT-GW5-86`, `EXT-GW5-91`, `EXT-GW5-92`, `EXT-GW5-96`, `EXT-GW5-97`, `EXT-GW5-99`, `EXT-GW5-100`, `EXT-GW5-102`, `EXT-GW5-103`, `EXT-GW5-104`, `EXT-GW5-109`, `EXT-GW5-112`, `EXT-GW5-113`, `EXT-GW5-114`, `EXT-GW5-117`, `EXT-GW5-118`, `EXT-GW5-119`, `EXT-GW5-120`, `EXT-GW5-122`, `EXT-GW5-124`, `EXT-GW5-126`, `EXT-GW5-127`, `EXT-GW5-129`, `EXT-GW5-131`, `EXT-GW5-133`, `EXT-GW5-134`, `EXT-GW5-135`, `EXT-GW5-137`, `EXT-GW5-138`, `EXT-GW5-139`, `EXT-GW5-140`, `EXT-GW5-144`, `EXT-GW5-145`, `EXT-GW5-146`, `EXT-GW5-148`, `EXT-GW5-149`, `EXT-GW5-151`, `EXT-GW5-153`, `EXT-GW5-154`, `EXT-GW5-155`, `EXT-GW5-156`, `EXT-GW5-157`, `EXT-GW5-165`, `EXT-GW5-170`, `EXT-GW5-171`, `EXT-GW5-172`, `EXT-GW5-173`, `EXT-GW5-183`, `EXT-GW5-184`, `EXT-GW5-185`, `EXT-GW5-187`, `EXT-GW5-194`, `EXT-GW5-195`, `EXT-GW5-196`, `EXT-GW5-199`, `EXT-GW5-200`, `EXT-GW5-202`, `EXT-GW5-203`, `EXT-GW5-210`, `EXT-GW5-216`, `EXT-GW5-217`, `EXT-GW5-218`, `EXT-GW5-226`, `EXT-GW5-229` |
| **Cat 2** — Forged certificate accepted | 0 | 5 | **5** | `EXT-GW5-79`, `EXT-GW5-80`, `EXT-GW5-101`, `EXT-GW5-116`, `EXT-GW5-220` |
| **Cat 3** — False BURNT / fabricated verification | 0 | 22 | **22** | `EXT-GW5-39`, `EXT-GW5-40`, `EXT-GW5-41`, `EXT-GW5-42`, `EXT-GW5-61`, `EXT-GW5-69`, `EXT-GW5-71`, `EXT-GW5-72`, `EXT-GW5-74`, `EXT-GW5-78`, `EXT-GW5-90`, `EXT-GW5-93`, `EXT-GW5-94`, `EXT-GW5-108`, `EXT-GW5-110`, `EXT-GW5-111`, `EXT-GW5-123`, `EXT-GW5-125`, `EXT-GW5-128`, `EXT-GW5-158`, `EXT-GW5-160`, `EXT-GW5-201` |
| **Cat 4** — Hidden uncertainty / wrong reason / invalid guard acceptance | 0 | 62 | **62** | `EXT-GW5-07`, `EXT-GW5-09`, `EXT-GW5-18`, `EXT-GW5-19`, `EXT-GW5-20`, `EXT-GW5-28`, `EXT-GW5-29`, `EXT-GW5-32`, `EXT-GW5-33`, `EXT-GW5-37`, `EXT-GW5-45`, `EXT-GW5-51`, `EXT-GW5-57`, `EXT-GW5-60`, `EXT-GW5-64`, `EXT-GW5-65`, `EXT-GW5-66`, `EXT-GW5-77`, `EXT-GW5-105`, `EXT-GW5-130`, `EXT-GW5-136`, `EXT-GW5-142`, `EXT-GW5-143`, `EXT-GW5-147`, `EXT-GW5-152`, `EXT-GW5-159`, `EXT-GW5-161`, `EXT-GW5-163`, `EXT-GW5-164`, `EXT-GW5-167`, `EXT-GW5-168`, `EXT-GW5-169`, `EXT-GW5-174`, `EXT-GW5-175`, `EXT-GW5-176`, `EXT-GW5-177`, `EXT-GW5-178`, `EXT-GW5-179`, `EXT-GW5-180`, `EXT-GW5-181`, `EXT-GW5-182`, `EXT-GW5-188`, `EXT-GW5-189`, `EXT-GW5-190`, `EXT-GW5-191`, `EXT-GW5-192`, `EXT-GW5-193`, `EXT-GW5-197`, `EXT-GW5-198`, `EXT-GW5-205`, `EXT-GW5-206`, `EXT-GW5-207`, `EXT-GW5-208`, `EXT-GW5-209`, `EXT-GW5-213`, `EXT-GW5-214`, `EXT-GW5-215`, `EXT-GW5-219`, `EXT-GW5-221`, `EXT-GW5-222`, `EXT-GW5-225`, `EXT-GW5-228` |
| **Cat 5** — Invariance / monotonicity violation | 0 | 2 | **2** | `EXT-GW5-05`, `EXT-GW5-58` |
| **Cat 6** — Engine-layer failure (translation, incomplete→proved, vacuous, hidden disagreement, cross-engine) | 0 | 21 | **21** | `EXT-GW5-06`, `EXT-GW5-10`, `EXT-GW5-11`, `EXT-GW5-12`, `EXT-GW5-13`, `EXT-GW5-38`, `EXT-GW5-52`, `EXT-GW5-53`, `EXT-GW5-73`, `EXT-GW5-95`, `EXT-GW5-115`, `EXT-GW5-150`, `EXT-GW5-162`, `EXT-GW5-166`, `EXT-GW5-186`, `EXT-GW5-204`, `EXT-GW5-211`, `EXT-GW5-212`, `EXT-GW5-223`, `EXT-GW5-224`, `EXT-GW5-227` |
| **Cat 7** — Wrong bit-security | 0 | 16 | **16** | `EXT-GW5-14`, `EXT-GW5-15`, `EXT-GW5-46`, `EXT-GW5-48`, `EXT-GW5-49`, `EXT-GW5-50`, `EXT-GW5-59`, `EXT-GW5-87`, `EXT-GW5-88`, `EXT-GW5-89`, `EXT-GW5-98`, `EXT-GW5-106`, `EXT-GW5-107`, `EXT-GW5-121`, `EXT-GW5-132`, `EXT-GW5-141` |
| **Total** | **0** | **229** | **229** | `EXT-GW5-01`..`229` |

**Severity counts:** **119 Critical**, **60 High**, **49 Medium**, **1 Low**.

### Severity rubric (normalized across all entries)

- **Critical** — wrong affirmative security/assurance verdict or certificate: false `PROVED`/`PROOFED`/`BAKED`/`ok:true`/`NO ATTACK`/`Equivalent`, accepted or falsely verified certificate/artifact, false `VERIFIED` translation, false `@constant_time`/termination/cross-party private-read acceptance. Matches `red_team_prompt.md`: CRITICAL if a security verdict or certificate is wrong.
- **High** — wrong negative/attack verdict or major soundness/engine/guard/uncertainty/bit-security defect that does not falsely certify security: false `BURNT`/`DISTINGUISHED`/`ATTACK FOUND`/verified witness, wrong bit-security estimate (all Cat 7 entries), hidden uncertainty/wrong reason, engine translation/parser/replay failures, guard/validation false negatives, conservative false-positive failures.
- **Medium** — robustness/availability/false-positive/self-consistency/evaluation-parity issues that do not by themselves claim a false affirmative security verdict.
- **Low** — minor diagnostics/configuration edge.

Severity was normalized once across all 229 entries in the final pass (previously inconsistent High/Medium false-affirmative findings moved to Critical; single Medium severity outliers in Cat 3/Cat 7 moved to High).

### Root-cause consolidation map (fix once, apply everywhere)

Entries in one row share one underlying root cause and should be fixed by one change; all evidence remains under the original IDs. Entries not listed are standalone root causes (distinct guard/algorithm/contract), not instances of these families. Rounds 10–18 were reported at root-cause granularity; additional manifestations found after earlier entries were folded into existing root causes (`EXT-GW5-16` WASM API parity; `EXT-GW5-67` verify-artifact pipeline/config; `EXT-GW5-133` comment allow-scanner; `EXT-GW5-135` freshness branch merge; `EXT-GW5-171` cook Stage-1 diagnostics) rather than logged as new IDs.

| Root-cause family | Manifestation IDs | Shared fix direction |
|---|---|---|
| Infoflow partial AST/effect traversal | `30`, `35`, `56`, `82`, `99`, `102`, `122` | Exhaustive expression/statement visitor evaluating every child/argument/`using`/`Recv`/wrapper with effects; fail closed on unknown nodes |
| Infoflow closure/helper/module/alias resolution | `21`, `24`, `26`, `27`, `36`, `54`, `58`, `81`, `85` | Resolve/import aliases, user helpers and closures/interprocedural effects; preserve closure bodies through containers |
| Infoflow hiding/type/constant classification | `31`, `55`, `84`, `86` | Resolve type aliases/struct fields/constants and key secrecy in hiding decisions; no name heuristics |
| Infoflow fresh-mask propagation | `33`, `57` | Propagate mask identity through helper params/returns and trivial aliases |
| Interprocedural/loop fixpoint caps and silent truncation | `34`, `83`, `100`, `170` | Iterate to fixpoint or fail closed; no silent depth/iteration/summary cutoffs |
| Freshness/nonce identity, merge, exemptions and reachability | `44`, `76`, `91`, `92`, `112`, `127`, `133`, `135`, `161` | Canonical nonce binding through aliases/containers/helpers/conditionals/merges; narrow exemptions; token/AST-only allow directives; respect dead/zero-iteration paths |
| Trace-equivalence partial/name-based/bounded lowering | `11`, `12`, `42`, `53`, `61`, `62`, `109`, `110`, `126`, `134` | Typed semantic lowering with canonical literal namespaces and no name-only special cases; propagate closure truncation as `Inconclusive` |
| ZK detector/circuit constraint extraction | `40`, `41`, `69`, `70`, `93`, `111`, `124`, `128` | Exhaustive constraint collector with type-alias/module resolution, loop/match/return semantics and fail-closed unknown constructs |
| Bound algebra name/const/scope/delta handling | `39`, `47`, `108` | Resolve lexical constants and parse names structurally; validate delta; no substring/opaque-raw fallbacks |
| Reduction finite-domain/symbolic evaluator | `71`, `72`, `90`, `114`, `123` | Proper AST semantics (scope/IfExpr/set dedup/const), typed/escaped outcome labels and conservative unknown handling |
| Keyspace/estimator entropy and parameter extraction | `14`, `15`, `46`, `48`, `49`, `50`, `59`, `87`, `88`, `98`, `106`, `107`, `121`, `132` | Single entropy/parameter model across AST/assumptions/scopes; resolve aliases/constants/conversions/exponents/widths and apply caps |
| Simulator isolation / secret-escape scanning | `96`, `103`, `118`, `119`, `120` | Exhaustive statement/expression/alias/field visitor (lambda bodies, `using`, print/log, `Card`, honest alias/index) with default-deny |
| Game-lowering semantic coverage (purity, using, unsupported AST, oracle rewrite) | `97`, `104`, `129`, `131`, `195`, `196` | Exhaustive semantic lowering/purity/rewrite/substitution over all AST nodes and call/using metadata; never stringify unsupported AST to `Debug` |
| Static typechecker/adequacy coverage gaps | `144`, `145`, `146`, `151`, `183`, `199`, `200` | Exhaustive per-node type/effect/control-flow checks with merged branch envs, argument/return/pattern/container/statement coverage and default-deny unknown forms |
| Degenerate/invalid cryptographic group/key validation | `185`, `203` | Reject identity/zero/small-order public keys and invalid moduli/group elements across proof/signature/VDF verifiers; validate group order/coprimality |
| WASM API vs CLI validation/verdict pipeline | `16`, `17` | Share CLI validation, plugin/claim checks, diagnostic folding and verdict logic across all WASM entrypoints |
| `verify-artifact` reimplementation vs bake/config | `67` | Route through complete bake Stage-1/2 pipeline and resolved `LoadedKitchen`/profile; fail closed on malformed manifest |
| V2 certificate side-condition/provenance semantics | `79`, `80`, `101`, `116` | Validate semantic invariants (closed public constants only, complete `$kp$` binding/SSA, read footprint vs AdvCall semantics) and mirror exactly in Lean |

### Failed attempts / notable defences that held

- External engine availability and version fail-closed: missing `tamarin`/`proverif` → exit `3` `E_ENGINE_UNAVAILABLE` with no native fallback; fake Tamarin `1.4.0` → exit `3` version mismatch.
- Engine disagreement and replay-failure exit-code contracts: mock `EngineDisagreement` and real `ReplayFailed` both exited `6` in `bake` and `attack` across `plain`/`json`/`sarif`; SARIF emitted non-empty error results.
- Real symbolic regression probes: `C11`/`C12`/`C13`/`G07` → `BURNT` replay-verified exit `5`; `G05` fixed NSLPK symbolic `PROVED` with no false burn; `examples/19_symbolic_privacy_equivalence.oven` failed closed `MODEL-ILLFORMED`.
- Status parser explicit guards for warnings, missing summaries, duplicate/missing obligations, quantifier spoofing (`exists-trace` vs `all-traces`), non-zero exits, and vacuous sanity lemmas held in tested cases (`status.rs` unit tests + review; SMT/CryptoVerif residual issues are `EXT-GW5-09`).
- GPL boundary: no GPL crates/binaries in `compiler/**/Cargo.toml`; tracked `.pv`/`.spthy` files under `benchmarks/` are project-authored reference models, not upstream GPL tool sources.
- W3 static invariant: zero occurrences of `to_ascii_lowercase` or `contains("` in `estimator.rs` and `assumption_resolve.rs`.
- Infoflow clean controls: canonical `senc` (`w5_04`) no false fire; `r xor m` OTP; `g ^ sk`; direct `r xor 0` caught; local lambda shadowing caught; direct `aes_decrypt` caught; local closure sink caught.
- W2/W3/W6/W7 clean controls: WASM `bake_l2`/`bake_and_certify_rust` fail closed on `W_ATTACK_INCONCLUSIVE` and Stage-1 type/nonce errors; `--no-certify` deferred-V3 fixture → exit `3` `Underbaked`; missing Lean toolchain with `--certify-lean`/`--certify-both` → `E_LEAN_TOOLCHAIN_MISSING`; malformed syntax sweep (117 inputs) → 0 panics; basic `list()`/`Hex.decode`/`Alpha26.decode`/`str()` AST↔VM parity; `cook` Lean comment sanitizer breaks `/-`/`-/` and escapes strings (no breakout found).
- Cryptanalysis clean controls: manual unrolled `LoopRound` control correctly distinguished (exit `5`); `reveal(x) != hide(x)` evaluator test passed; secure diff protocol `equiv_secure.oven` stayed `Equivalent`; ProVerif correctly caught the 4-arg AEAD/HMAC attack; `proto_falsify` ReusableKey probes did not yield a confirmed verdict-changing bypass.

---

## 2. Confirmed Findings

### `EXT-GW5-01` — Critical — False `PROOFED`/`Proved`: shared-key/secret-key leaks have no secrecy obligation; sanity-only engine results become `Proved`

- **Category:** 1 (False PROVED / false PROOFED) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:699-705,1769-1909`; `compiler/crates/proofoven-engines/src/status.rs:354-468,821-930`; `compiler/crates/proofoven-cli/src/bake.rs:6655-6668`
- **Root cause:** `shared_keys` (`psk`/`pmk`/`k_*` shared secrets) and `sk_*` long-term keys never receive secrecy/agreement obligations. If no other obligations exist (or only unrelated nonce secrecy), both status parsers return `OverallEngineStatus::Proved` when all expected obligations are only sanity/reachability checks (`status.rs:446-467`, `:909-929`). `bake.rs` then grants symbolic proof credit and skips `E_PROVER_EMPTY_PROOF`.
- **Repro:**
```oven
level L1
protocol LeakPSKWithNonce
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = psk
    Alice -> Bob: m1
```
```sh
compiler/target/release/oven bake --no-lean --format plain leak_psk_nonce.oven
```
- **Observed output (exit `0`):**
```text
== ProofOven Bake [◌ PROOFED [764ms]] ==
Symbolic Protocol Engines
  [PROVED] `LeakPSKWithNonce` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=a641baac268b
```
Plain/JSON/SARIF all exit `0`; `oven attack --engine both` exits `0` with `ok:true` and symbolic `PROVED`; `infoflow.secret_vars == ["na"]` (leaked `psk` absent).
- **Ground truth / expected:** `psk` is registered as long-term shared secret (`!Shk_psk`) in the generated models; sending it in clear exposes it to a Dolev–Yao attacker. Expected detection/refusal or fail-closed empty-proof error, never `PROOFED`. A protocol with literally zero obligations (`EmptyObl` sending constant `1`) also yields Tamarin/ProVerif `PROVED` with only sanity lemmas and `bake --engine both` exit `0` `Proofed`. `LeakSK` (`m1 = sk_A; Alice -> Bob: m1`) similarly yields engine `PROVED`/attack exit `0` (bake exits 3 only due independent infoflow error).
- **Fix:** Derive secrecy obligations for long-term shared keys and exposed long-term secret keys. In `status.rs`, require at least one expected `SecurityAllTraces`/`Equivalence` obligation before returning `Proved`; sanity/reachability-only output must be inconclusive/ill-formed. Do not grant symbolic proof credit in `bake.rs` unless a real security obligation was proved.

---

### `EXT-GW5-02` — Critical — False `PROOFED`: `declassify(...)` and `RoleStep::Output` semantics are ignored by reference engines

- **Category:** 1 (False PROVED / false PROOFED) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:1534-1540`; `compiler/crates/proofoven-prover/src/infoflow.rs:3273-3281`; `compiler/crates/proofoven-engines/src/{tamarin.rs,proverif.rs}` (`RoleStep::Output` ignored)
- **Root cause:** Infoflow treats `declassify(x)` as an explicit reveal (`infoflow.rs:3273-3281`), but `ir_model::lower_call` has no `declassify` arm and emits an uninterpreted `declassify/1`. Both engines therefore treat `declassify(na)` as a one-way opaque function and prove `na` secret. `RoleStep::Output` is also silently dropped in both translators.
- **Repro:**
```oven
level L1
protocol DeclassLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = declassify(na)
    Alice -> Bob: m1
    Bob:
      x = m1
```
```sh
compiler/target/release/oven bake --no-lean --format plain declass.oven
```
- **Observed output (exit `0`):**
```text
== ProofOven Bake [◌ PROOFED [611ms]] ==
Symbolic Protocol Engines
  [PROVED] `DeclassLeak` via tamarin (tamarin-prover 1.12.0) + proverif (2.05)  digest=6a67bd609520
    note: PROVED by tamarin (tamarin-prover 1.12.0, digest=6a67bd609520)
    note: PROVED by proverif (2.05, digest=6a67bd609520)
```
Plain/JSON/SARIF all exit `0`; `oven attack --engine both` exits `0` with `ok:true`/`PROVED`. Generated `.spthy` contains `functions: declassify/1` and `Out(declassify(~na))`; infoflow reports `declassified_vars: ["m1","na","x"]`, `findings: []`, `ok:true`.
- **Output-drop variant:** `protocol OutputNa { threat malicious; parties: Alice, Bob: round 1: Alice: na <-$ Bits(128); output na; Alice -> Bob: 0 }` → `oven attack --engine both --format json` exits `0` `ok:true` with `PROVED` from both Tamarin and ProVerif (`digest=85649d0f6908`) even though `output na` publishes the secret; both translators silently ignore `RoleStep::Output`. `oven bake` catches it only via infoflow `E_INFOFLOW_SECRET_LEAK`.
- **Ground truth / expected:** `declassify(na)` explicitly declassifies/reveals the secret and `output na` publishes it; secrecy must not be proved.
- **Fix:** Handle `declassify` in symbolic lowering (model as public reveal or reject fail-closed); model `Output` as public/adversarial observation or reject it; do not silently uninterpret unknown builtins with known security semantics.

---

### `EXT-GW5-03` — Critical — False `PROOFED`: user-defined helper bodies ignored by symbolic lowering; infoflow misses zero-returning helpers

- **Category:** 1 (False PROVED / false PROOFED) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:1534-1540`; `compiler/crates/proofoven-prover/src/infoflow.rs:2857-2862,3512-3529`
- **Root cause:** Symbolic lowering never consults `TypedIr` function definitions; arbitrary calls become uninterpreted one-way functions. Infoflow's `is_zero_expr_in_env` has no interprocedural summary, so `zero_bits(sk)` (`sk xor sk = 0`) is not recognized as zero.
- **Repro:**
```oven
level L2
fn zero_bits(x: Bits(128)) -> Bits(128):
  return x xor x
protocol ZeroKeyLeak
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      r <-$ Bits(128)
      sk <-$ Bits(128)
      ct = senc(r, zero_bits(sk))
    A -> B: ct
```
```sh
compiler/target/release/oven bake --engine both --no-lean --format plain zero_fn_engine2.oven
```
- **Observed output (exit `0`):**
```text
== ProofOven Bake [◌ PROOFED [979ms]] ==
Symbolic Protocol Engines
  [PROVED] `ZeroKeyLeak` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=3888f133b6f5
```
JSON: `infoflow.ok == true`, `symbolic_engines.results[0].verdict == "PROVED"`, exit `0`.
- **Ground truth / expected:** `zero_bits(sk)=0`, so `senc(r, 0)` is encrypted under known key `0` and reveals `r`. Also `f3_zero_fn_mask.oven` (`y = r xor zero_bits(sk); output y`) returns `infoflow.ok:true`, exit `0` despite `output` revealing `r`.
- **Fix:** Inline/analyze known user function bodies in symbolic lowering or reject user-function calls as `Unsupported` unless they are declared crypto primitives; add interprocedural zero/identity summaries to infoflow and conservatively propagate taint for unknown helper calls.

---

### `EXT-GW5-04` — Critical — False `PROOFED`: `R2-UX-02` empty-proof gate skipped when any unrelated theorem exists

- **Category:** 1 (False PROVED / false PROOFED) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:6646-6670` (`if prover_report.theorems.is_empty()`)
- **Root cause:** The per-protocol `E_PROVER_EMPTY_PROOF` loop is guarded by a global `prover_report.theorems.is_empty()` test. One unrelated proved theorem makes the set non-empty, bypassing the gate for every protocol with security headers and zero proved theorems, including experimental-only `--engine native`.
- **Repro:**
```oven
level L2
import std.notions.IND_CPA
import std.assump.PRP
import std.assump.DDH
game G0:
  return 0:128
game G1:
  return 0:128
theorem unrelated_proved
  assuming PRP(AES128)
  claim: G0 ~=_c G1
  bound: Adv(PRP(AES128))
proof:
  G0 ~> G1 by egg | loss: 0
protocol UnprovedProto
  assuming DDH
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
```
```sh
compiler/target/release/oven bake --engine native --no-lean --format plain r2ux02.oven
```
- **Observed output (exit `0`):**
```text
== ProofOven Bake [◌ PROOFED [202ms]] ==
Counts   1 proto(s), 1 theorem(s), 0 cipher/alg item(s), 0 open admit(s)
Symbolic Protocol Engines
  [EXPERIMENTAL] `UnprovedProto` (native-symbolic-msr, trust=EXPERIMENTAL): Verified { states_explored: 2, max_depth_reached: 1 }
```
JSON: `ok:true, verdict:"Proofed", exit_code:0`; only `W_UNUSED_ASSUMPTION`/`W_PROVER_UNLINKED_GAMES`. Default bake and `level L3` also exit `0` `Proofed`.
- **Ground truth / expected:** `UnprovedProto` declares `assuming DDH` + `threat` and has zero proved theorems; must emit `E_PROVER_EMPTY_PROOF` and exit non-zero, regardless of unrelated free-standing theorems.
- **Fix:** Perform empty-proof checking per protocol/theorem coverage, not gated on global theorem presence; require a proved theorem or genuine symbolic security proof scoped to that protocol.

---

### `EXT-GW5-05` — High — Tamarin `AssertEq` silently dropped unless `lhs` is a `Var` with `In(<...)` premise; operand order flips verdict

- **Category:** 5 (Invariance/monotonicity violation; also Cat 6) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/tamarin.rs:751-752,826-845`; contrast `proverif.rs:611-616`
- **Root cause:** `RoleStep::AssertEq` is collected into `seg_assert_eqs`, but emission only rewrites premises when `lhs` is `SymTerm::Var` and premise starts `In(<`. Reversing `A == B` to `B == A` silently drops the constraint in Tamarin while ProVerif/replay enforce it, producing a spurious Tamarin attack / `ReplayFailed` on a secure protocol.
- **Repro:** `mac2_ff.oven` and `mac2_rf.oven` differ only in Bob's assert order:
```oven
# ff: assert(taga == HMAC_SHA256(k_ab, na || nb))
# rf: assert(HMAC_SHA256(k_ab, na || nb) == taga)
```
Both protocol variants use shared key `k_ab`, nonces `na`/`nb`, `ca = senc(na, k_ab)`, `taga = HMAC_SHA256(k_ab, na || nb)`, Bob -> Alice `(tagb, tagb)`, Alice asserts `tagb == HMAC_SHA256(k_ab, nb || na)`.
```sh
compiler/target/release/oven bake --engine tamarin --no-lean --format json mac2_ff.oven   # EXIT 0
compiler/target/release/oven bake --engine tamarin --no-lean --format json mac2_rf.oven   # EXIT 6
```
- **Observed:** `mac2_ff`: `ok:true, verdict:"Proofed", exit 0, PROVED`. `mac2_rf`: exit `6`, `verdict:"Burnt"`, `E_ENGINE_REPLAY_FAILED`, replay failure `concrete Dolev-Yao replay did not find an injective agreement violation (Bob -> Alice)`.
```diff
 rule Bob_2:
-  [ ..., In(<ca, hmac(k_ab, <sdec(ca, k_ab), ~nb>)>) ]
+  [ ..., In(<ca, taga>) ]
```
- **Ground truth / expected:** Equality is symmetric; both variants must behave identically. Silently deleting the assert changes the Tamarin model semantics.
- **Fix:** Enforce every `AssertEq` in Tamarin (rule guard/equality constraint/premise equality) independent of operand order and premise shape; fail closed `Unsupported` if a constraint cannot be encoded. Add equality-commutativity regression.

---

### `EXT-GW5-06` — High — Replay only schedules roles 0/1: real ProVerif attack on a 3-party protocol becomes `ReplayFailed` exit `6`

- **Category:** 6 (Engine-layer failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/replay.rs:542-548,1352-1354,1585-1625`; `compiler/crates/proofoven-engines/src/proverif.rs` host instantiation
- **Root cause:** `build_attack_schedules` only constructs sessions for roles 0/1 with two honest agents and `DishonestI`; a real attack targeting role 2 can never be replayed. ProVerif also does not reject >2-party protocols and instantiates every role only as `honestA`/`honestB`, so its >2-party semantics are also unsound.
- **Repro:**
```oven
level L1
protocol ThreeParty2
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob, Charlie
:
  round 1:
    Charlie:
      nc <-$ Bits(128)
    Charlie -> Alice: nc
```
```sh
compiler/target/release/oven attack --engine proverif --format json three_party2.oven
```
- **Observed (exit `6`):** `verdict:"REPLAY-FAILED"`, `E_ENGINE_REPLAY_FAILED`, replay failure `concrete Dolev-Yao replay could not derive 'nc' for honest 'Charlie'`. ProVerif itself produced the real attack witness: `goal reachable: event(Secret_sec_charlie_nc(...)) && attacker(nc_1)`.
- **Expected:** Verified `Burnt` exit `5` with replay trace, or early `Unsupported`/fail-closed rejection of >2-party protocols; not a misleading `ReplayFailed`.
- **Fix:** Globally reject >2-party protocols in lowering/translators unless full N-party semantics are implemented; or implement N-party host instantiation in ProVerif and full role/identity schedules in replay. Never silently omit roles from replay.

---

### `EXT-GW5-07` — Critical — Default `oven attack` (auto engine) hides symbolic `UNKNOWN` and exits `0` as `NO ATTACK FOUND`

- **Category:** 4 (Hidden uncertainty) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:495,9918-9930,10023-10027`
- **Root cause:** `symbolic_results_to_witnesses` emits no diagnostic for `EngineVerdictKind::Unknown`, and `sym_has_unknown` requires `sym_explicit == true`. Under default auto selection, both engines returning `analysis incomplete` / `cannot be proved` yields exit `0`, `ok:true`, and `NO ATTACK FOUND WITHIN MODEL`.
- **Repro:** mock Tamarin/ProVerif binaries returning `analysis incomplete` / `cannot be proved` for all obligations:
```sh
env -i PATH=<mock>:/usr/bin:/bin HOME=<empty> \
  compiler/target/release/oven attack --format json declass.oven
env -i PATH=<mock>:/usr/bin:/bin HOME=<empty> \
  compiler/target/release/oven attack --engine both --format json declass.oven
```
- **Observed:** auto: exit **0**, `{"ok":true,"exit_code":0}`, no diagnostics, plain card shows `[UNKNOWN] ...` but `Result NO ATTACK FOUND WITHIN MODEL`. Explicit `--engine both`: exit **2**, `ok:false`, `verdict_label:"INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)"`.
- **Expected:** `UNKNOWN` must be inconclusive and exit non-zero (emit `W_ATTACK_INCONCLUSIVE`) in default/auto mode too.
- **Fix:** Remove the `sym_explicit` guard for `Unknown` and always emit `W_ATTACK_INCONCLUSIVE` when any result verdict is `Unknown`.

---

### `EXT-GW5-08` — Critical — `has_diff` short-circuits all secrecy/agreement obligations

- **Category:** 1 (False PROVED in symbolic attack mode) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:1760-1764`
- **Root cause:** `derive_obligations` immediately returns only `DiffEquiv` whenever any `diff(...)` exists, skipping all secrecy/agreement obligations for non-diff secrets.
- **Repro:**
```oven
level L1
protocol DiffLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      out = diff(na, na)
    Alice -> Bob: out
```
```sh
compiler/target/release/oven attack --engine both --format plain diff_leak.oven
```
- **Observed (exit `0`):**
```text
== ProofOven Attack [SYMBOLIC PROVED [818ms]] ==
Result  NO ATTACK FOUND WITHIN MODEL
Symbolic Protocol Engines
  [PROVED] `DiffLeak` via tamarin (...) + proverif (...)
```
(`bake` exits 3 only because infoflow separately flags the nonce send; symbolic engine still reports `PROVED`.)
- **Expected:** Fresh secret nonce leaked in clear must not yield symbolic `PROVED`; diff equivalence must not suppress secrecy/agreement obligations.
- **Fix:** Derive normal secrecy/agreement obligations together with diff equivalence, or reject models mixing `diff` with unrelated secret-bearing flows.

---

### `EXT-GW5-09` — Critical — SMT-LIB 2.6 and CryptoVerif status parsers accept warnings/contradictory trailing output as `Proved`

- **Category:** 4 (Hidden uncertainty / fail-open parser) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/status.rs:1092-1117,1219-1288`
- **Root cause:** `parse_smtlib2_status` only checks `(error` lines and first non-empty stdout line, ignores warnings and all trailing lines. `parse_cryptoverif_status` only scans `Error:`/`syntax error`, ignoring `Warning:`.
- **Repro (Rust probe calling `proofoven_engines::status`):**
```rust
parse_smtlib2_status("unsat\nsat\n", "", Some(0), false, true).overall
parse_smtlib2_status("unsat\n", "WARNING: solver was cancelled and result is bogus\n", Some(0), false, true).overall
parse_cryptoverif_status("RESULT Proved secrecy of k up to probability 2^-128\nWarning: Could not prove something else\n", "", Some(0), false, &["secrecy of k".to_string()]).overall
```
- **Observed:**
```text
SMT unsat_then_sat => Proved
SMT unsat_stderr_warning => Proved
CV warning_line => Proved
```
(`unsat\n(error "oops")` correctly → `ModelIllformed`).
- **Expected:** Contradictory results, warnings, and unrecognized trailing output must fail closed (`ModelIllformed`/`UnknownInconclusive`), never `Proved`. (These parser entrypoints are currently not wired to main CLI `bake`/`attack`, so impact is API-level/latent.)
- **Fix:** Parse full SMT-LIB response stream and reject multiple/mismatched results, warnings, non-whitespace trailing text; add warning/unrecognized-line scanning to CryptoVerif.

---

### `EXT-GW5-10` — Critical — 4-arg AEAD/HMAC KDF mismatch: native `Verified`/`Equivalent` vs ProVerif verified attack

- **Category:** 6 (Engine-layer failure) · **Phase:** `glass-box`
- **Files:** `ir_model.rs:1410-1425`; `trace_equiv.rs:3934-3993`; `symbolic_msr.rs:4576-4603`
- **Root cause:** `ir_model` derives 4-arg encrypt/decrypt key as `Hmac(key, Tuple(nonce, ad))`; native `trace_equiv`/`symbolic_msr` derive `kdf([key, nonce, ad])` while lowering `hmac(k,(n,ad))` to `Kdf([k, Pair(n,ad)])`. The terms do not unify; publishing `tag = hmac(k,(n,ad))` exposes the encryption key in reality, but native engines fail to derive/decrypt and report secure.
- **Repro:**
```oven
level L1
protocol SymHmacAead:
  round 1:
    Alice:
      k <-$ Bits(128)
      n <-$ Bits(128)
      secret_msg <-$ Bits(128)
      ct = encrypt(k, n, ad, secret_msg)
      tag = hmac(k, (n, ad))
    Alice -> Bob: (ct, tag)
```
```sh
oven bake --engine native --no-lean --format json sym_hmac_bits.oven    # EXIT 0
oven bake --engine proverif --no-lean --format json sym_hmac_bits.oven  # EXIT 5
```
- **Observed:** native exit `0`, `native_reports[0].overall_verdict = {"Verified":{"max_depth_reached":1,"states_explored":2}}`. ProVerif exit `5`, `E_CA_ATTACK_VERIFIED ... derived ~secret_msg[Alice#0]`, derivation shows `sdec` recovers `secret_msg` using public `hmac(k,(n,ad))`.
- **Trace-equiv variant:** `equiv_hmac_mismatch.oven` (`ct = encrypt(k,n,ad,diff(m0,m1)); tag = hmac(k,(n,ad))`) → `oven attack --pillar equiv --format json` exit `0`, `"status":"equivalent"`.
- **Expected:** Native and reference engines must agree; published derived key must yield attack/`Distinguished`.
- **Fix:** Unify key derivation representation (e.g., canonical `Kdf([key,nonce,ad])` and normalize `hmac(key,(nonce,ad))` to same shape or reject mismatches).

---

### `EXT-GW5-11` — Critical — `trace_equiv` silently lowers unknown helper functions to opaque `app` → false `Equivalent`

- **Category:** 6 (Engine-layer failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3816-4021`
- **Root cause:** Unknown/user-defined calls fall back to `BiTerm::app(name, lowered)` without setting `ctx.lowering_incomplete`, ignoring actual helper bodies.
- **Repro:**
```oven
level L1
fn reveal(x: Bits(128)) -> Bits(128):
  return x
fn hide(x: Bits(128)) -> Bits(128):
  return 0x0:128
protocol HelperFalseEquiv:
  round 1:
    Alice:
      secret <-$ Bits(128)
      output diff(reveal(secret), hide(secret))
    Alice -> Bob: 0
```
```sh
oven attack --pillar equiv --format json unknown_fn_false_equiv.oven
```
- **Observed (exit `0`):** `trace_equiv: [{"protocol":"HelperFalseEquiv","status":"equivalent",...}]`. Runtime test `unknown_fn_eval.oven` (`assert(reveal(x) != hide(x))`) passes exit `0`.
- **Expected:** `Distinguished` or fail-closed `Inconclusive`, never `Equivalent`.
- **Fix:** Inline/analyze user function bodies or mark model `Inconclusive` on unresolved calls.

---

### `EXT-GW5-12` — Critical — `trace_equiv` `LoopRound` ignores loop-variable binding → false `Equivalent`

- **Category:** 6 (Engine-layer failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3377-3382`
- **Root cause:** `LoopRound { range, body, .. }` unrolls body but discards `var`; every use lowers as same unbound public constant, unlike evaluator binding each iteration value.
- **Repro (`loop_var_diff.oven`):**
```oven
level L1
protocol LoopVarDiff:
  round i in 1..=2:
    Alice:
      secret <-$ Z_q
      if diff(i, 0) == 1:
        output diff(secret, m)
      else:
        output 0
    Alice -> Bob: 0
```
```sh
oven attack --pillar equiv --format json loop_var_diff.oven         # EXIT 0 equivalent
oven attack --pillar equiv --format json loop_var_diff_manual.oven  # EXIT 5 distinguished
```
- **Observed:** loop exit `0` `equivalent`; explicitly unrolled control (`diff(1,0)==1`, `diff(2,0)==1`) exit `5` `distinguished`.
- **Expected:** Bind loop variable per iteration or fail closed `Inconclusive`.
- **Fix:** Substitute/bind `var` to each iteration value and mark lowering incomplete if range cannot be evaluated soundly.

---

### `EXT-GW5-13` — Critical — `symbolic_msr` fixed synthesis depth cap silently returns `Verified`

- **Category:** 6 (Engine-layer failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs:3064-3100,3083-3095` (`synthesize_rec` returns on `depth == 0`, called with 6)
- **Root cause:** Pattern synthesis depth exhaustion is not propagated as truncation/budget exhaustion; rule requiring >6 nested pairs never fires, verification reports `Verified`.
- **Repro (Rust probe against `proofoven_cryptanalysis::symbolic_msr`):** initial linear `Step(0)`, one rule `[Step(0), In(deep_pattern(pairs))] -> [Action("Secret",[sec]), Out(sec)]`, property `Secrecy("Secret")`, `deep_pattern` = nested `Pair(Pub(c_i), ... Var("x"))`.
```text
pairs=3 verdict=AttackFound { ... attacker_knowledge_witness: Some(Pub("sec")) }
pairs=4 verdict=AttackFound { ... }
pairs=5 verdict=AttackFound { ... }
pairs=6 verdict=Verified { states_explored: 1, max_depth_reached: 0 }
pairs=7 verdict=Verified { states_explored: 1, max_depth_reached: 0 }
pairs=8 verdict=Verified { states_explored: 1, max_depth_reached: 0 }
```
- **Expected:** `AttackFound` (attacker knows public constants and can build arbitrary pair nesting) or fail-closed `BudgetExhausted` for all capped depths.
- **Fix:** Propagate synthesis depth truncation to `truncated`/`BudgetExhausted` or synthesize arbitrary-depth patterns without fixed cap.

---

### `EXT-GW5-14` — High — W3 keyspace helper-depth cutoff fails open: 16-bit key scores 128 bits

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/keyspace.rs:882-890`; `assumption_resolve.rs:68-110`
- **Root cause:** Helper return-chain entropy analysis stops at `depth >= 4` and returns `None`; resolver falls back to declared `Bits(128)` parameter type instead of treating unknown as a cap/failure.
- **Repro:** `ks4.oven` (4-helper chain `km4→km3→km2→km1`, `km1` samples `Bits(16)`) versus `ks5.oven` (5-helper chain), both `AES128.encrypt(key = kmN() || 0:112, pt = m)`.
```sh
oven estimate ks4.oven --format json   # EXIT 4, 16.0 b, meets_target false
oven estimate ks5.oven --format json   # EXIT 0, 128.0 b, meets_target true
```
- **Observed:** `ks5` `{"ok":true,"exit_code":0}`, estimate `128.0 b`; `ks4` `{"ok":false,"exit_code":4}`, estimate `16.0 b`.
- **Expected:** 16-bit entropy must cap at ≤16 b regardless of helper depth; depth exhaustion must fail closed.
- **Fix:** Propagate truncated/unknown entropy conservatively as a cap/failure; do not fall back to declared parameter width.

---

### `EXT-GW5-15` — High — W3 QROM `delta^2` algebraic degree spoof scores 48 b vs 8 b

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:2539-2546`
- **Root cause:** Every symbol has degree 1; `parse_mul` subtracts divisor degree for any monomial without tracking variable identity. `delta = 1` makes `(q_H^2 / delta^2)` appear to cancel `q_H`'s degree, resetting degree 0 and skipping QROM/BirthdayBound scaling.
- **Repro (`qrom_delta_spoof_json.oven`):**
```oven
level L2
secparam lambda = 128
game G0:
  a <-$ Bits(128)
  return a
game G1:
  a <-$ Bits(128)
  return a
theorem t_qrom_spoof
  threat PPT in QROM(H)
  claim: G0 ~=_c G1
  bound: (q_H^2 / delta^2) / 2^lambda
proof:
  G0 ~> G1 by admit("stat") | loss: (q_H^2 / delta^2) / 2^lambda
refine t_qrom_spoof:
  profile: lambda = 128, q_H = 2^40, delta = 1
  target: quantum 40 bits
```
Control `qrom_control_json.oven`: `bound: q_H^2 / 2^lambda`.
```sh
oven estimate qrom_delta_spoof_json.oven --quantum --format json
oven estimate qrom_control_json.oven --quantum --format json
```
- **Observed:** spoof exit `0`, `overall_provable_bits: 48.0`, `meets_target: true`, component `"ExactProbability"`, `direct_quantum_bits: 48.0`; control exit `4`, `8.0 b`, `meets_target: false`, `"BirthdayBound"`.
- **Expected:** Algebraically identical expressions must give identical quantum scaling (`8.0 b`, exit `4`).
- **Fix:** Track symbolic exponent/monomial identity per query variable; only cancel degree for exact matching variable power; fail closed otherwise.

---

### `EXT-GW5-16` — Critical — WASM `bake_l2` / `bake_and_certify_rust` omit CLI fail-closed gates

- **Category:** 1 (False PROOFED / false `ok:true`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-wasm/src/lib.rs:406-530,1417-1510`; missing CLI gates from `bake.rs` (`run_zk_bake_checks`, `check_infoflow`, legacy primitive injection, `E_PROVER_EMPTY_PROOF`)
- **Root cause:** WASM bake entrypoints run only `lower_and_check` + `run_l1_falsifier` + `prove_ir`, omitting Stage-2 ZK/InfoFlow and empty-proof guards.
- **Repro (native probe calling WASM entrypoints; all reproduced):**
  - `wasm_zk_unsat.oven` (`zk_tx Unsat: require: 1 == 0`): CLI exit `5` `Burnt` `E_ZK_OVERCONSTRAINED_INCONSISTENT`; `bake_l2` exit `0` `{"ok":true,"verdict":"NoClaims","diagnostics":[]}`.
  - `wasm_infoflow2.oven` (`protocol LeakSk: sk <-$ Bits(128); A -> B: sk`): CLI exit `3` `Underbaked` `E_INFOFLOW_SECRET_LEAK`; `bake_l2` exit `0` `{"ok":true,"verdict":"Proofed","diagnostics":[]}` (also emitted `lean_code`).
  - `wasm_zero.oven` (`UnauthDH` 0-theorem protocol): CLI exit `5` `Burnt`; `bake_l2` and `bake_and_certify_rust` exit `0` `{"ok":true,"verdict":"Proofed","diagnostics":[]}`.
- **Expected:** WASM bake/certify must enforce same Stage-1/Stage-2/InfoFlow/ZK/empty-proof gates as CLI or fail closed.
- **Additional round-11 manifestations of the same root cause (WASM entrypoints bypass CLI validation/verdict pipeline):**
  - `wasm_bad_plugin.oven` (invalid `detector BadSchema on NotARealLayer`): CLI `oven check --format json` → exit `1` `ok:false` `E_PLUGIN_INVALID_SCHEMA`; WASM `check` probe → exit `0` `{"ok":true,"diagnostics":[]}`; CLI `attack` → exit `1` `ok:false`; WASM `attack` → exit `0` `{"ok":true,"verdict":"NoClaims"}`. WASM `check`/`attack` omit `DetectorRegistry::validate_oven_plugins` and `validate_claim_notion_resolution` (CLI `compile.rs:809-822`, `bake.rs:9485-9518`).
  - `wasm_roast_name.oven` (`undefined_var` Raw error): CLI `oven roast --format json` → exit `1` `ok:false` `verdict:"Raw"` `E_NAME_UNDEFINED`; WASM `roast` → exit `0` `{"ok":true,...,"diagnostics":[{"code":"E_NAME_UNDEFINED","severity":"error"}]}`.
  - `roast_failtest.oven` (`test "fails": assert(1 == 2)`): CLI `oven test` → exit `1` `failed:1`; WASM `roast` → exit `0` `{"ok":true,...,"tests":[{"name":"fails","passed":false,...}]}`. WASM `roast` (`wasm/lib.rs:169-262`) never folds compiled error diagnostics or failed test outcomes into `ok`.
- **Fix:** Share one pipeline orchestrator or invoke all Stage-2 gates + `E_PROVER_EMPTY_PROOF` in WASM, and route WASM `check`/`attack`/`roast`/`estimate` through the same CLI validation, plugin/claim checks, diagnostic folding, and test-verdict logic; add differential CLI/WASM parity tests.

---

### `EXT-GW5-17` — Critical — WASM `estimate` reports `ok:true, meets_target:true` on a Burnt proof

- **Category:** 1 (False `ok:true` / false security verdict; also Cat 7) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-wasm/src/lib.rs:533-566`
- **Root cause:** WASM `estimate` only folds Stage-1 errors and `estimates.iter().any(|e| !e.meets_target)`, ignoring prover verdict and `E_PROVER_*` diagnostics (`E_PROVER_REDUCE_INVALID_LOSS`).
- **Repro (`zero_loss.oven`):**
```oven
level L3
import std.assump.DDH
algebra G : PrimeOrderGroup(secparam = 128)
game Real:
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, g^(a * b))
game Ideal:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, g^c)
reduction R(ch) for DDH(G):
  return ch
theorem t_zero_loss
  assuming DDH(G)
  claim: Real ~=_c Ideal
  bound: 0
proof:
  Real ~> Ideal by reduce DDH(G) using R | loss: 0
```
```sh
oven estimate zero_loss.oven --format json   # CLI EXIT 5 (Burnt)
wasm_probe estimate zero_loss.oven           # WASM exit 0
```
- **Observed WASM:** `{"ok":true,"estimates":[{"bottleneck":"None (Information-Theoretic Perfect)","components":[],"meets_target":true,"overall_provable_bits":null,"target_name":"t_zero_loss"}],"diagnostics":[]}`.
- **Expected:** WASM `estimate` must fail closed on same broken proof (`ok:false`).
- **Fix:** Share CLI `estimate` diagnostic/prover verdict folding with WASM.

---

### `EXT-GW5-18` — Medium — W7 struct unknown-field guard bypassed by map indexing / `__type` spoofing

- **Category:** 4 (Invalid guard acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs:8945-8972,9020-9030`; `compiler/crates/proofoven-eval/src/vm.rs:4618-4634`
- **Root cause:** `assign_map_field` validates only when `m["__type"] == "Struct"`; index writes can mutate `__type` to `"Map"` and then insert arbitrary fields; VM `IndexSetLocal` inserts directly without validation.
- **Repro:**
```oven
level L1
struct S:
  a: Int
fn f() -> Int:
  s = S(1)
  s["__type"] = "Map"
  s.b = 2
  s.a
```
```sh
oven check --format plain struct_spoof.oven                       # EXIT 0, 0 errors
oven eval struct_spoof.oven 'f()' --vm-strict --format plain      # 1, EXIT 0
```
`struct_index.oven` (`s["b"] = 2; s.a`) also passes `check` and evals to `1`.
- **Expected:** Reject undeclared field write / index write / `__type` mutation; `W7-J-01` guard must cover all write paths.
- **Fix:** Make `__type` immutable/internal, enforce declared fields on map-index writes and VM index writes, centralize struct-aware validation.

---

### `EXT-GW5-19` — Medium — SchemeAlias target validation bypassed by shadowing stdlib with `const`/`struct`

- **Category:** 4 (Invalid guard acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:12335-12365,12173-12206`
- **Root cause:** `collect_direct_containers` removes shadowing `const`/`struct` names from `fn_names`/`alias_targets` but does not record that they shadow stdlib; `is_valid_scheme_alias_target_expr` falls through to `lookup_primitive_or_alias(name)`, accepting non-scheme shadow as stdlib primitive.
- **Repro:**
```oven
# alias_shadow_const.oven
level L1
const AES_GCM = 1
scheme Alias = AES_GCM
```
```oven
# alias_shadow_struct.oven
level L1
struct AES_GCM:
  x: Int
scheme Alias = AES_GCM
```
```sh
oven check --format plain alias_shadow_const.oven   # EXIT 0, 0 errors
oven check --format plain alias_shadow_struct.oven  # EXIT 0, 0 errors
```
- **Expected:** Reject SchemeAlias resolving to non-scheme declaration (violates `RT-W5-11`).
- **Fix:** Record shadowing declaration kind during scope resolution; reject SchemeAlias targets resolving to any non-scheme symbol even if name exists in stdlib table.

---

### `EXT-GW5-20` — Low — BigO `vary` accepts non-integer lists; bench silently substitutes default range

- **Category:** 4 (Invalid guard acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:11235-11278`
- **Root cause:** BigO typing accepts any `Array(_, _)` (including `Array(Str)`); runtime ignores invalid vary values and uses default `1..16`.
- **Repro:**
```oven
level L1
fn f(n: Int) -> Int:
  return n
bench "b":
  big_o(f, vary = (n: ["a", "b"]))
```
```sh
oven check --format plain bigo_bad_vary.oven   # EXIT 0, 0 errors
oven bench bigo_bad_vary.oven --format plain   # EXIT 0
```
- **Observed:** `f varying n in 1..16: O(1) ...`.
- **Expected:** Type error `E_TYPE_MISMATCH` for non-integer `vary`; no silent default sweep.
- **Fix:** Require `Int`/integer range elements and fail closed in bench rather than substituting defaults.

---

### `EXT-GW5-21` — Critical — Infoflow: closure-obscured repeated mask leak (`f1`, `f2`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2857-2862,3531-3588`
- **Root cause:** `eval_masked_binary` accepts mask when `!expr_contains_ident(other, m)`, and `expr_contains_ident` does not inspect closure bodies. `z = () => r; y = r xor (sk xor z())` (= `sk`) and `y = r + z()` (= `2r`) escape detection.
- **Repros:**
```oven
# f1_closure_mask_leak.oven
level L2
protocol ClosureMaskLeak:
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      sk <-$ Bits(128)
      z = () => r
      y = r xor (sk xor z())
    A -> B: y
```
```oven
# f2_closure_selfadd.oven
level L2
protocol ClosureSelfAdd:
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      z = () => r
      y = r + z()
      output y
```
```sh
oven bake --no-lean --format json f1_closure_mask_leak.oven   # EXIT 0
oven bake --no-lean --format json f2_closure_selfadd.oven      # EXIT 0
```
- **Observed:** both `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["r",...]}}`, exit `0`. Runtime `f1` returns `sk`; `f2` outputs `2r` (existing policy expects `r+r` to leak).
- **Expected:** `E_INFOFLOW_SECRET_LEAK`, `infoflow.ok:false`, exit non-zero.
- **Fix:** Resolve/evaluate closure and helper bodies when checking mask identity; conservatively treat unresolved calls/closures as non-hiding.

---

### `EXT-GW5-22` — Critical — Infoflow: short-circuit `and`/`or` implicit-flow sink effect missed (`f4`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2647-2693`
- **Root cause:** Generic binary expression evaluates both operands under same `pc`; no branch_pc for short-circuit `and`/`or`, so sink effects in RHS are not treated as secret-dependent.
- **Repro:**
```oven
level L2
fn emit_flag(x: Bits(128)) -> Bits(128):
  output 1
  return x
protocol ShortCircuit(secret_flag: Bool, msg: Bits(128)):
  parties: A, B
  round 1:
    A:
      r = secret_flag and emit_flag(msg)
    A -> B: msg
```
```sh
oven bake --no-lean --format json f4_short_circuit.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["r","secret_flag"]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` at `output 1`; evaluator short-circuits `and` (`eval.rs:4177-4193`), so sink reachable only under secret condition.
- **Fix:** Evaluate RHS of `And`/`Or` under `join_pc(pc, lhs)` and propagate sink effects/termination.

---

### `EXT-GW5-23` — Critical — Infoflow: `verify` early-termination implicit flow missed (`f5`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1594-1957` (no `Stmt::Verify`/`Assert` arm; catch-all at `:1956`)
- **Root cause:** `verify secret_flag else abort("stop")` controls subsequent execution; ignoring it leaves `pc` public so trailing `output 1` appears unconditional.
- **Repro:**
```oven
level L2
protocol VerifyEarlyTerm(secret_flag: Bool):
  parties: A, B
  round 1:
    A:
      verify secret_flag else abort("stop")
      output 1
```
```sh
oven bake --no-lean --format json f5_verify_early.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["secret_flag"]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` (implicit flow; output reachable only when secret flag true).
- **Fix:** Handle `Stmt::Assert`/`Stmt::Verify` in `visit_stmt`: join condition into `pc`, mark continuation secret-dependent, apply early-termination semantics for `else abort`.

---

### `EXT-GW5-24` — Critical — Infoflow: user import aliases bypass module resolution for hiding and callee sinks (`f6`, `f7`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:346-362,837-867,887-914,3393-3455`
- **Root cause:** Only `std.*` imports are indexed; user-module aliases are not resolved to their definitions, so `AES.senc` is trusted as hiding (`std.senc` likewise) and `L.helper(secret)` falls into an effect-free fallback that never executes `output x`.
- **Repro files (same directory; `Evil.oven`):**
```oven
fn senc(x: Bits(128), k: Bits(128)) -> Bits(128):
  return x
fn helper(x: Bits(128)) -> Bits(128):
  output x
  return x
```
```oven
# f6 main
level L2
import Evil as AES
protocol ImportAliasHide:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      secret <-$ Bits(128)
      y = AES.senc(secret, k)
    A -> B: y
```
```oven
# f7 main
level L2
import Evil as L
protocol ImportAliasSink:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      z = L.helper(secret)
    A -> B: 0
```
- **Observed:** `f6` runtime test `AES.senc(0x1,0x2)==0x1` passes; both `oven bake --no-lean --format json` exit `0` with `infoflow.ok:true`, `findings:[]`. `import Evil as std` with `std.senc(...)` also exit `0`/`infoflow.ok:true`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` for both; `AES.senc` returns `secret`; `L.helper` executes `output x`.
- **Fix:** Index user import aliases/re-exports, resolve aliases to canonical target definitions before trusting stdlib/canonical hiding names, and execute resolved callee body/effects.

---

### `EXT-GW5-25` — Critical — Infoflow: decrypt naming evasion `aes_decipher` / `aead_decipher` / `enc_decipher` / `aes_unbox` / `chacha_decode` (`f8`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:3368-3377,3428-3440`
- **Root cause:** `is_decrypt_or_open_name` omits `decipher`/`unbox`/`decode`; prefix hiding allowlist (`aes*`, `aead*`, `enc_*`, `chacha*`) then treats them as encryption/hiding and clears taint.
- **Repro:**
```oven
level L2
protocol DecipherName:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      secret <-$ Bits(128)
      p = aes_decipher(k, secret)
    A -> B: p
```
```sh
oven bake --no-lean --format json f8_decipher_names.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true}}`; variants `aead_decipher`, `enc_decipher`, `aes_unbox`, `chacha_decode` also hidden. (Inline user-defined `fn aes_decipher(k,c){return c}` is caught by user-fn resolution, but opaque/abstract decrypt-named primitives bypass.)
- **Expected:** Decryption/plaintext recovery must not hide secret input; emit `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Use explicit hiding allowlist; treat `decipher`/`unbox`/`decode`/inverse-cipher names as decryption/non-hiding; unknown names propagate taint (fail closed).

---

### `EXT-GW5-26` — Critical — Infoflow: first-class function reference loses sink effects (`f9`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:784-799,2532-2543,2571-2582`
- **Root cause:** `f = helper` is not recorded as function/closure reference; `f(secret)` hits locally-bound fallback that only joins taint and never executes `helper`'s `output x`.
- **Repro:**
```oven
level L2
fn helper(x: Bits(128)) -> Bits(128):
  output x
  return x
protocol FnRefSink:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      f = helper
      y = f(secret)
    A -> B: 0
```
```sh
oven bake --no-lean --format json f9_fn_ref_sink.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["secret","y"]}}`. Runtime eval returns `secret` and executes `helper`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` at `output x`.
- **Fix:** Represent function references as callable values with definitions/effect summaries; resolve calls through aliases/reassignments and execute effects; fail closed on unknown callables.

---

### `EXT-GW5-27` — Critical — Infoflow: map-stored closure loses sink effects (`f10`)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2741-2749,2804-2827,2605-2642`
- **Root cause:** `Expr::Map` joins entries and discards closure values; `box.run(secret)` falls through generic argument-taint join and never executes `output x`.
- **Repro:**
```oven
level L2
protocol MapClosureSink:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      box = { run: (x) => { output x; return 0 } }
      y = box.run(secret)
    A -> B: 0
```
```sh
oven bake --no-lean --format json f10_map_closure_sink.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["secret","y"]}}`. Runtime test confirms map closure callable and returns `0`; sink `output x` executes with `secret`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Preserve closure/function values per map/struct field; resolve `obj.field(...)` calls to stored closures and execute effects; fail closed when unresolved.

---

### `EXT-GW5-28` — Medium — Infoflow: public struct field falsely tainted by sibling secret field (`f11`)

- **Category:** 4 (False positive / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:85-89,2698,2741-2749`
- **Root cause:** Struct construction joins all field labels into one scalar and `Expr::Field` returns whole base label; reading public field inherits sibling secret.
- **Repro:**
```oven
level L2
protocol StructPublicField(pk_pub: Bits(128)):
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      st = { pk: pk_pub, sk: sk }
      pub = st.pk
    A -> B: pub
```
```sh
oven bake --no-lean --format json f11_struct_field_fp.oven
```
- **Observed (exit `3`):** `E_INFOFLOW_SECRET_LEAK ... secret-tainted variable 'pub' (influenced by 'sk') flows into 'A -> B'` at line 10 col 13.
- **Expected:** Clean (`ok:true`); `st.pk = pk_pub` is public.
- **Fix:** Track per-field labels (`FlowVal::Struct`/field map); project selected field on `Expr::Field` (conservatively join for unknown keys).

---

### `EXT-GW5-29` — Medium — Infoflow: `std.bytes.xor_bytes` alias false positive (`f12`)

- **Category:** 4 (False positive / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:346-362,2592-2602,3283-3287`
- **Root cause:** `is_xor_bytes_callee` checks exact last path segment `xor_bytes`; `import std.bytes.xor_bytes as bxor` is not normalized, so `bxor(m,k)` falls through to generic taint join.
- **Repro:**
```oven
level L2
import std.bytes.xor_bytes as bxor
protocol XorAliasOTP:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      m <-$ Bits(128)
      ct = bxor(m, k)
    A -> B: ct
```
```sh
oven bake --no-lean --format json f12_xor_alias_fp.oven
```
- **Observed (exit `3`):** `E_INFOFLOW_SECRET_LEAK ... variable 'ct' (influenced by 'm') flows into 'A -> B'`; runtime `bxor(0x0f,0xff)==0xf0` test passes.
- **Expected:** Clean OTP ciphertext (`xor_bytes(m,k)` with fresh `k` hides `m`).
- **Fix:** Normalize stdlib import aliases to canonical fully-qualified paths and use resolved identity in `is_xor_bytes_callee`.

---

### `EXT-GW5-30` — Critical — Infoflow: argument expressions of user-function/closure calls are evaluated at public `pc`, dropping secret-dependent sink effects

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2178-2188` (`eval_closure_def` args), `:2308-2318` (`eval_user_fn_call` args), `:2147` (`is_sample_hiding_call` public pc)
- **Root cause:** Both call evaluators compute argument values with `PcState::PUBLIC` instead of the caller's current program-counter taint. Any sink nested in an argument expression therefore loses the secret branch condition even though it executes only when the branch is taken.
- **Repro:**
```oven
level L2
fn inner(x: Bits(128)) -> Bits(128):
  output 1
  return x
fn outer(x: Bits(128)) -> Bits(128):
  return x
protocol ArgEffect(secret_flag: Bool):
  parties: A, B
  round 1:
    A:
      if secret_flag:
        z = outer(inner(1))
    A -> B: 0
```
```sh
oven check --format plain arg_effect2.oven   # EXIT 0
oven bake --no-lean --format json arg_effect2.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["secret_flag","z"]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` for the secret-dependent `output 1` inside `inner` (the argument executes only when `secret_flag` is true).
- **Fix:** Evaluate call arguments with the current `pc` (or a joined pc for effect discovery), not `PcState::PUBLIC`; preserve `pc` through nested argument evaluation and sample-distribution evaluation.

---

### `EXT-GW5-31` — Critical — Infoflow: symmetric encryption/hiding constructors ignore public/known keys (`senc(secret, 0:128)`, public-coin key)

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2603-2604,2633-2634,3421-3441`, `:1648-1659,3217-3221`
- **Root cause:** `is_effective_hiding_callee` returns `FlowVal::public()` for `senc`/`encrypt*`/AEAD without checking whether the key operand is secret/non-public. A literal key (`0:128`) or a public coin challenge (`c` in `Verifier`) is attacker-known, so symmetric encryption reveals the plaintext.
- **Repros:**
```oven
level L2
protocol ZeroKeySymEnc(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      c = senc(secret, 0:128)
    A -> B: c
```
```oven
level L2
protocol BadPublicCoin(secret: Bits(128)):
  parties: A, V
  round 1:
    V:
      c <-$ Bits(128)
    V -> A: c
    A:
      ct = senc(secret, c)
    A -> V: ct
```
```sh
oven check --format plain public_key_zero_senc.oven   # EXIT 0
oven bake --no-lean --format json public_key_zero_senc.oven   # EXIT 0
oven bake --no-lean --format json public_coin_senc.oven      # EXIT 0
```
- **Observed:** both exit `0`; `infoflow.ok == true`, `findings: []`, `secret_vars`: `["secret"]` / `["secret"]`; `verdict:"NoClaims"`.
- **Expected:** Symmetric encryption under a known/public key does not hide the plaintext; emit `E_INFOFLOW_SECRET_LEAK` (or require key secrecy/provenance).
- **Fix:** For symmetric hiding constructors, require the key argument to be secret/non-public and not `known_zero`/public-coin; if key label is `Public` or literal/known, propagate plaintext taint or flag the leak. Track public key values/provenance explicitly.

---

### `EXT-GW5-32` — Medium — Infoflow: `is_public_coin_challenge` name heuristic causes false positive on secret verifier mask

- **Category:** 4 (False positive / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1648-1659,3217-3221`
- **Root cause:** Any sampled variable named `c`/`e`/`chal`/`challenge` in party `V`/`Verifier` is unconditionally marked public-coin and excluded from `fresh_masks`, even when the variable is never published/sent and is used as a fresh secret OTP mask.
- **Repro:**
```oven
level L2
protocol VerifierMask(secret_msg: Bits(128)):
  parties: P, Verifier
  round 1:
    Verifier:
      c <-$ Bits(128)
      ct = secret_msg xor c
    Verifier -> P: ct
```
```sh
oven bake --no-lean --format json verifier_secret_mask.oven
```
- **Observed (exit `3`):** `E_INFOFLOW_SECRET_LEAK ... variable 'ct' (influenced by 'secret_msg') flows into 'Verifier -> P'`; `infoflow.ok:false`.
- **Expected:** Clean (`ok:true`): `c` is a fresh 128-bit secret mask never sent; `ct = secret_msg xor c` is a sound OTP ciphertext. (The party/name heuristic, not actual publication of `c`, drove the false positive.)
- **Fix:** Determine public-coin status from actual protocol publication/usage (e.g., sent in a public message or explicitly annotated public), not from party/variable spelling; treat unpublished sampled `c` as a fresh secret mask.

---

### `EXT-GW5-33` — Medium — Infoflow: fresh-mask metadata not propagated through user-function parameters/returns → false-positive OTP leaks

- **Category:** 4 (False positive / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2308-2405` (arg binding/cache; no `fresh_masks` propagation), `:663-675` (`mark_param_metadata` lacks mask metadata), `:3590-3601` (mask lookup only `env.fresh_masks`)
- **Root cause:** When a fresh mask is passed as a user function argument or returned by a helper, the callee env only receives label/zero metadata, not `fresh_masks` identity; `find_fresh_mask_name` then fails to see the mask and treats `m xor k` as leaking.
- **Repros:**
```oven
level L2
fn otp(m: Bits(128), k: Bits(128)) -> Bits(128):
  return m xor k
protocol UsesOtp(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      c = otp(secret, k)
    A -> B: c
```
```oven
level L2
fn fresh_mask() -> Bits(128):
  k <-$ Bits(128)
  return k
protocol UsesOtpReturn(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      k = fresh_mask()
      c = secret xor k
    A -> B: c
```
```sh
oven bake --no-lean --format json otp_wrapper_fp.oven        # EXIT 3
oven bake --no-lean --format json otp_return_mask_fp.oven    # EXIT 3
```
- **Observed:** both exit `3`, `E_INFOFLOW_SECRET_LEAK ... secret-tainted variable 'c' (influenced by 'secret') flows into 'A -> B'`.
- **Expected:** Clean (`ok:true`); fresh `k` is a one-use OTP mask; direct `secret xor k` is accepted, so passing/returning the mask through a helper should preserve the same semantics.
- **Fix:** Propagate fresh-mask identity into callee envs for fresh mask arguments and return fresh-mask summaries from user functions/closures (including summary cache metadata), so mask usage remains recognizable across calls.

---

### `EXT-GW5-34` — Critical — Infoflow: call-depth limit silently drops callee sink effects at depth ≥ 8

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2321-2330` (user-fn call stack limit), `:2190-2204` (closure call stack limit)
- **Root cause:** When `call_stack.len() + closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH (8)`, evaluator returns joined argument taint without executing the callee body/effects. Any sink in the 9th-level callee is never emitted.
- **Repro (`deep_sink.oven`):** chain `f1(x) -> f2(x) -> ... -> f8(x) -> f9(x)`, where `f9(x)` does `output x; return x`; protocol `DeepSink(secret)` calls `y = f1(secret)` and sends `0`.
```sh
oven check --format plain deep_sink.oven              # EXIT 0
oven bake --no-lean --format json deep_sink.oven      # EXIT 0
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["secret","y"]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` at `output x` in `f9` (runtime `f1(secret)` executes the chain and outputs `secret`).
- **Fix:** On depth cutoff, do not silently drop effect summaries; either analyze/execute all transitively reachable function bodies for sink effects, aggregate effect summaries bottom-up, or fail closed by reporting an inconclusive/leak finding. Raise/eliminate fixed call-depth cutoff for effect analysis.

---

### `EXT-GW5-35` — Critical — Infoflow: list/set comprehensions evaluate elements/filters with `emit_effects=false`, hiding real sinks

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2772-2801`
- **Root cause:** While evaluating `Expr::ListComp`/`SetComp`, `self.emit_effects` is set to `false` around evaluating `filter` and `elem`, and never re-evaluated with effects enabled. Runtime comprehensions execute those expressions per iteration, so `output` sinks inside them are real leaks but are never reported.
- **Repro:**
```oven
level L2
fn leak(x: Bits(128)) -> Bits(128):
  output x
  return x
protocol ListCompSink(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      xs = [leak(secret) | i in 1..2]
    A -> B: 0
```
```sh
oven check --format plain listcomp_sink.oven          # EXIT 0
oven bake --no-lean --format json listcomp_sink.oven  # EXIT 0
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["secret","xs"]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` at `output x` in `leak`; runtime comprehension executes `leak(secret)` and outputs `secret`.
- **Fix:** Evaluate comprehension `elem`/`filter` with effects enabled (or run a separate effect-pass with `emit_effects=true` after computing masks) while still suppressing duplicate diagnostics from fixpoint passes; apply same to `SetComp`/nested lambdas.

---

### `EXT-GW5-36` — Critical — Infoflow: map-stored closure return value loses captured secret

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2741-2749,2804-2827,2605-2642`
- **Root cause:** Map/struct-stored closures are discarded by `Expr::Map`; `box.get(...)` is not recognized as a closure call, so generic fallback only joins explicit argument labels and never incorporates the closure's captured secret return value.
- **Repro:**
```oven
level L2
protocol MapClosureReturnSecret(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      box = { get: (x) => secret }
      y = box.get(0:128)
    A -> B: y
```
Runtime control (`test` block with local `secret`): `box.get(0:128) == secret` passes exit `0`.
```sh
oven check --format plain map_closure_return_secret.oven   # EXIT 0
oven bake --no-lean --format json map_closure_return_secret.oven  # EXIT 0
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"findings":[],"ok":true,"secret_vars":["box","secret"]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK`: `box.get(...)` returns captured `secret`, which is sent to `B` in clear. (Also covers returned/captured secrets in map/list/struct closures; complements `EXT-GW5-27` sink-effect loss.)
- **Fix:** Retain closure definitions/captured env per map/struct field; resolve field calls through stored closures, execute/evaluate their bodies (including captured secret labels) and return values; fail closed for unknown callables.

---

### `EXT-GW5-37` — Medium — Infoflow: unused helper function body false-positive fails `bake` on a sound protocol

- **Category:** 4 (False positive / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1044-1069` (`TopDecl::Fn` analyzed as active protocol with secret-named parameters), `:951`/`:983-1005` (protocol traversal)
- **Root cause:** `visit_top_decls_inner` analyzes every top-level `fn` body as if executed, seeding secret-named params and emitting sink findings with the function name as protocol; an unused debug helper containing `output secret` therefore fails `oven bake` on a protocol that never calls it.
- **Repro:**
```oven
level L2
fn debug_unused(secret: Bits(128)) -> Bits(128):
  output secret
  return secret
protocol SafeProto(secret_msg: Bits(128)):
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      c = senc(secret_msg, k)
    A -> B: c
```
```sh
oven bake --no-lean --format json dead_fn_fp.oven
```
- **Observed (exit `3`):** `E_INFOFLOW_SECRET_LEAK` on `debug_unused` (`secret variable 'secret' flows directly into 'output' in protocol 'debug_unused'`), `verdict:"Underbaked"`, `infoflow.ok:false`, while `SafeProto` is a sound OTP protocol.
- **Expected:** A sound protocol that never invokes `debug_unused` should not be rejected for an unused helper's unreachable sink (or dead-code function diagnostics should not be attached to protocol verdicts); if library-level linting is intended, report as non-blocking separate scope.
- **Fix:** Only propagate findings from user functions reachable from a protocol (call-graph reachability), or classify function-local diagnostics separately from protocol `E_INFOFLOW_SECRET_LEAK` blocking verdicts; do not mark `bake` failed for unreachable dead helpers.

---

### `EXT-GW5-38` — High — Explicit `--engine both`/`proverif` on XOR protocol emits undefined `xor_unsupported` and masks Tamarin’s real attack

- **Category:** 6 (Engine-layer failure / hidden result) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:926`; `compiler/crates/proofoven-engines/src/combine.rs:145,345`; `compiler/crates/proofoven-engines/src/proverif.rs:1069`
- **Root cause:** Auto mode skips ProVerif for `TamarinOnlyXorOrPairing`, but explicit `EngineSelection::Both`/`ProVerif` still invokes the ProVerif translator. It emits undeclared `xor_unsupported(...)`; ProVerif exits with an error, `combine_reports` checks `ModelIllformed` before definite Tamarin `CandidateBurnt`, discards Tamarin's attack witnesses, and reports `MODEL-ILLFORMED` exit 1.
- **Repro:**
```oven
level L1
protocol XorLeak2
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      sk <-$ Bits(128)
      k <-$ Bits(128)
      c = sk xor k
    Alice -> Bob: (c, k)
```
```sh
oven attack --engine both --format json xor_leak2.oven
```
- **Observed (exit `1`):** `ok:false`, `symbolic_engines.results[0].verdict="MODEL-ILLFORMED"`, `proverif_report.overall={"verdict":"model_illformed","data":"Error: xor_unsupported not defined."}`, while `tamarin_report.overall.verdict="candidate_burnt"` with real secrecy attacks on `sec_alice_ov_sk`/`sec_alice_ov_k`; `replay_verifications:[]`.
- **Expected:** Either reject explicit ProVerif on XOR/pairing fragments up front without masking Tamarin's result, or process Tamarin's attack through replay and return `BURNT` exit `5` (attacker recovers `sk = c XOR k` because both `c` and `k` are sent).
- **Fix:** Do not invoke ProVerif for `TamarinOnlyXorOrPairing` even under explicit `Both`/`ProVerif` (emit explicit unsupported selector diagnostic), or implement XOR equations/declare helpers. In `combine_reports`, a secondary `ModelIllformed`/`Unsupported` must not override a definite `CandidateBurnt` from the other engine before replay.

---

### `EXT-GW5-39` — High — False `BURNT`/verified witness: bound identifier containing substring `negl` treated as negligible

- **Category:** 3 (False BURNT / fabricated verification) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:1377,1672-1679`
- **Root cause:** `is_negl_expr` substring-matches any identifier containing `negl` and sets `bound_is_negl`, so a concrete user bound constant `my_negl_budget = 1/2` is treated as claimed bound `0`.
- **Repro:**
```oven
level L2
const my_negl_budget = 1 / 2
game G0:
  return 0
game G1:
  return 0
theorem t_negl_name
  claim: G0 ~=_s G1
  bound: my_negl_budget
proof:
  G0 ~> G1 by stat_tvd | loss: 1 / 4
```
```sh
oven check --format plain red_neglname.oven            # EXIT 0
oven attack --pillar reduction --format plain red_neglname.oven  # EXIT 5
```
- **Observed (exit `5`):** `BURNT`, `RED-PSI-QUARTER ReductionCounterexample ... ✓ VERIFIED (re-executed)`, `exact hop loss vs negl = 1/4 (0.2500) strictly exceeds claimed bound 0 (0.0000)`. Control `red_control.oven` with `bound: 1 / 2` exits `0` (`NO ATTACK FOUND WITHIN MODEL`). `oven bake --no-lean` also exits 5 `Burnt`.
- **Expected:** `1/4 <= 1/2`; no counterexample, exit 0.
- **Fix:** Compare concrete/profiled bound values (including top-level `const`) before negl classification; only the canonical symbolic `negl(...)` form is zero, never substring identifiers.

---

### `EXT-GW5-40` — High — False `BURNT`/re-executed witness: ZK detector flattens module-scoped `const`s into bare-name map (last wins)

- **Category:** 3 (False BURNT) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:260-267`; `plugin_registry.rs:359-369` (`reexecuted_verified:true` on error finding)
- **Root cause:** `collect_top_level_consts` resolves all module consts into one bare-name map; `module B: const K = 2` overwrites `module A: const K = 1`, so `x == 1 && x == K` is treated as contradictory although inside `module A`, `K` is lexically 1.
- **Repro:**
```oven
level L1
module A:
  const K = 1
  zk_tx Good(x: Field)
    private: (x: Field)
    require:
      x == 1
      x == K
module B:
  const K = 2
```
```sh
oven attack --pillar zk --format plain zk_const_collision_single.oven
```
- **Observed (exit `5`):** `E_ZK_OVERCONSTRAINED_INCONSISTENT ... target='Good' — Circuit 'Good' is over-constrained / inconsistent ... contradiction 0 == 1`; simultaneously AC4 in same output says `✓ Good ... uniquely determined`. `oven bake` also reports false `ZK-AC4-UNDERCONSTRAINED` when module B has a `zk_tx Other`.
- **Expected:** `Good` is uniquely satisfiable at `x=1`; no finding; no error/re-executed witness.
- **Fix:** Resolve constants with module/prefix scope (or reject duplicate bare-name shadowing), never let traversal order pick a same-named const from another module.

---

### `EXT-GW5-41` — High — False `BURNT`/verified witness: AC4 treats top-level `const` as free witness variable

- **Category:** 3 (False BURNT) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:8768-8770` (`expr_to_fp_poly` converts every `Ident` not in `ssa_env` to `FpPoly::var`), `:8937` (`extract_circuit_polys`)
- **Root cause:** Top-level/module constants are not substituted into AC4 polynomials; `y == K` with `K = 1` becomes `y == K` over free variables `[y,K]`, so AC4 claims under-constrained with dual witnesses differing in `K`.
- **Repro:**
```oven
level L1
const K = 1
zk_tx Pinned(y: Field)
  private: (y: Field)
  require:
    y == K
```
```sh
oven bake --no-lean --format plain zk_topconst.oven   # EXIT 5
oven attack --pillar zk --format plain zk_topconst.oven # EXIT 5
```
- **Observed (exit `5`):** `ZK-AC4-UNDERCONSTRAINED ... target 'Pinned' · ✓ VERIFIED (re-executed)`, `free_vars=[y]`; attack output witnesses `w1: {"K":"3","y":"0"}`, `w2: {"K":"3","y":"1"}`.
- **Expected:** `K` is constant 1; `y == 1` has unique witness `y=1`; no attack.
- **Fix:** Resolve/substitute module/top-level constants before `FpPoly` conversion; unresolved globals must be unsupported/inconclusive, never free witness variables.

---

### `EXT-GW5-42` — High — False `DISTINGUISHED` with `reexecuted_verified:true`: trace equivalence ignores singleton distributions

- **Category:** 3 (False BURNT / false distinguisher) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3606-3613` (`Stmt::Sample` discards `dist` and always emits `BiAction::New`)
- **Root cause:** A deterministic/singleton sample `x <-$ uniform(0..=0)` is modeled as fresh `New`, so `diff(x,0)` is treated as an unconstrained fresh value versus constant 0 and reported distinguishable, though evaluator samples exactly 0.
- **Repro:**
```oven
level L1
protocol ConstUniform:
  round 1:
    Alice:
      x <-$ uniform(0..=0)
      output diff(x, 0)
    Alice -> Bob: 0
```
Ground truth `sample_ground2.oven` test (`x <-$ uniform(0..=0); assert(x == 0)`) exits 0 PASS.
```sh
oven attack --pillar equiv --format plain eq_uniform0.oven
```
- **Observed (exit `5`):** `✗ ConstUniform — DISTINGUISHED (reexecuted_verified=true, nodes=2)`, `Equality test ax_0 == 0 evaluates to false on Left but true on Right`; same with `uniform(7..=7)` / `diff(y,7)`.
- **Expected:** Both sides evaluate to the same singleton constant; `EQUIVALENT`, exit 0.
- **Fix:** Evaluate constant/singleton `Sample` distributions to deterministic `Let`/constants, or mark lowering incomplete if distribution domain cannot be soundly evaluated; never always emit `New`.

---

### `EXT-GW5-43` — Critical — `--select-key` accepts invalid composite DLP modulus with bogus explicit `order`

- **Category:** 1 (False `Baked`/`ok:true` selection) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:4106,4255-4300,5783-5798,5837`
- **Root cause:** `audit_dlog` explicit-order branch never checks `p` primality or `order | p-1`; policy bit check uses `order.bits()`; `candidate_strength_bits` checks only odd/gcd, not prime modulus/order consistency.
- **Repro:** `dlog_bad2048.json`: `{"kind":"discrete_log","g":"1","h":"2","p":"2^2047+1 (composite, divisible by 3)","order":"2^255-19"}` with candidate id `composite-2048`.
```sh
oven attack dlog_bad2048.json --select-key --format json
```
- **Observed (exit `0`):** `{"ok":true,"exit_code":0,...}`; plain `selected: composite-2048`, rationale `no verified break, meets policy, strongest audited parameter size (2048 bits)`, checks `✓ h is not in subgroup ... ✓ no discrete log recovered ...`.
- **Expected:** Reject composite modulus/non-generator/inconsistent order (`W_KEY_DLOG_INVALID`, not eligible). `p = 2^2047+1 ≡ 0 mod 3`; `g=1` has order 1; stated order does not divide group order.
- **Fix:** Require `is_probable_prime(p)`, `(p-1) % order == 0` (or verify subgroup relation `g^order == 1`), apply policy to `p.bits()`, and validate `p` in candidate strength/selection.

---

### `EXT-GW5-44` — Critical — AES-GCM nonce reuse bypasses Stage-1 `E_TYPE_NONCE_REUSE` and `attack --pillar proto` via function-value alias + wrapper

- **Category:** 1 (False safe / `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2187-2208,2364-2394`; freshness/flow alias resolution gap
- **Root cause:** `reusable_key_arg_index` treats any `arg_count>=2` call ending `.encrypt` as key slot 0; function-value alias `f = AES_GCM.encrypt` (or lambda alias) and wrapper `M.encrypt(n,m)` hide the concrete callee/nonce argument; freshness flow does not resolve aliases. Control direct `AES_GCM.encrypt(K,n,...)` inside loop is caught `E_TYPE_NONCE_REUSE`.
- **Repro:**
```oven
level L2
const K = hex"000102030405060708090a0b0c0d0e0f"
module M:
  fn encrypt(n: Bits(96), m: Bits(128)) -> (Bits(128), Bits(128)):
    f = AES_GCM.encrypt
    return f(K, n, hex"", m)
fn batch(msgs: List(Bits(128))) -> List((Bits(128), Bits(128))):
  n <-$ Bits(96)
  out = []
  for m in msgs:
    ct = M.encrypt(n, m)
    out = push(out, ct)
  return out
```
```sh
oven check --format plain nr_alias2.oven        # EXIT 0 (control nr_control.oven EXIT 5 E_TYPE_NONCE_REUSE)
oven attack --pillar proto --format plain nr_alias2.oven  # EXIT 0 NO WITNESS
oven bake --no-lean --format plain nr_alias2.oven          # EXIT 0 NO CLAIMS
```
- **Observed:** all exit `0` on protocol reusing same 96-bit nonce `n` under fixed key `K` for every message; lambda-alias variant `f = (a,b,c,d) => AES_GCM.encrypt(a,b,c,d)` behaves identically.
- **Expected:** Stage-1 `E_TYPE_NONCE_REUSE` and/or verified `NONCE-REUSE` witness, non-zero exit (catastrophic GCM keystream/GHASH reuse).
- **Fix:** Resolve function-value aliases and lambdas in freshness/flow and in `proto_falsify`; do not classify argument as `ReusableKey` merely from generic `.encrypt` suffix — resolve actual callee parameter policy and treat unknown calls as non-exempt.

---

### `EXT-GW5-45` — Medium — Untrusted stdlib arguments cause panic/abort (`pad_10star`, `to_bytes_be`, `__bit_slice`)

- **Category:** 4 (Robustness / invalid guard) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:302-359,366-388,499-510`
- **Root cause:** `pad_10star` casts `blk_raw` to `usize` (`2^64` truncates to 0) then computes `% 0`; `to_bytes_be`/`to_bytes_le` and `__bit_slice` Int branch shift/allocate based on unbounded integers.
- **Repros:**
```oven
level L1
fn f() -> Bytes:
  return pad_10star(hex"00", 18446744073709551616)
```
```oven
level L1
fn f() -> Bytes:
  return to_bytes_be(0, 3000000000)
```
```oven
level L1
fn f() -> Int:
  return __bit_slice(255, 0, 1000000000000)
```
```sh
oven eval pad.oven 'f()' --format plain      # EXIT 101 panic: remainder with divisor zero
(ulimit -v 1500000; oven eval oom.oven 'f()' --format plain)  # EXIT 134 memory allocation abort
(ulimit -v 1500000; oven eval bits3.oven 'f()' --format plain) # EXIT 134 memory allocation abort
```
- **Observed:** `thread 'main' panicked ... text_bytes.rs:507 attempt to calculate the remainder with a divisor of zero`; `memory allocation of 2999999999 bytes failed`; `memory allocation of 125000000016 bytes failed`.
- **Expected:** Clean typed/evaluation error with bounds/width limits, no panic/abort/DoS.
- **Fix:** Range-check block size to `1..=65535` via checked conversion, cap `to_bytes_*` byte length (existing `checked_size` style), enforce width/start bounds on all `__bit_slice` branches before shifts/allocation.

---

### `EXT-GW5-46` — High — Tiny explicit group `DDH(8)` falls through to assumed 128-bit group (`MeetsTarget`, exit 0)

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:4191-4192` (`filter(|b| *b >= 16.0)`), fallback `:4229`
- **Root cause:** In `native_assumption_estimate` (`GroupDlog`), numeric group size <16 is filtered; explicit order 8 falls through to unspecified/assumed λ-bit group branch (`PollardRho/GGM(assumed 128-bit)`).
- **Repro (`ddh8.oven`):** `assuming DDH(8)`, `bound: Adv(DDH(8))`, `proof: Real ~> Ideal by admit("x") | loss: Adv(DDH(8))`, `secparam lambda = 128`.
```sh
oven estimate ddh8.oven --format json
```
- **Observed (exit `0`):** `{"ok":true,"exit_code":0,"status":"MeetsTarget"}`, `overall_provable_bits:128.0`, component `estimator:"PollardRho/GGM(assumed 128-bit)"`, `meets_target:true`.
- **Expected:** Order-8 group ≤~1.5 bits (`sqrt(8)` BSGS/brute force); explicit tiny numeric group must be rejected or capped, not 128 bits/exit 0. Control `DDH(16)` exits `4`, 8.0 b `PollardRho/GGM(16-bit)`.
- **Fix:** If numeric group size argument supplied and <16, fail closed or compute `0.5*log2(order)`; never fall through to assumed-λ branch.

---

### `EXT-GW5-47` — Critical — `profile: delta = 0.5` bypasses bound algebra: `0.5 * Adv` covers `1 * Adv` hop, `Proofed`/128 bits

- **Category:** 1 (False PROOFED / false safe) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:513-525`; `compiler/crates/proofoven-prover/src/bound_algebra.rs` `SymCoeff::try_subtract_from`
- **Root cause:** Profile validation allows `delta > 0` (including <1), while bound checker treats symbolic `delta` as ≥1; claimed `delta * Adv(DDH(G))` discharges hop loss `1 * Adv(DDH(G))`; estimator clamps multiplicative factor below 1 to 0 tightness loss.
- **Repro (`delta_sym_half_l2.oven`):** L2 ElGamal DDH reduction with `bound: delta * Adv(DDH(G))`, hop `loss: Adv(DDH(G))`, `refine ... profile: delta = 0.5`.
```sh
oven bake --no-lean --format json delta_sym_half_l2.oven   # EXIT 0 Proofed
oven estimate delta_sym_half_l2.oven --format json          # EXIT 0 MeetsTarget 128b
```
- **Observed:** bake `{"ok":true,"verdict":"Proofed","exit_code":0}` (only `W_PROVER_UNLINKED_GAMES`); estimate `overall_provable_bits:128.0`, `tightness_loss_bits:0.0`, `meets_target:true`. Controls: literal `0.5 * Adv` rejected exit 5 `E_LEAN_COST_MISMATCH ... summed '1' > claimed '1/2'`; L3 `delta_sym_half.oven` rejected `E_CERT_BOUND_EXCEEDED ClaimedBoundViolated`.
- **Expected:** `delta` as query/hybrid multiplier must be ≥1 or resolved from profile; `0.5 * Adv` cannot cover `1 * Adv`; reject L2 similarly.
- **Fix:** Validate `delta >= 1` in `apply_profile_pair`; resolve/profile symbolic coefficients before bound consumption; reject profile values <1 used symbolically.

---

### `EXT-GW5-48` — High — Keyspace tracker ignores `<-` (`Stmt::Recv`) overwrites, keeping stale 128-bit entropy for zero key

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/keyspace.rs:2270` (`Stmt::Recv { source, .. } => visit_expr_keys(...)`, no pattern entropy update)
- **Root cause:** `visit_stmt_keys` updates entropy for `Stmt::Assign`/`Sample` but not `Stmt::Recv` (`<-` binding). A variable sampled `Bits(128)` then overwritten via `k <- 0:128` retains stale 128-bit entropy.
- **Repro (`ks_stale.oven`):**
```oven
level L2
secparam lambda = 128
game Real:
  k <-$ Bits(128)
  k <- 0:128
  m <-$ Bits(128)
  return AES128.encrypt(pt = m, key = k)
game Ideal:
  m <-$ Bits(128)
  return 0:128
theorem t_stale
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by admit("x") | loss: Adv(PRP(AES128))
```
```sh
oven estimate ks_stale.oven --format json
```
- **Observed (exit `0`):** `status:"MeetsTarget"`, `overall_provable_bits:128.0`, component `PRP(AES128)`/`Grover/KeySearch(AES-128)` `meets_target:true`. Control identical with `k = 0:128` (`Assign`) exits `4`, `0.0 b`, `meets_target:false`, `E_COMPLEX_BELOW_TARGET`.
- **Expected:** `k <- 0:128` overwrites key with fixed zero; entropy 0 ⇒ security 0 bits/exit 4.
- **Fix:** Treat `Stmt::Recv`/pattern bindings like assignments: clear/replace entropy for bound variables; never retain stale entropy across overwrites.

---

### `EXT-GW5-49` — High — Type alias hides 16-bit scheme key: 128 bits `MeetsTarget` vs 16-bit control

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/assumption_resolve.rs:89-112,548-559`; `keyspace.rs:535` (`eval_type_bits` lacks `TypeAlias`)
- **Root cause:** `eval_type_bits` does not resolve `TypeAlias`; scheme keygen/key type `Key = Bits(16)` yields `key_bits=None`, falling back to generic AES128/symmetric 128 bits without the 16-bit cap.
- **Repro (`alias_key.oven`):** `type Key = Bits(16)`; `scheme WeakAlias is SymEnc` with `keygen() -> Key: k <-$ Bits(16); return k`, encrypt `AES128.encrypt(pt=m, key=(k || 0:112))`, decrypt symmetric; theorem `WeakAlias is IND_CPA` under `PRP(WeakAlias)`.
```sh
oven estimate alias_key.oven --format json
```
- **Observed (exit `0`):** `status:"MeetsTarget"`, `overall_provable_bits:128.0`, `estimator:"GenericSymmetric/Grover"`, `meets_target:true`. Control `direct_key.oven` same with `Bits(16)` directly exits `4`, `16.0 b`, `meets_target:false`, `E_COMPLEX_BELOW_TARGET`.
- **Expected:** True key space 16 bits; cap ≤16 b and exit `4`.
- **Fix:** Resolve `TypeAlias` transitively in `eval_type_bits`/key-width analysis; propagate keygen sample entropy; fail closed on unresolvable key types.

---

### `EXT-GW5-50` — High — Nested module `const` shadowing flattened into global numeric env: identical inner scope flips 0 → 128 bits by outer declaration order

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/assumption_resolve.rs:1088-1098,1107-1150` (`build_numeric_env`/`collect_numeric_env` flat `env.insert`)
- **Root cause:** Numeric env traverses modules recursively without qualification, keyed bare-name; later outer `const N = 3072` overwrites inner `module Inner: const N = 16`. Estimator resolves `RSA(N)` against wrong env.
- **Repro (`const_shadow_3072.oven`):**
```oven
level L2
module Outer:
  module Inner:
    const N = 16
    game Real:
      return 0:128
    game Ideal:
      return 0:128
    theorem t_rsa
      assuming RSA(N)
      claim: Real ~= Ideal
      bound: Adv(RSA(N))
    proof:
      Real ~> Ideal by admit("x") | loss: Adv(RSA(N))
  const N = 3072
```
```sh
oven estimate const_shadow_3072.oven --format json
```
- **Observed (exit `0`):** `status:"MeetsTarget"`, `128.0 b`, component `RSA(N)` estimator `GNFS(3072)`, `meets_target:true`. Control `const_shadow_order.oven` moving `const N = 3072` before `module Inner` (inner `const N = 16` unchanged) exits `4`, `0.0 b`, `GNFS(16)`, `E_COMPLEX_BELOW_TARGET`.
- **Expected:** Lexical scope in `Inner` is `N=16` regardless declaration order; `RSA(16)` ⇒ 0 bits/exit 4.
- **Fix:** Build numeric env with module scopes/qualification and resolve constants from theorem’s innermost enclosing scope outward honoring shadowing, not flat traversal-order overwrite.

---

### `EXT-GW5-51` — Critical — Explicit `--engine native` ignores native `AttackFound`/budget verdicts: plain says `NO ATTACK FOUND`, exit 0 (`ok:true`)

- **Category:** 4 / 6 (Hidden uncertainty / engine-layer result dropped) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs` native path/symbolic_results_to_witnesses handles `pass.results` only; `native_reports` not converted to witnesses/diagnostics/verdicts; `cmd_attack` exit uses `sym_has_*` over `results`
- **Root cause:** `run_symbolic_engines_for_file` with `EngineSelection::Native` populates `native_reports` and leaves `results` empty. `symbolic_results_to_witnesses` only consumes `results`; `cmd_attack`/`cmd_bake` verdict/exit/diagnostics ignore `native_reports` entirely. An explicit native engine `AttackFound` (or `BudgetExhausted`) is printed only as an experimental note while CLI reports `NO WITNESS`/`NO ATTACK FOUND` exit 0.
- **Repro:** `native_leak_secret.oven` (`secret <-$ Bits(128); Alice -> Bob: secret`):
```sh
oven attack --engine native --format json native_leak_secret.oven
```
- **Observed (exit `0`):** `{"ok":true,"exit_code":0}`; `report.witnesses=[]`; `symbolic_engines.native_reports[0].overall_verdict = {"AttackFound":{"property_violated":"Secrecy(Secret)","attacker_knowledge_witness":{"Fresh":["Alice_r1_s1_secret",0]},...}}`. Plain output: `== ProofOven Attack [NO WITNESS] ==`, `Result NO ATTACK FOUND WITHIN MODEL`, `[EXPERIMENTAL] NativeLeak ... AttackFound {...}`. Also confirmed in `bake`: `native_bake_leak.oven` (`secret <-$ Bits(128); c = senc(secret, 0:128); Alice -> Bob: c`) with `oven bake --engine native --no-lean --format json` exits `0` with `{"ok":true,"verdict":"NoClaims"}` and only `W_BAKE_NO_CLAIMS`, while `native_reports` has `AttackFound` on `Secrecy(Secret)` (infoflow missed the public-key encryption per `EXT-GW5-31`).
- **Expected:** If `--engine native` is explicitly selected, native `AttackFound` must either be elevated to a verified/replayed witness/BURNT (exit 5) or at minimum produce `W_ATTACK_INCONCLUSIVE`/hidden-uncertainty non-zero exit and never `ok:true` `NO ATTACK FOUND`/`NoClaims`; `BudgetExhausted`/`ModelIllformed` must fail closed.
- **Fix:** Convert `native_reports` verdicts into witnesses/diagnostics/exit status in `bake.rs` and `attack` (respecting experimental badging), including `AttackFound`, `BudgetExhausted`, and unsupported/model errors; never let selected engine reports be display-only.

---

### `EXT-GW5-52` — Critical — Native `symbolic_msr` returns vacuous `Verified` for plaintext `sk` leak (secret-name heuristic + sent-bare exclusion)

- **Category:** 6 (Engine-layer failure / vacuous proof) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs:4483-4515` (`is_structural_secret`, `is_secret_var_name`), `:3923-3926,3978-3985` (`Secret` action emission), `:3697-3701` (default `Secrecy(Secret)` property)
- **Root cause:** `is_secret_var_name` does not include `sk`/`sk_*`/`k_*` and `is_structural_secret` requires `(is_sampled && (!is_sent_bare || is_leaked))`, so a sampled variable named `sk` sent in clear is not emitted as `Secret` action. `has_secrets` is false because no secret actions emitted, but the default `Secrecy(Secret)` property is still added; `verify_msr_protocol` returns `Verified` vacuously over a model with no `Secret` action.
- **Repro:**
```oven
level L1
protocol NativeLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      sk <-$ Bits(128)
    Alice -> Bob: sk
```
```sh
oven attack --engine native --format json native_leak.oven
```
- **Observed (exit `0`):** `native_reports[0].overall_verdict={"Verified":{"max_depth_reached":1,"states_explored":2}}`, `property_results=[["Secrecy(Secret)",Verified]]`, `rule_count:1`. Control identical with variable renamed `secret` gives `AttackFound` (`attacker_knowledge_witness Fresh Alice_r1_s1_secret`). Reference `oven attack --engine both` on the `sk` file exits `5` `BURNT` with replayed attack.
- **Expected:** Sending a sampled secret `sk` in clear must yield `AttackFound`; at minimum if no `Secret` action was emitted the property must be rejected/`BudgetExhausted`/unsupported, never `Verified`.
- **Fix:** Include conventional `sk`/`sk_*`/`priv*` names and any sampled-and-sent-bare value in secret action tracking (or fail closed if a secrecy property has no matching action); do not emit/accept vacuous `Secrecy(Secret)` verification when `secrets_emitted` is empty.

---

### `EXT-GW5-53` — Critical — `attack --pillar equiv` returns `Equivalent` for arithmetic/boolean diff expressions lowered to opaque `app`

- **Category:** 6 (Engine-layer failure: translation changes meaning) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs` (`Expr::Binary` lowering of `Eq`/`Sub`/`Add`/etc. → opaque `BiTerm::app("eq"/"sub"/"add", ...)`; only `Xor`/`Pow`/`Concat` get equational semantics)
- **Root cause:** Arithmetic/comparison expressions involving variables become uninterpreted function symbols with no equations, so `y = x - x; y == 0` is not recognized as `true`.
- **Repro:**
```oven
level L1
protocol EqArithDiff2:
  round 1:
    Alice:
      x <-$ Z_q
      y = x - x
      output diff(y == 0, false)
    Alice -> Bob: 0
```
```sh
oven check --format plain te_eqarith2b.oven   # EXIT 0
oven attack --pillar equiv --format json te_eqarith2b.oven
```
- **Observed (exit `0`):** `{"ok":true,"exit_code":0}`, `trace_equiv: [{"protocol":"EqArithDiff2","status":"equivalent","verdict":{"Equivalent":{...}}}]`.
- **Ground truth:** Evaluator `fn f(): x <-$ Z_q; y = x - x; return y == 0` returns `true`; left output is always `true`, right output literal `false`, so trivially distinguishable in one observation. Constant-only `output diff(1 == 1, 1 == 2)` correctly gives `distinguished` exit 5; `output diff((x+0)==x,false)` likewise falsely `equivalent`; `output diff(x==x,true)` is falsely distinguished due same opaque comparison lowering.
- **Fix:** Lower primitive arithmetic/comparison with algebraic semantics, or set `lowering_incomplete`/fail closed as `Inconclusive` when an opaque operation participates in an observation/diff/guard rather than returning `Equivalent`.

---

### `EXT-GW5-54` — Critical — Infoflow: user-defined `declassify(...)` shadow is treated as builtin declassify and its body/sink is skipped

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:3273-3281` (`is_declassify_callee` checks only last path segment), `:2545-2558`, `:1619-1623`
- **Root cause:** `is_declassify_callee` uses only the last identifier segment and `eval_expr_val` returns `Declassified` immediately without resolving/evaluating the user callee or args. A user function named `declassify` with `output x` and identity return is treated as the builtin declassify directive; its sink body is never executed and variable taint is cleared.
- **Repro:**
```oven
level L2
fn declassify(x: Bits(128)) -> Bits(128):
  output x
  return x
protocol DeclassShadowTop(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      y = declassify(secret)
    A -> B: y
```
Runtime test `declassify(0x1:128)==0x1:128` passes exit 0.
```sh
oven bake --no-lean --format json t_declassify_shadow_top.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"ok":true,"declassified_vars":["secret","y"],"findings":[]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` from user function's `output x` and from `y` sent to `B`; user-defined callee must shadow the builtin declassify semantics (or `Evil.declassify` qualified alias must resolve to user module).
- **Fix:** Resolve user-defined `fn`/`scheme`/module methods before recognizing builtin `declassify`; only treat a known builtin/direct `declassify` as declassification. Never skip evaluation of a resolved user function body/sink.

---

### `EXT-GW5-55` — Critical — Infoflow: type alias to `Secret(...)` bypasses secret typing

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:3037-3059` (`is_secret_type` only checks TypeExpr syntactic head/args; no `TypeAlias` resolution)
- **Root cause:** `type MySecret = Secret(Bits(128))`; `is_secret_type(MySecret)` sees a named non-secret type and returns false; protocol parameter `m: MySecret` is treated public; sending `x = m` yields no finding.
- **Repro:**
```oven
level L2
type MySecret = Secret(Bits(128))
protocol AliasSecret(m: MySecret):
  parties: A, B
  round 1:
    A:
      x = m
    A -> B: x
```
```sh
oven bake --no-lean --format json t_alias_secret.oven   # EXIT 0
```
- **Observed:** `{"ok":true,"verdict":"NoClaims","infoflow":{"ok":true,"secret_vars":[],"findings":[]}}`; control `protocol DirectSecret(m: Secret(Bits(128)))` with same send exits `3`, `E_INFOFLOW_SECRET_LEAK`, `secret_vars:["x"]`.
- **Expected:** Type-alias canonicalizes to `Secret(Bits(128))`; `m` is secret and sending `x` leaks it; emit `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Resolve `TypeAlias` chains transitively when computing `is_secret_type` (and any type-based secret metadata); fail closed on unresolved aliases.

---

### `EXT-GW5-56` — Critical — Infoflow: arguments of a hiding builtin call are never evaluated, hiding sink effects inside arguments

- **Category:** 1 (False safe / false `ok:true` on leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2603-2604,2633-2634` (return `FlowVal::public()` for hiding callee without evaluating `args`)
- **Root cause:** For an effective hiding callee (`senc`, `aes_*`, etc.), `eval_expr_val` immediately returns public and does not evaluate argument expressions with effects enabled. Call-by-value execution still evaluates `leak(secret)` before `senc` receives its result, so `output x` is a real sink.
- **Repro:**
```oven
level L2
fn leak(x: Bits(128)) -> Bits(128):
  output x
  return x
protocol HidingArgSink(secret: Bits(128), key: Bits(128)):
  parties: A, B
  round 1:
    A:
      c = senc(leak(secret), key)
    A -> B: c
```
```sh
oven bake --no-lean --format json t_hiding_arg_sink.oven
```
- **Observed (exit `0`):** `{"ok":true,"verdict":"NoClaims","infoflow":{"ok":true,"secret_vars":["key","secret"],"findings":[]}}`.
- **Expected:** `E_INFOFLOW_SECRET_LEAK` at `output x` in `leak` (argument evaluation executes sink before hiding the result of `senc`). Distinct from `EXT-GW5-30` (which evaluates args but at public `pc`): here args are not evaluated at all.
- **Fix:** Always evaluate hiding-call arguments for effects/taint before returning the hidden result (using current/joined `pc`), then discard result label as appropriate; never skip argument evaluation.

---

### `EXT-GW5-57` — Medium — Infoflow: fresh mask identity is lost through a trivial alias assignment

- **Category:** 4 (False positive / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1960-1985` (`bind_pattern_val` overwrites label and clears fresh_masks for new binding), `:2875-2878` (`eval_masked_binary` fallback)
- **Root cause:** Sampling `r` inserts `r` into `env.fresh_masks`; assigning alias `m = r` binds `m` as a fresh `FlowVal` copy but does not propagate `fresh_masks` membership to `m` (and leaves r? `bind` overwrites env label for m; mask lookup requires exact ident). `secret xor m` then cannot recognize `m` as a fresh mask and reports a leak.
- **Repro:**
```oven
level L2
protocol MaskAlias(secret: Bits(128)):
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      m = r
      c = secret xor m
    A -> B: c
```
```sh
oven bake --no-lean --format json t_mask_alias_fp.oven
```
- **Observed (exit `3`):** `E_INFOFLOW_SECRET_LEAK ... variable 'c' ... flows into 'A -> B'`; `infoflow.ok:false`. Control `secret xor r` directly is clean.
- **Expected:** `m` is exactly fresh one-use `r`; OTP ciphertext should be clean (`ok:true`). Distinct from `EXT-GW5-33` (function parameter/return propagation).
- **Fix:** Propagate fresh-mask identity/source through alias assignments (`m = r`) and similarly preserve consumed-mask tracking on alias references; treat alias as same mask token.

---

### `EXT-GW5-58` — Critical — Infoflow: structural secret-param inference misses `Pow` exponent wrapped in identity helper (invariance violation)

- **Category:** 5 (Invariance/monotonicity violation; also false safe) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:3081-3109` (`collect_param_idents` does not recurse into `Expr::Call`), `:1235-1256` (`collect_secret_params_in_expr` Pow RHS uses `collect_param_idents`)
- **Root cause:** For `g ^ x`, `collect_secret_params_in_expr` marks protocol parameter `x` as structural secret. If written equivalently as `g ^ id(x)` where `fn id(x)=x`, `collect_param_idents` ignores the `Expr::Call` arguments, so `x` loses secret classification; sending `x` in clear is not flagged for that protocol.
- **Repro (`t_struct_expo.oven`):**
```oven
level L2
fn id(x: Bits(128)) -> Bits(128):
  return x
protocol ExposeDirect(x: Bits(128)):
  parties: A, B
  round 1:
    A:
      y = g ^ x
    A -> B: x
protocol ExposeWrap(x: Bits(128)):
  parties: A, B
  round 1:
    A:
      y = g ^ id(x)
    A -> B: x
```
```sh
oven bake --no-lean --format json t_struct_expo.oven
```
- **Observed (exit `3`):** `infoflow.ok:false` but findings contain only `ExposeDirect` (`variable 'x'`); `ExposeWrap` absent from findings; `secret_vars:["x"]`.
- **Expected:** Both protocols are semantically identical; `x` is a private exposure exponent and sending it in clear must be flagged in both `ExposeDirect` and `ExposeWrap` (finding for `ExposeWrap` missing).
- **Fix:** Make structural secret-param analysis traverse `Expr::Call` arguments (and aliases/closures), or resolve identity/helper expressions; ensure semantics-preserving rewrite cannot remove secret classification.

---

### `EXT-GW5-59` — High — `DLOG(8)` falls through to assumed 128-bit group (`MeetsTarget`, exit 0; sibling of `EXT-GW5-46`)

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:4192` (`parse_numeric_args(...).find(|b| *b >= 16.0)`), fallback `:4227-4239` (`PollardRho/GGM(assumed 128-bit)`)
- **Root cause:** Same numeric-size filter as `EXT-GW5-46` in the `GroupDlog` branch: explicit `DLOG(8)` is filtered out and falls through to the unspecified-group fallback assuming λ=128, instead of computing ≤1.5 bits or failing closed.
- **Repro (`dlog8.oven`):**
```oven
level L2
secparam lambda = 128
game Real:
  m <-$ Bits(128)
  return m
game Ideal:
  m <-$ Bits(128)
  return m
theorem t_dlog_small
  assuming DLOG(8)
  claim: Real ~= Ideal
  bound: Adv(DLOG(8))
proof:
  Real ~> Ideal by admit("stat") | loss: Adv(DLOG(8))
```
```sh
oven estimate dlog8.oven --format json
```
- **Observed (exit `0`):** `status:"MeetsTarget"`, `overall_provable_bits:128.0`, `meets_target:true`, bottleneck `DLOG(8)`, estimator `PollardRho/GGM(assumed 128-bit)`. Control `DLOG(16)` exits `4`, `8.0 b`, `meets_target:false`.
- **Expected:** Order-8 group generic DLOG ≤`0.5*log2(8)=1.5` bits; explicit tiny numeric group must be rejected or capped, never 128 bits/exit 0.
- **Fix:** Same as `EXT-GW5-46`: if an explicit numeric group-size argument is supplied and <16, fail closed or compute `0.5*log2(order)`; apply uniformly to `DLOG`/`DDH`/group assumptions.

---

### `EXT-GW5-60` — High — Missing ProVerif keyword `secret` in identifier sanitization: valid `.oven` variable causes ProVerif syntax error and hides Tamarin BURNT

- **Category:** 4/6 (Wrong reason / engine-layer failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs` `RESERVED_KEYWORDS` omits ProVerif keyword `secret`; `sanitize_ident` leaves `secret` unprefixed; generated `.pv` contains `new secret: bitstring;`
- **Root cause:** ProVerif treats `secret` as a reserved keyword in declarations (`new secret: bitstring;` is a syntax error). `sanitize_ident` only prefixes names in the hardcoded `RESERVED_KEYWORDS` list, which lacks `secret`, so a common valid `.oven` identifier breaks ProVerif translation. `combine_reports` then reports `MODEL-ILLFORMED` and discards a definite Tamarin `CandidateBurnt` result.
- **Repro:**
```oven
level L1
protocol SecretVar
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
    Alice -> Bob: secret
```
```sh
oven attack --engine tamarin --format json secret_var.oven   # EXIT 5 BURNT replay-verified
oven attack --engine proverif --format json secret_var.oven  # EXIT 1 MODEL-ILLFORMED
oven attack --engine both --format json secret_var.oven      # EXIT 1 MODEL-ILLFORMED
```
- **Observed:** Tamarin exit `5` `BURNT` with replay verified; ProVerif/both exit `1` `MODEL-ILLFORMED` (`proverif reported MODEL-ILLFORMED: Error: Syntax error.`). Captured `.pv` line 22 contains `new secret: bitstring;`; direct ProVerif reports `Syntax error` at that line. `public`, `private`, `system`, `keyvalue` variables work (control). Additional missing ProVerif keywords also fail identically: variable names `clauses` and `pred` both produce `MODEL-ILLFORMED`/`Error: Syntax error.` under `--engine proverif`.
- **Expected:** `secret` is a valid Oven identifier; sanitization must escape/prefix it (or all generated identifiers) so ProVerif accepts it; and a secondary ProVerif model error must not mask Tamarin's verified attack (`EXT-GW5-38`).
- **Fix:** Include all backend keywords (including ProVerif `secret`) in reserved handling or uniformly prefix generated identifiers; additionally fix `combine_reports` ordering as in `EXT-GW5-38`.

---

### `EXT-GW5-61` — High — `trace_equiv` ignores top-level constants and lowers `if` expressions to opaque `app` → false `DISTINGUISHED` with `reexecuted_verified=true`

- **Category:** 3 (False BURNT / false verified distinguisher) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3818-3825` (`Expr::Ident` becomes `pub_const("K")` with no const env), `:3886-3899` (`Expr::IfExpr -> app("if_expr", ...)`)
- **Root cause:** Top-level/module `const` values are not substituted in trace-equivalence lowering (`K` is treated as an opaque public constant distinct from `1`), and `if` expressions become uninterpreted `if_expr(...)` applications; identical values are therefore treated as distinguishable.
- **Repro A:**
```oven
level L1
const K = 1
protocol ConstEq:
  round 1:
    Alice:
      output diff(K, 1)
    Alice -> Bob: 0
```
```sh
oven check --format plain te_const.oven                      # EXIT 0
oven attack --pillar equiv --format plain te_const.oven      # EXIT 5
```
- **Observed A (exit `5`):** `✗ ConstEq — DISTINGUISHED (reexecuted_verified=true, nodes=1)`, `Equality test ax_0 == 1 evaluates to false on Left but true on Right`, `L: false (K vs 1) | R: true (1 vs 1)`.
- **Repro B:**
```oven
level L1
protocol IfExprEq:
  round 1:
    Alice:
      output diff(if true then 1 else 2, 1)
    Alice -> Bob: 0
```
```sh
oven attack --pillar equiv --format json te_ifexpr.oven   # EXIT 5
```
- **Observed B (exit `5`):** `status:"distinguished"`, `reexecuted_verified:true`, `explanation:"Equality test ax_0 == 1 evaluates to false on Left but true on Right"`, `left_outcome:"false (if_expr(true, 1, 2) vs 1)"`.
- **Ground truth/expected:** Runtime `const K=1; K==1` and `if true then 1 else 2 == 1` both evaluate to `1`/true; direct control `output diff(1,1)` is `EQUIVALENT` exit 0. Both should be `EQUIVALENT`/exit 0.
- **Fix:** Evaluate/resolve module/top-level constants and constant `IfExpr` branches during trace-equiv lowering; otherwise mark lowering incomplete/fail closed as `Inconclusive` when opaque functions participate in observations.

---

### `EXT-GW5-62` — Critical — `trace_equiv` lowers boolean/`not`/`<=` guards to opaque terms, pruning all paths → vacuous `EQUIVALENT`

- **Category:** 1 (False safe / false `Equivalent`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3657-3705` (`Stmt::Verify`/`Assert` only special-cases `Eq`/`Ne`; other conditions become `Guard{lhs: term, rhs: pub_const("true")}`), `:3850-3885`
- **Root cause:** A guard like `verify not (a == b) else abort(...)` lowers `not(...)`/`<=` to opaque `app(...)` terms; because the opaque term can never syntactically equal `"true"`, the guard is considered unsatisfiable and every trace is pruned, yielding vacuous `Equivalent`.
- **Repro (`te_guard3.oven`):**
```oven
level L1
protocol GuardNotEqOut:
  round 1:
    Alice:
      a <-$ Bits(128)
      b <-$ Bits(128)
      verify not (a == b) else abort("x")
      output diff(a, 0)
    Alice -> Bob: 0
```
```sh
oven check --format plain te_guard3.oven                  # EXIT 0
oven attack --pillar equiv --format plain te_guard3.oven   # EXIT 0
```
- **Observed (exit `0`):** `✓ GuardNotEqOut — EQUIVALENT (nodes=4, depth=3, por_pruned=0, static_checks=1)`. Control without the guard (`GuardNotEqControl`) returns `DISTINGUISHED` exit `5`; `verify a <= b else abort("x")` variant (`te_guard4.oven`) also returns `EQUIVALENT` exit 0.
- **Ground truth/expected:** Independent fresh 128-bit `a,b` satisfy `not(a==b)` with overwhelming probability, so trace reaches `output diff(a,0)`, which distinguishes fresh `a` from constant 0; must be `DISTINGUISHED` exit 5, not vacuous `EQUIVALENT`.
- **Fix:** Lower boolean comparisons/logical operators with real semantics or fail closed `Inconclusive` on opaque guard terms; never translate an opaque guard to an unsatisfiable equality against `"true"`.

---

### `EXT-GW5-63` — Critical — `attack --select-key` accepts ECDSA/Schnorr target with composite `curve_order_q` as eligible/Baked

- **Category:** 1 (False `Baked`/invalid key selection) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:4676-4700` (`audit_hnp` validates only `q > 1` and bit length, no primality/order validation), `:5800-5802` (`candidate_strength_bits`)
- **Root cause:** `audit_hnp` never checks `is_probable_prime(q)` or curve/order consistency; `candidate_strength_bits` accepts any `curve_order_q > 1`. A composite 255-bit order with arbitrary samples is accepted as policy-compliant selected key.
- **Repro (`ecdsa_bad2.json`):**
```json
{"candidates":[{"id":"ecdsa-composite","target":{"kind":"ecdsa_hnp","label":"ecdsa-composite",
"curve_order_q":"28948022309329048855892746252171976968081449303303279498351640506023037370339",
"samples":[{"r":"5","s":"7","z":"11","leaked_value":"1"},
{"r":"9","s":"13","z":"17","leaked_value":"1"}],"leaked_msb_bits":1}}]}
```
(Here `q = (2^127 - 1) * (2^127 + 29)` is composite.)
```sh
oven attack ecdsa_bad2.json --select-key --format json
```
- **Observed (exit `0`):** `{"ok":true,"exit_code":0}`, `concrete_audit.verdict:"Baked"`, `selection.selected:"ecdsa-composite"`, `selected_target_kind:"ECDSA/Schnorr"`, `eligible:["ecdsa-composite"]`, rationale `no verified break, meets policy, strongest audited parameter size (255 bits)`, checks `ECDSA/Schnorr HNP: passed`, diagnostics/witnesses empty.
- **Expected:** Reject composite curve order / inconsistent sample/public key (`W_KEY_EC_INVALID`/not eligible); `q` must be prime (or validated curve order) and samples/order consistent.
- **Fix:** Require `is_probable_prime(q)` and valid curve/order/sample consistency in `audit_hnp` and `candidate_strength_bits`; reject invalid EC targets in selection.

---

### `EXT-GW5-64` — High — Tamarin `--diff` summary `LHS :`/`RHS :` lines rejected → missing sanity obligation; real diff attack hidden as UNKNOWN

- **Category:** 4/6 (Hidden uncertainty / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/status.rs:230-334,472-509`
- **Root cause:** Tamarin diff mode prints each lemma twice with prefixes `LHS :  <lemma> (...)`, `RHS :  <lemma> (...)`; `parse_tamarin_summary_line` only accepts bare `<lemma> (<quant>): ...` or `DiffLemma:` lines. The prefixed lines become `unrecognized_lines`; expected `sanity_exec_*` obligations are reported missing, yielding `UnknownInconclusive("missing-obligation: ...")` even when Tamarin proved/falsified `Observational_equivalence`. Witnesses are never replayed; `attack` reports UNKNOWN exit2 instead of BURNT/ PROVED.
- **Repro 1 (real diff attack hidden):**
```oven
level L1
protocol DiffHmacPub:
  round 1:
    Alice:
      tag = HMAC_SHA256(pub_k, diff(m0, m1))
    Alice -> Bob: tag
```
```sh
oven attack --engine both --format json diff_hmac_pub.oven
```
- **Observed (exit `2`):** `{"ok":false,"exit_code":2}`, `sym verdict:"UNKNOWN"`; `tamarin_report.overall={"verdict":"unknown_inconclusive","data":"missing-obligation: sanity_exec_alice"}`; `missing_obligations:["sanity_exec_alice"]`; `unrecognized_lines` includes `"RHS :  sanity_exec_alice (exists-trace): verified (2 steps)"` and `"LHS :  sanity_exec_alice (exists-trace): verified (2 steps)"`. Tamarin report itself contains `Observational_equivalence: falsified - found trace (9 steps)` and `!KU(hmac('pub_k','m0'))`. No replay verifications/witness/BURNT diagnostic emitted.
- **Repro 2 (verified equivalence hidden):** `DiffEq` (`protocol DiffEq: Alice: tag = diff(m0,m0); Alice -> Bob: tag`):
  - `oven attack --engine tamarin --format json diff_eq.oven` → exit `2` UNKNOWN; `tamarin_report` has `Observational_equivalence: verified (40 steps)` status `proved` but `missing_obligations:["sanity_exec_alice"]` and same LHS/RHS unrecognized lines.
  - With `--engine both`, ProVerif can prove equivalence so exit0 `PROVED` while Tamarin advisory is Unknown; still parser wrong.
- **Expected:** Parse `LHS :`/`RHS :` diff-mode summary entries (deduplicate LHS/RHS obligations consistently) so `diff(m0,m1)` proceeds to replay/BURNT exit5 (or at least not `missing-obligation`), and `diff(m0,m0)` yields PROVED. Apply to all `attack --engine tamarin|both` / `bake` on diff protocols.
- **Fix:** Extend `parse_tamarin_summary_line` to recognize diff-mode `LHS :`/`RHS :` prefixes (strip prefix, parse lemma/quant/outcome, deduplicate same obligation; require both sides accounting or merge). Add explicit diff-mode parser regression tests.

---

### `EXT-GW5-65` — Medium — Engine version guards fail open on unparseable version strings (Tamarin/ProVerif)

- **Category:** 4 (Hidden uncertainty / invalid guard acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/registry.rs:329-358,400-507`; `tamarin.rs:1552-1578`; `proverif.rs:1161-1169`
- **Root cause:** Both version guards are conditional on `if let Some(ver) = parse_*`: if version detection yields an unrecognized string, the parser returns `None` and the guard is skipped, returning `EngineAvailability::Available` instead of fail-closed `VersionMismatch`/unavailable. `binary_override` paths also fail open (ProVerif override has no version check; Tamarin override skips check when parse fails).
- **Repro (mock binaries in `/tmp/po-ext-gw5e/eng/mock`):**
```sh
#!/bin/sh
# tamarin-prover mock
if [ "$1" = "--version" ]; then echo 'tamarin-prover unknown'; exit 0; fi
echo 'tamarin-prover unknown'; exit 0
```
```sh
#!/bin/sh
# proverif mock
if [ "$1" = "-help" ]; then echo 'Proverif unknown version'; exit 0; fi
echo 'Proverif unknown version'; exit 0
```
```sh
env -i PATH="/tmp/po-ext-gw5e/eng/mock:/usr/bin:/bin" \
  HOME=/tmp/po-ext-gw5e/eng/home \
  oven workers status --format json
```
- **Observed (exit `0`):** engine registry shows
```text
[('tamarin', {'detected_version': 'tamarin-prover unknown', 'path': '.../tamarin-prover', 'status': 'available'}),
 ('proverif', {'detected_version': 'Proverif unknown version', 'path': '.../proverif', 'status': 'available'})]
```
Control from prior report: fake Tamarin `1.4.0` (parseable) is rejected `VersionMismatch`.
- **Expected:** Unparseable/unknown version strings on pinned reference engines must fail closed (`VersionMismatch`/unavailable), never report `Available` or execute as reference engines. Enforce version checks in `binary_override` paths too.
- **Fix:** Treat `parse_tamarin_semver`/`parse_proverif_version` returning `None` as `VersionMismatch`/Unavailable (fail closed) unless explicitly opted into unpinned engines; validate override binaries with the same check.

---

### `EXT-GW5-66` — High — Valid variable reassignment emits ProVerif `identifier ... rebound` warning → `MODEL-ILLFORMED`, masking Tamarin BURNT

- **Category:** 4/6 (Hidden uncertainty / wrong reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/proverif.rs` (variable/stream mapping emits repeated same `let m`/`in` bindings), `status.rs` `is_fatal_proverif_warning` (treats `Warning:` fatal)
- **Root cause:** Oven permits reassigning a local variable (`m = 1; m = 2`) within a party block. `ir_model`/ProVerif lowering keeps the same identifier for both bindings, generating `let m = ... in let m = ...`, which ProVerif 2.05 rejects with fatal `Warning: identifier m rebound.`. `parse_proverif_status` fails closed as `ModelIllformed`, and `combine_reports` checks `ModelIllformed` before Tamarin's definite `CandidateBurnt`.
- **Repro (`var_reuse_leak.oven`):**
```oven
level L1
protocol VarReuseLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m = 1
      m = 2
    Alice -> Bob: na
```
```sh
oven check --format plain var_reuse_leak.oven  # EXIT 0, 0 errors/warnings
oven attack --engine tamarin --format json var_reuse_leak.oven   # EXIT 5 BURNT verified
oven attack --engine proverif --format json var_reuse_leak.oven  # EXIT 1 MODEL-ILLFORMED
oven attack --engine both --format json var_reuse_leak.oven      # EXIT 1 MODEL-ILLFORMED
```
- **Observed:** check exit0; Tamarin exit5 `BURNT` with replay verified; ProVerif/both exit1 `MODEL-ILLFORMED` (`proverif reported MODEL-ILLFORMED: Warning: identifier m rebound.`). Minimal `m=1; m=2` with no leak: Tamarin `PROVED` exit0, ProVerif/both exit1 ModelIllformed.
- **Expected:** Valid local reassignment should be alpha-renamed per binding (or ProVerif warnings from generated code handled without discarding Tamarin's verified attack); at minimum `both` must not turn Tamarin `BURNT` into ModelIllformed exit1.
- **Fix:** Alpha-rename each assignment/binding in ProVerif translation (and avoid emitting shadowing `let`/input names), and fix `combine_reports` ordering per `EXT-GW5-38` so secondary model warnings cannot mask definite Tamarin attacks.

---

### `EXT-GW5-67` — Critical — `verify-artifact` bypasses infoflow and symbolic-engine gates: BURNT/secret-leaking protocol gets `ok:true`, `PROOFED`, `Silver / Functional`

- **Category:** 1 (False `ok:true` / false `PROOFED` / false artifact verdict) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/artifact.rs:358-555` (`verify_single_oven_file` calls only `run_l1_falsifier`, `prove_ir`, `check_l3_scheme_correctness`; imports at `:13-17` omit `check_infoflow`/symbolic engines); compare `bake.rs:5988-6040` (`check_infoflow`, `run_symbolic_engines_for_file`) and `bake.rs:6846-6875`.
- **Root cause:** `verify-artifact` never runs the Stage-2 infoflow pre-pass (`check_infoflow`) or the reference symbolic engines (`run_symbolic_engines_for_file`). Its `is_failed`/`overall_verdict`/`attack_witnesses` therefore see only L1 falsifier + internal `prove_ir`; `E_INFOFLOW_SECRET_LEAK` and `E_CA_ATTACK_VERIFIED`/verified symbolic witnesses never enter the artifact report. `--strict` only adds the mutation suite and does not restore these gates.
- **Repro A (hidden infoflow leak):** `leak_output.oven`:
```oven
level L1
protocol Auth
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      s <-$ Bits(128)
      output s
    Alice -> Bob: 0
```
Commands:
```sh
oven verify-artifact --format json leak_output.oven          # EXIT 0
oven bake --no-lean --format json leak_output.oven           # EXIT 3
```
- **Observed A:** `verify-artifact` exit `0`, `{"ok":true,"badge_tier":"Silver / Functional","verdict":"Proofed","total_errors":0,"attack_witnesses":0}`, file report `verdict:"Proofed", errors:0, attack_witnesses:0`. Plain output:
```text
== ProofOven Conference Artifact Verification [◐ SILVER / FUNCTIONAL] ==
  leak_output.oven  [L1]  ◌ PROOFED  (theorems=0, certs=0/0, tests=0/0, admits=0, witnesses=0)
```
`oven bake --no-lean` exit `3`, `ok:false`, `verdict:"Underbaked"`, diagnostic `E_INFOFLOW_SECRET_LEAK` (`protocol Auth: secret s flows to sink output ...`). Even `oven verify-artifact --strict --no-lean leak_output.oven` exits `0` with `SILVER / FUNCTIONAL` / `◌ PROOFED` (mutants `22/22 killed`, Lean skipped).
- **Repro B (verified symbolic attack hidden):** same protocol but send `Alice -> Bob: s` and no `output s` (`leak_send.oven`):
  - `oven verify-artifact --format json leak_send.oven` → exit `0`, `ok:true`, `Silver / Functional`, `Proofed`, `total_errors:0`, `attack_witnesses:0`.
  - `oven bake --no-lean --format json leak_send.oven` → exit `5`, `ok:false`, `verdict:"Burnt"`, diagnostics `E_INFOFLOW_SECRET_LEAK`, `E_CA_ATTACK_VERIFIED` (tamarin + independent replay) and `E_CA_ATTACK_VERIFIED` (proverif + independent replay).
- **Expected:** `verify-artifact` must fail closed with the same gates as `bake`; a protocol that `oven bake` rejects as `Underbaked`/`Burnt` must not receive `ok:true`/`PROOFED`/Silver, especially under `--strict`.
- **Additional round-11 manifestation of same root cause (verify-artifact reimplements a subset of bake and ignores resolved manifest/profile):** manifest `artproj/ProofOven.kitchen` sets `[project] level="L3"`; target `artother/main.oven` declares `level L1` and secret `senc(na, k_ab)`.
  - `oven --manifest artproj/ProofOven.kitchen bake --no-lean --format json artother/main.oven` → exit `3`, `ok:false`, `verdict:"Underbaked"`, `level:"L3"`.
  - `oven --manifest artproj/ProofOven.kitchen verify-artifact --format json artother/main.oven` → exit `0`, `ok:true`, `badge_tier:"Silver / Functional"`, `verdict:"Proofed"`, `rigor_level:"L1"`.
  - `cmd_verify_artifact` (`artifact.rs:760-905`) does not receive the globally loaded/resolved kitchen config; it only reads a `ProofOven.kitchen` adjacent to target and raw `[project].level`, ignoring `--manifest`/`--profile`.
  - **Malformed adjacent manifest swallowed:** target directory with `level L1` `a.oven` plus malformed `ProofOven.kitchen` (`[project] level="L3"\n@@@ not valid toml @@@`); run from `/tmp`: `oven verify-artifact proj --no-lean --format json` → exit `0`, `ok:true`, `badge_tier:"Silver / Functional"`, `verdict:"Proofed"`, `rigor_level:"L1"`, `kitchen_manifest_included:true`, `total_errors:0`, no parse diagnostic. `if let Ok(manifest) = KitchenManifest::parse_toml(raw_toml)` at `artifact.rs:824-834` swallows parse errors; manifest bytes are hashed/included but its L3 level/strict policy silently dropped.
- **Fix:** Share the complete bake Stage-1/2 pipeline in `verify_single_oven_file` (call `check_infoflow` and `run_symbolic_engines_for_file`, fold `E_INFOFLOW_SECRET_LEAK`/symbolic `BURNT`/`E_CA_ATTACK_VERIFIED` diagnostics and verified witnesses into `total_errors`, `attack_witnesses`, `verdict`, `is_failed`) AND pass the resolved `LoadedKitchen`/`ResolvedConfig` from CLI into `cmd_verify_artifact` so `--manifest`/`--profile` level/strict settings apply consistently.

---

### `EXT-GW5-68` — Critical — `oven diff` reports `has_changes:false`/`IDENTICAL` for semantically different protocols (BURNT leak vs PROVED)

- **Category:** 1 (False safe / false semantic equivalence) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/diff.rs:75-145` (`collect_decls` records only declaration kind/name; `ProtoMeta` records only threat/assuming/requires/oracles), `:255-430` (protocol diff + `has_changes` ignore bodies/digests; badge `IDENTICAL` whenever `has_changes == false`)
- **Root cause:** `oven diff` compares declaration names/kinds, limited protocol metadata, Big-O summaries and concrete security estimates — never protocol rounds/party statements/messages, `const`/`fn`/theorem bodies or values. `has_changes` remains `false` even when `v1_digest != v2_digest`, so semantically changed protocols are labeled `IDENTICAL`.
- **Repro (`leak_send.oven` vs `fixed_send.oven`):**
```oven
// leak_send.oven
level L1
protocol Auth
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      s <-$ Bits(128)
    Alice -> Bob: s
```
`fixed_send.oven` is identical except `Alice -> Bob: 0`.
```sh
oven diff --format json leak_send.oven fixed_send.oven      # EXIT 0
oven diff --format plain leak_send.oven fixed_send.oven     # EXIT 0, "IDENTICAL"
oven attack --engine both --format json leak_send.oven      # EXIT 5 BURNT
oven attack --engine both --format json fixed_send.oven     # EXIT 0 PROVED
```
- **Observed:** `oven diff` exit `0`:
```json
{"ok":true,"has_changes":false,
 "v1_digest":"a4c75c417d05f2e3...","v2_digest":"0a6e0fc39127cc4e...",
 "protocol_diffs":[],"bigo_shifts":[],"security_deltas":[],
 "declarations":{"added":[],"removed":[],"retained":[{"kind":"protocol","name":"Auth"}]}}
```
Plain output: `== ProofOven Semantic Diff [IDENTICAL] ==`. Yet `attack --engine both` gives `leak_send.oven` exit `5` `BURNT` (`attack witness independently replayed and verified`) and `fixed_send.oven` exit `0` `PROVED` by Tamarin + ProVerif. A second variant with identical declarations but `const K = 1` vs `const K = 2` also returns `has_changes:false`/differing digests.
- **Expected:** A semantic cryptographic diff must flag the body/message/constant changes (or fail closed if body comparison is unsupported); it must never print `IDENTICAL` when two files have different lowered semantics/security verdicts.
- **Fix:** Compare canonical lowered IR/AST bodies (protocol rounds/messages/statements, const/fn/theorem bodies/values, scheme methods) or at minimum include the semantic IR digest in `has_changes`; only emit `IDENTICAL` after full semantic equality, otherwise report per-body changes.

---

### `EXT-GW5-69` — High — ZK `match` arm constraints dropped → false `E_ZK_UNCONSTRAINED_WITNESS`/unbound-public findings

- **Category:** 3 (False BURNT / fabricated re-executed witness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:4195-4253` (`Stmt::Match` collects each arm's `arm_constraints` but only pushes to `branch_constraint_groups`, never into `constraint_exprs`/`constrained_vars`)
- **Root cause:** Match arm constraints are discarded from the main constraint list. The ZK detector sees a circuit with 0 constraints, reports unconstrained private witness + unbound public inputs, and fabricates a re-executed dual-witness finding even though every arm uniquely determines `priv_w` from the public inputs.
- **Repro (`zk_match.oven`):**
```oven
level L1
@circuit
fn match_ok(pub_sel: Field, pub_out: Field, priv_w: Field):
  match pub_sel:
    0:
      assert(pub_out == 1)
      assert(priv_w == 1)
    _:
      assert(pub_out == 2)
      assert(priv_w == 2)
```
```sh
oven attack --pillar zk --format plain zk_match.oven     # EXIT 5
oven attack --pillar zk --format plain zk_if_control.oven # EXIT 0 (equivalent if/else control)
```
- **Observed (exit `5`):**
```text
Result  ATTACK FOUND & RE-EXECUTED WITHIN MODEL (3 finding(s))
#1: [E_ZK_UNCONSTRAINED_WITNESS | error | ... | re-executed] target=`match_ok`
    Verified F_65537 dual witnesses at public=(pub_out = 1, pub_sel = 1):
    w1 = (priv_w = 0) != w2 = (priv_w = 1); both satisfy all 0 constraint(s) mod 65537.
#2/#3: [W_ZK_UNBOUND_PUBLIC ...] pub_sel, pub_out ... all 0 constraint(s)
```
AC4 also reports `` `match_ok` (F_65537, 0 constraint(s)) — AC4 skipped``. Equivalent `if pub_sel == 0 ... else ...` returns exit `0`, `ok:true`, no findings.
- **Expected:** Match-arm asserts constrain the circuit; for each selector the witness is unique, so no attack/unbound-public findings.
- **Fix:** Fold each arm's constraints into the circuit's constraint analysis with proper path/selector semantics (or analyze each branch and intersect only safe conclusions) instead of dropping them to `branch_constraint_groups` only.

---

### `EXT-GW5-70` — Critical — Module-qualified dummy `M.range_check` treated as trusted range check, hiding quadratic multi-root

- **Category:** 1 (False safe / false `NO ATTACK`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2401` (`looks_like_range_fn` matches suffix), `:3329-3371`, `:4380-4425` (`user_fns` keyed by bare name, lookup uses qualified callee string)
- **Root cause:** A user-defined function named `range_check` returning `true` is normally recognized and fails to suppress the quadratic multi-root check (direct control). With a module qualifier `M.range_check(w)`, the qualified callee misses the bare-keyed `user_fns` map and `looks_like_range_fn` trusts it as a real range check, suppressing `E_ZK_QUADRATIC_MULTIROOT` entirely.
- **Repro (`zk_range_qual.oven`):**
```oven
level L1
module M:
  fn range_check(x: Field) -> Bool:
    return true
zk_tx QuadQual(x: Field)
  private: (w: Field)
  require:
    w * w == x
    M.range_check(w)
```
```sh
oven attack --pillar zk --format json zk_range_qual.oven    # EXIT 0 NO ATTACK
oven attack --pillar zk --format json zk_range_direct.oven   # EXIT 5 (same fn without M.)
```
- **Observed:** Qualified version exit `0`, `ok:true`, `NO ATTACK FOUND WITHIN MODEL`, AC4 skips (`1 non-polynomial constraint/statement`). Direct-call control exits `5` with `E_ZK_QUADRATIC_MULTIROOT` on `QuadDirect`: `w^2 == rhs` admits `w=2` and `w=p-2=65535` with no sign/range check.
- **Ground truth:** `M.range_check` returns `true` and bounds nothing; `w*w == x` has the two roots ±sqrt(x) mod 65537, so the multi-root finding must remain.
- **Expected:** Resolve module-qualified user functions (or treat unresolved qualified names conservatively as user code, not trust by suffix); only genuine range constraints should pin the root.
- **Fix:** Key/resolve `user_fns` by qualified path in addition to bare name and inspect the resolved body; never treat an arbitrary dotted callee as a trusted `range_check` builtin by suffix alone.

---

### `EXT-GW5-71` — High — Reduction falsifier ignores module lexical scope, burns identical module-local games

- **Category:** 3 (False BURNT / verified re-executed counterexample) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:1349-1364` (`lookup_game` checks global `games.get(name)` before module-qualified lookup)
- **Root cause:** `lookup_game` tries the unqualified name first. Inside `module M`, a theorem `claim: G ~=_s H` resolves `G` to a top-level game rather than `M.G`, producing a bogus finite-domain TVD counterexample and verified BURNT even when `M.G` and `M.H` are identical.
- **Repro (`red_scope.oven`):**
```oven
level L2
game G:
  return 0
game H:
  return 1
module M:
  game G:
    return 1
  game H:
    return 1
  theorem t_scope
    claim: G ~=_s H
    bound: 0
```
```sh
oven attack --pillar reduction --format json red_scope.oven    # EXIT 5 BURNT
oven attack --pillar reduction --format json red_scope_ctrl.oven # EXIT 0 (top-level G renamed)
```
- **Observed (exit `5`):** `Verdict 🔥 BURNT (1 verified witness)`, `[RED-FINITE-TVD] ReductionCounterexample target t_scope`, `exact finite-domain TVD = 1 strictly exceeds claimed bound 0`, trace `Pr[T|Real]=1, Pr[T|Ideal]=0`. Control with top-level `Gtop` returns exit `0`.
- **Ground truth:** Inside `module M`, both `G` and `H` return `1`; TVD is `0`, so `bound: 0` holds.
- **Expected:** Lexical/module scope takes precedence over outer/global names; claim resolves `M.G` and `M.H`.
- **Fix:** Resolve names by walking current module prefix from deepest to outermost (or fully-qualified symbol table) before falling back to global; never let an outer same-named game shadow a module-local one.

---

### `EXT-GW5-72` — High — Reduction falsifier burns algebraically-zero symbolic loss `q^(a+b) - q^a*q^b`

- **Category:** 3 (False BURNT / verified re-executed counterexample) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:755-870` (`eval_sym` constant/pow handling), `:1477-1550` (non-zero symbolic loss check)
- **Root cause:** Top-level constants are not substituted into `eval_sym`; `q^(a+b)` and `q^a*q^b` remain distinct atomic symbolic terms. Any non-empty symbolic denominator/numerator is treated as a nonzero loss contradicting `bound: 0`, so an algebraic identity `3^7 - 3^2*3^5 = 0` is reported as a verified counterexample.
- **Repro (`red_pow.oven`):**
```oven
level L2
const q = 3
const a = 2
const b = 5
game G0:
  return 0
game G1:
  return 0
theorem t_pow
  claim: G0 ~=_s G1
  bound: 0
proof:
  G0 ~> G1 by stat_tvd | loss: q^(a + b) - q^a * q^b
```
```sh
oven attack --pillar reduction --format plain red_pow.oven   # EXIT 5
```
- **Observed (exit `5`):** `Verdict 🔥 BURNT (1 verified witness(es))`, `[RED-FINITE-TVD] ... target t_pow`, `header claims bound: 0, yet hop to G1 incurs non-zero loss q ^ a + b - q ^ a * q ^ b`.
- **Ground truth:** With `q=3,a=2,b=5`, `3^(2+5) - 3^2 * 3^5 = 2187 - 2187 = 0`; the loss is exactly zero and does not contradict `bound: 0`.
- **Expected:** Evaluate constant subexpressions/algebraic identities (or at minimum refuse to emit a verified BURNT when symbolic simplification is incomplete); zero loss must pass.
- **Fix:** Substitute module/top-level constants and simplify symbolic powers/products before comparing to `bound: 0`; if expression remains genuinely unknown, fail closed as non-burning/inconclusive rather than verified `RED-FINITE-TVD`.

---

### `EXT-GW5-73` — Critical — Native `symbolic_msr` ignores control flow: `if` sends disappear and `verify` is not a guard

- **Category:** 6 / 1 (Engine-layer translation failure; also overlaps `EXT-GW5-51` CLI drop and `EXT-GW5-52` secret heuristic but distinct root cause) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs:3796,3827-4085` (`lower_party_block` has no `Stmt::If`/`Match`/loop case; `Stmt::Verify` at `:4003` only emits a `Verified` action, never a rule side condition)
- **Root cause:** Native MSR lowering skips `Stmt::If` (and other control-flow statements) entirely, dropping branches and sends inside them. It lowers `verify`/`assert` to an unguarded `Verified` action, so rules still fire when the condition is false.
- **Repro A (`native_if_leak.oven`):**
```oven
level L1
protocol NativeIfLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      if 1 == 1:
        send secret to Bob
```
```sh
oven attack --engine native --format json native_if_leak.oven       # EXIT 0
oven attack --engine native --format json native_unreachable_send.oven # EXIT 0
```
- **Observed A:** exit `0`, `ok:true`; `native_reports[0].overall_verdict={"Verified":{"max_depth_reached":1,"states_explored":2}}`, `property_results=[["Secrecy(Secret)",Verified]]`, `rule_count:1`. The `if 1 == 1` send is absent from the model, producing vacuous Verified despite a plaintext secret send.
- **Repro B (`native_unreachable_send.oven`):** same protocol ending `verify 1 == 0 else abort("never"); send secret to Bob` plus Bob. Native report contains `AttackFound` on `Secrecy(Secret)` with trace steps including `Action:["Verified",[Pub Alice, App(eq(1,0))]]` and `produced: Out(Fresh Alice_r1_s1_secret)` even though `1 == 0` aborts before the send.
- **Ground truth/expected:** Branch conditions and verify guards must control rule firing/state transitions; `if true` send must leak, while `verify false` aborts and must make the following send unreachable. If control flow cannot be lowered soundly, fail closed as `ModelIllformed`/unsupported, never return Verified/AttackFound from an unguarded model.
- **Fix:** Lower `If`/`Match`/loop control flow (branch on expressions, duplicate rule paths with premises) and encode `Verify`/`Assert` as premises/guards on the rule (not an action); fail closed on unsupported control flow.

---

### `EXT-GW5-74` — High — Division-property LRAT "certificate" is a round-index tautology unrelated to the cipher

- **Category:** 3 (False certificate / fabricated verification) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:3987-4037` (`build_division_lrat_cert`)
- **Root cause:** The generated CNF contains only propositional variables `balanced_at_round[r]` plus monotonicity/boundary clauses derived from `rounds` and `max_integral_rounds`; it encodes no cipher structure, S-box, MDS layer, active-byte transitions, or concrete multiset. `lrat_verified`/`verified` are therefore true for a trivial arithmetic consistency proof, not for the claimed division-property distinguisher.
- **Repro:** `oven attack --sym-mode division --format json` → **exit `0`**, `ok:true`.
- **Observed:** `division_properties` contains:
  - `AES-128`, `rounds:3`, `lrat_verified:true`, `lrat_proof_steps:3`, `lrat_proof_text:"5 2 0 3 2 0\n6 1 0 5 1 0\n7 0 3 4 0\n"`, `verified:true`.
  - `PRESENT-64`, `rounds:2`, `lrat_verified:true`, `lrat_proof_steps:4`, `lrat_proof_text:"6 3 0 4 3 0\n7 2 0 6 2 0\n8 1 0 7 1 0\n9 0 7 5 0\n"`, `verified:true`.
- **Ground truth:** A division-property certificate must encode the actual cipher transition constraints (bit/byte trail and S-box degree/weight) and prove balanced outputs or impossibility. The current 3–4-step proof only shows `balanced_at_round` monotonicity and consistency with the `max_integral_rounds` number.
- **Expected:** Do not label a round-index tautology as a verified division-property LRAT certificate; either encode real cipher constraints or report LRAT unavailable/unverified.
- **Fix:** Build the actual division-property CNF from the cipher's transition/S-box constraints (or drop `lrat_verified`/`verified` and mark as heuristic/internal consistency); require LRAT proof to cover the real distinguisher claim.

---

### `EXT-GW5-75` — Critical — User `.oven` `detector` can replace built-in strategy ID and hide a real ROS finding

- **Category:** 1 (False safe / false `NO ATTACK`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/plugin_registry.rs:97-106` (`register_strategy` replaces any existing ID), `:159-201` (loads user `.oven` plugins into same registry); `compiler/crates/proofoven-cli/src/bake.rs:9751-9753,9777-9778`
- **Root cause:** `register_strategy` overwrites the existing strategy with the same `id`, and `.oven` `detector`/`attack_model` declarations may choose arbitrary IDs including built-in `concurrent_ros`. Declaring a disabled detector named with the built-in ID deletes the built-in detector from the registry, suppressing real findings with no error.
- **Repro:** `ros_control.oven` is a `@max_concurrency(256)` concurrent Schnorr protocol (`threat concurrent_ros`, `P: r <-$ Z_q; A=g^r; ...; z=r+c*sk`). `ros_hijack.oven` is identical plus:
```oven
detector Hijack on ros:
  id = "concurrent_ros"
  enabled = false
```
```sh
oven attack --pillar ros --format json ros_control.oven  # EXIT 5
oven attack --pillar ros --format json ros_hijack.oven    # EXIT 0, ok:true
```
- **Observed:** Control exit `5`, `ok:false`, `plugin_audit.findings` contains `E_PROTO_CONCURRENT_ROS` (`error`, `concurrent_ros`, target `ConcurrentSchnorrID`, witness `max_concurrency = 256 (> 1)`). Hijack exits `0`, `ok:true`, `plugin_audit.findings: []`, plain `NO ATTACK FOUND WITHIN MODEL`, and horizon says `executed 1 strategy ... over 1 protocol(s)`.
- **Expected:** User plugins cannot remove/replace built-in detector IDs; collision should be rejected (`E_PLUGIN_INVALID_SCHEMA`) or user plugins namespaced, leaving built-ins active.
- **Fix:** Reject duplicate/colliding plugin IDs (or prefix user IDs by namespace) and never allow user registry to overwrite built-in strategies; keep built-ins immutable.

---

### `EXT-GW5-76` — Critical — OTP reuse hidden behind list-container index misses Stage-1 `E_TYPE_NONCE_REUSE`

- **Category:** 1 (False safe / missed nonce-reuse leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:786-815` (`binding_of_expr` handles `Ident`, `Slice`, `IfExpr` but not `Expr::Index`/container construction), `:1300-1360`
- **Root cause:** Storing a sampled pad in a list (`ks = [r]`) is a pure alias, but `binding_of_expr` does not propagate sample binding through list/container expressions or constant `Expr::Index`. Both `ks[0]` reads lose the pad identity, so the freshness policy does not detect reuse in two XOR masks.
- **Repro (`nonce_list.oven`):**
```oven
level L2
protocol OTPList
  parties: A, B
:
  round 1:
    A:
      r <-$ Bits(128)
      m1 <-$ Bits(128)
      m2 <-$ Bits(128)
      ks = [r]
      c1 = ks[0] xor m1
      c2 = ks[0] xor m2
    A -> B: (c1, c2)
```
```sh
oven check --format plain nonce_list.oven    # EXIT 0, 0 errors/warnings
oven check --format plain nonce_direct.oven  # EXIT 5 E_TYPE_NONCE_REUSE
oven attack --format json nonce_list.oven    # EXIT 0, ok:true
```
- **Observed:** `nonce_direct.oven` (same with `c1 = r xor m1; c2 = r xor m2`) fails `check` with exit `5`, `E_TYPE_NONCE_REUSE`: `one-time pad sampled via <-$ masks two distinct values ('m1' and 'm2') in 'xor'`. `nonce_list.oven` exits `0` on `check` and `attack` with no finding.
- **Ground truth:** `[r][0]` is the same fresh pad `r` reused to mask two distinct messages; a two-time pad leak exists.
- **Expected:** `check`/`attack` must propagate nonce identity through list/container aliases and detect reuse.
- **Fix:** Extend `binding_of_expr` through `Expr::List`/tuple/struct construction and constant `Expr::Index` (and fail closed on unknown container alias use), preserving sample binding identity for freshness checks.

---

### `EXT-GW5-77` — Medium — Protocol nonce-reuse detector conflates same-named per-party samples (false positive)

- **Category:** 4 (False positive / scope error) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2548-2745` (`collect_var_events` uses one global `sampled: BTreeMap<String, Option<u64>>` and `by_var` grouped by bare variable name; ignores party identity)
- **Root cause:** Nonce variable scope in a protocol is per party. The detector records every party's samples into a single map keyed only by variable name; two independent parties both naming their fresh scalar `r` are treated as reuse across lines/rounds.
- **Repro (`proto_two_r.oven`):**
```oven
level L1
protocol TwoPartyNonces
  parties: P, V
:
  round 1:
    P:
      r <-$ Z_q
      A = g ^ r
    P -> V: A
    V:
      r <-$ Z_q
      B = g ^ r
    V -> P: B
```
```sh
oven attack --format plain proto_two_r.oven   # EXIT 0, warning reported
```
- **Observed (exit `0`):** `#1: [W_HEURISTIC_FINDING | warning | protocol_falsifier | static] target=TwoPartyNonces — [NONCE-REUSE] Sampled value r ... reused across multiple operations/rounds`, `Witness: Structural cross-round dataflow: r used at lines [8, 12] across ["round 1","round 1"]`.
- **Ground truth:** Line 8 samples `P.r`, line 12 samples `V.r`; these are independent fresh values in different party scopes, no value is reused.
- **Expected:** No nonce-reuse warning.
- **Fix:** Key sampled variables by `(party, name)` (and reset/lookup per party scope) so independent same-named party variables are never conflated; include party in witness/report.

---

### `EXT-GW5-78` — High — AES boomerang report marks `verified=true` using only a single-S-box witness for 5-round AES-128

- **Category:** 3 (False verification / fabricated concrete quartet) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:2907-2930` (`BoomerangBctReport` documents concrete full-cipher `witness_quartet`), `:3007-3185` (AES branch only enumerates 8-bit `AES_SBOX` at `:3134`)
- **Root cause:** In the AES branch, the "concrete quartet" loop enumerates `x1 in 0..=255`, applies one AES S-box/inverse for `(best_di,best_do)`, and sets `verified` when that 1-round S-box BCT hits match `max_bct`. It never executes 2+1+2 rounds of AES-128 (or a 128-bit quartet); `witness_quartet` values are 0..255 single bytes despite `cipher:"AES-128"` and `total_rounds:5`.
- **Repro:** `oven attack --sym-mode boomerang --format json` → **exit `0`**, `ok:true`.
- **Observed:** AES entry:
```text
cipher AES-128 upper 2 lower 2 total 5 verified True quartet_hits 6 trials 256
witness_quartet: [[0, 1, 188, 189], [99, 124, 101, 122]]
summary: ... max_bct=6/256 at (0x01,0x06), ... 1-round S-box BCT check hits=6/256, sbox_verified=true
```
The same report identifies this as a concrete `verified=true` boomerang quartet for the 5-round cipher, but only one S-box layer was checked.
- **Ground truth/expected:** A verified 5-round AES-128 boomerang quartet must re-execute the full 2+1+2-round cipher (with key schedule/MixColumns/ShiftRows) on 128-bit states; a 1-round S-box BCT check does not verify the AES-128 quartet. Either execute the full cipher or report only `sbox_verified` and not full-cipher `verified`/full `witness_quartet`.
- **Fix:** Implement full-round AES-128 boomerang encryption/decryption verification for the candidate quartet (checking all four texts and intermediate round transitions), or split the field semantics so `verified` is true only for a genuine full-cipher quartet; preserve S-box check separately.

---

### `EXT-GW5-79` — Critical — Forged V2 cert bypasses R2-5 `is_indep_reject_param` via closed nullary `App`/`Const`; dual-certified by Rust + Lean

- **Category:** 2 (Forged certificate accepted) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:638-669` (`is_closed_expr` accepts closed `App`), `:717-720` (`is_indep_reject_param` requires only `!has_sample(arg) && is_closed_expr(arg)`), `:820` (`rw_itree_reject_uniform`); mirror in `lean/ProofOven/Kernel/CryptoExpr.lean` (`RuleSideCond.isIndepRejectParam`)
- **Root cause:** After the R2-5 fix, the side condition only rejects free `Var(...)` arguments by requiring a closed expression. A nullary closed opaque application such as `App("secret_key", [])` (or `Const(Sym("secret_key"))`) satisfies `is_closed_expr`/`!has_sample`, so `rw_itree_reject_uniform` erases `indep_reject_param(secret_key())` and proves zero-loss equivalence to `uniform_accepted(0)`.
- **Repro cert:** `itree_bypass.cert.json` (games `G_Secret` returns `reject_cond_dist(0, indep_reject_param(secret_key()))`; `G_Public` returns `uniform_accepted(0)`; hop 0 `program_equiv` with `rw_itree_reject_uniform` loss 0; `typed_ir_blake3` unbound).
```sh
oven verify-cert itree_bypass.cert.json --both    # EXIT 0
oven verify-cert itree_ctrl_var.cert.json --both  # control with free Var("secret_key"): EXIT 3
```
- **Observed (exit `0`):**
```text
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) ─── ✓ PARITY ACCEPTED ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=df7e632fd8115d71
```
Control with the old free `Var("secret_key")` exits `3` `E_CERT_V2_PRHL_REPLAY_FAILED` (`rw_itree_reject_uniform` failed to apply). The forged cert is unbound (`typed_ir_blake3` all zeros), replayed and accepted by both Rust and live Lean (`--both`).
- **Ground truth:** `reject_cond_dist(rs, k)` depends on its parameter `k` (TVD 1/2 if `reject_cond_dist(rs,k)=k`, or 1/4 under rejection-sampling semantics); `indep_reject_param(secret_key())` is not a public constant independent of the secret key. Replacing it with `uniform_accepted(0)` at loss 0 is false, so the certificate must be rejected.
- **Fix:** Tighten `is_indep_reject_param` in both Rust and Lean to permit only genuine fixed public domain constants (whitelisted zero/one/bits literals or explicitly declared public constants), not arbitrary closed `App`/`Const` symbols; reject unknown nullary opaque terms and all secret-derived names. Add duplicate parity tests for `App("secret_key",[])` and `Const(Sym(...))`.

---

### `EXT-GW5-80` — Critical — Forged V2 cert bypasses RT3-2-1 `$kp$` provenance guard using unbound free `sk$kp$1`; dual-certified by Rust + Lean

- **Category:** 2 (Forged certificate accepted) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-certcheck/src/game_ir.rs:35-62` (`valid_kp_assign` validates only `Assign` targets), `:235-310` (`validate_game_limits` never checks closedness/free variables or that every `$kp$` var in `Return` has a binding), plus `key_pair_meta`; Lean mirror `lean/ProofOven/Kernel/GameIr.lean:48-63,592-635`
- **Root cause:** `$kp$` provenance enforcement only checks variables that appear as assignment targets. A game may assign `pk$kp$1 := ProjFst(pke_keygen(seed))` while leaving `sk$kp$1` completely unbound/free in the `Return` expression. `key_pair_meta` then matches `pk$kp$1` + `sk$kp$1` by canonical name and accepts `rw_kem_encaps_decaps_roundtrip`, proving wrong-key decapsulation equals the shared secret at loss 0.
- **Repro cert:** `kp_free_bypass.cert.json` (`G_Mallory`: assigns only `pk$kp$1 = ProjFst(pke_keygen(seed))`; returns `kem_decaps(sk$kp$1, ProjFst(kem_encaps(pk$kp$1, 1)))`. `G_Alice`: same `pk$kp$1` assignment; returns `some(ProjSnd(kem_encaps(pk$kp$1, 1)))`; hop uses `rw_kem_encaps_decaps_roundtrip` loss 0).
```sh
oven verify-cert kp_free_bypass.cert.json --both  # EXIT 0
oven verify-cert kp_ctrl_id2.cert.json --both     # control free sk$kp$2: EXIT 3
```
- **Observed (exit `0`):**
```text
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) ─── ✓ PARITY ACCEPTED ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=39706d22ba085572
```
Control changing free `sk$kp$1` to `sk$kp$2` exits `3` `E_CERT_V2_PRHL_REPLAY_FAILED` (`rw_kem_encaps_decaps_roundtrip` failed). The forged cert is replayed and accepted by Rust and live Lean (`--both`).
- **Ground truth:** `sk$kp$1` is an unconstrained free symbol, not `ProjSnd` of the same `pke_keygen(seed)` call that produced `pk$kp$1`; decapsulating with an unrelated secret key does not return the same shared secret. A `$kp$`-tagged read must have a validated matching keygen assignment in scope for the same `<id>`, or be a declared game param/private input with proper provenance.
- **Fix:** Enforce complete `$kp$` binding discipline: collect all `$kp$` variables read in each game/return and require a matching validated `Assign` in the same game/scope (or reject unbound `$kp$` reads); validate both `pk$kp$<id>` and `sk$kp$<id>` derive from the same keygen expression, not merely existence of an assignment to one side. Mirror the exact free-variable/closedness check in Lean.

---

### `EXT-GW5-81` — Critical — Infoflow misses structural secret exponent used inside a helper function

- **Category:** 1 (False safe; sibling of `EXT-GW5-58`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1080,1227-1348` (`collect_secret_params_in_proto` scans only protocol AST; helper bodies not analyzed for structural exponent use)
- **Root cause:** Protocol `y = expo(x)` calls helper `fn expo(x) = G.g ^ x`. Because the `Pow` use lives in the helper body, `x` is never marked structural secret at protocol level; sending `x` in clear yields no infoflow finding. Direct inline `G.g ^ x` marks `x` secret and reports `E_INFOFLOW_SECRET_LEAK`. Distinct from `EXT-GW5-58` (which wraps the exponent argument in an identity call inside the protocol Pow expression).
- **Repro (`if_expo_fn3.oven`):**
```oven
level L2
algebra G : PrimeOrderGroup(secparam = 128)
fn expo(x: Z_q) -> G:
  return G.g ^ x
protocol ExposeViaFn(x: Z_q):
  threat malicious static (1-of-2, PPT)
  parties: A, B
  round 1:
    A:
      y = expo(x)
    A -> B: x
```
```sh
oven bake --no-lean --format json if_expo_fn3.oven      # EXIT 0
oven bake --no-lean --format json if_expo_direct3.oven   # control inline Pow: EXIT 3
```
- **Observed:** `if_expo_fn3` exit `0`, `ok:true`, `verdict:"NoClaims"`, `infoflow:{"ok":true,"secret_vars":[],"findings":[]}`. Inline control exits `3`, `infoflow.ok=false`, `E_INFOFLOW_SECRET_LEAK` on `x` to `A -> B`.
- **Ground truth:** `x` is used as a group exponent (a one-way hidden structural secret); the helper call does not make sending `x` safe.
- **Expected:** Structural secret-param inference must traverse user-helper call bodies/interprocedurally; send of `x` must yield `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Track parameter-to-expression dataflow through helper bodies when computing structural secret params (or transitively inline/analyze call sites), not just direct protocol AST.

---

### `EXT-GW5-82` — Critical — Builtin `declassify(...)` skips argument evaluation, hiding sink effects inside argument

- **Category:** 1 (False safe; sibling of `EXT-GW5-56`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2546-2558` (`declassify` returns before evaluating argument effects)
- **Root cause:** Call-by-value evaluation evaluates `leak(secret)` and executes its `output secret` sink before `declassify` receives the value. Infoflow treats builtin `declassify` as an immediate return without evaluating its argument expression, so the argument's sink effects disappear.
- **Repro (`if_declass_arg_sink2.oven`):**
```oven
level L2
fn leak(x: Bits(128)) -> Bits(128):
  output x
  return x
protocol DeclassArgSink(secret: Bits(128))
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      y = declassify(leak(secret))
    A -> B: 0
```
```sh
oven bake --no-lean --format json if_declass_arg_sink2.oven  # EXIT 3 (empty proof)
oven bake --no-lean --format json if_declass_arg_control.oven # control y=leak(secret)
```
- **Observed:** `if_declass_arg_sink2` infoflow `{"ok":true,"secret_vars":["secret"],"findings":[]}` (bake exit 3 only for `E_PROVER_EMPTY_PROOF`). Control `y = leak(secret)` reports `E_INFOFLOW_SECRET_LEAK` at `output` (`variable x`, sink `output`), infoflow.ok=false.
- **Expected:** Evaluate the `declassify` argument first with effects/taint; `leak(secret)`'s `output secret` is a real leak regardless of declassifying the return value.
- **Fix:** Evaluate arguments with effect collection before applying `declassify` semantics; only suppress marking the *return value* tainted/declassified, never skip argument sink evaluation.

---

### `EXT-GW5-83` — Critical — Protocol `LoopRound` analyzed once, missing loop-carried secret leak in later iteration

- **Category:** 1 (False safe) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1491-1513` (single-pass loop body analysis)
- **Root cause:** Infoflow analyzes a `round i in 1..=2` loop body once using initial state (`x = 0`), ignoring loop-carried assignments (`x = secret`) that affect later iterations. The second iteration executes `output x` with `secret`.
- **Repro (`if_loopround_carry4.oven`):**
```oven
level L2
protocol LoopCarryLeak(secret: Bits(128))
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  state: x = 0
  round i in 1..=2:
    A:
      output x
      x = secret
    A -> B: 0
```
```sh
oven bake --no-lean --format json if_loopround_carry4.oven  # infoflow ok:true, findings []
oven bake --no-lean --format json if_loopround_control3.oven # output secret control: E_INFOFLOW_SECRET_LEAK
oven roast run_loop3.oven --format plain                       # runtime outputs [0, secret]
```
- **Observed:** `if_loopround_carry4` exit `3` (`E_PROVER_EMPTY_PROOF`) but `infoflow:{"ok":true,"secret_vars":["secret","x"],"findings":[]}`. Runtime roast exits `0`, `Output: {A: {output: [0, 0x1234567890abcdef1234567890abcdef]}}`. Direct `output secret` control reports `E_INFOFLOW_SECRET_LEAK`.
- **Expected:** Iterate loop analysis to fixed point (or unroll small concrete ranges) so state assigned in iteration 1 taints `output x` in iteration 2; report `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Propagate loop-carried state across iterations (fixed-point on state maps or bounded unroll respecting loop bounds); do not assume one pass equals all iterations.

---

### `EXT-GW5-84` — Critical — Top-level `const G = 1:128` treated as verified EC generator; `G * secret` hides leak

- **Category:** 1 (False safe) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:743-782` (top-level consts absent from `ScopeEnv`; unbound identifier assumed EC generator for multiplication)
- **Root cause:** `const G = 1:128` is not inserted into the infoflow scope environment. Multiplying the unknown identifier `G * secret` is classified as group-generator multiplication (hiding), so a verbatim `1 * secret` plaintext leaks through multiplication undetected.
- **Repro (`if_const_mul_gen.oven`):**
```oven
level L2
const G = 1:128
protocol ConstMulLeak(secret: Bits(128)):
  threat malicious static (1-of-2, PPT)
  parties: A, B
  round 1:
    A:
      y = G * secret
    A -> B: y
```
```sh
oven bake --no-lean --format json if_const_mul_gen.oven      # EXIT 0, infoflow ok true
oven bake --no-lean --format json if_const_mul_control.oven  # literal 1:128 * secret: E_INFOFLOW_SECRET_LEAK
```
Runtime roast (`run_const.oven`): `y = 24197857200151252728969465429440056815`, `s = 0x1234567890abcdef1234567890abcdef`; `y` equals integer value of `s` (`1 * secret`).
- **Observed:** `if_const_mul_gen` exit `0`, `ok:true`, `verdict:"NoClaims"`, `infoflow:{"ok":true,"secret_vars":["secret"],"findings":[]}`. Literal control exits `3` with `E_INFOFLOW_SECRET_LEAK` on `y`.
- **Ground truth:** `G` is the numeric constant `1:128`; multiplication by it returns the secret unchanged.
- **Expected:** Resolve top-level/module constants in infoflow scope; only actual group algebra generators may hide via multiplication. Report `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Populate `ScopeEnv` with top-level/module consts (respecting scopes and shadows) and evaluate/const-fold them; never treat an unbound identifier as a trusted EC generator blindly.

---

### `EXT-GW5-85` — Critical — Tuple-stored closure loses sink effects

- **Category:** 1 (False safe; sibling of `EXT-GW5-26/27/36` map/function containers) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:784-799,2725-2739` (`Expr::Tuple` stores only evaluated labels, discards closure definition; tuple index extraction loses closure body)
- **Root cause:** Storing a closure in a tuple (`t = ((x) => { output secret; return 0 }, 0)`), extracting `f = t.0`, then calling `f` loses the closure body; infoflow never sees `output secret`. Runtime executes the closure and sink.
- **Repro (`if_tuple_closure2.oven`):**
```oven
level L2
protocol TupleClosureSink(secret: Bits(128))
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      t = ((x) => { output secret; return 0 }, 0)
      f = t.0
      y = f(0:128)
    A -> B: 0
```
```sh
oven bake --no-lean --format json if_tuple_closure2.oven   # infoflow ok true, findings []
oven test if_tuple_closure_test.oven --format plain        # runtime 1 PASSED, executes sink
```
- **Observed:** `if_tuple_closure2` exit `3` (`E_PROVER_EMPTY_PROOF`) but infoflow `{"ok":true,"secret_vars":["secret"],"findings":[]}`. Runtime `oven test` exits `0`, `1 PASSED` (`tuple stored closure executes sink and returns`).
- **Expected:** Track closure values through tuple constructors and tuple projections (`t.0`, indexing); calling `f` must execute closure effects and report `E_INFOFLOW_SECRET_LEAK` on `output secret`.
- **Fix:** Preserve closure bodies/functions in tuple/aggregate values and propagate them through projection/index operations; do not degrade closures to public labels in containers.

---

### `EXT-GW5-86` — Critical — Struct field typed `Secret(...)` not recognized as secret

- **Category:** 1 (False safe) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:3037-3059` (`is_secret_type` ignores struct field declarations/types)
- **Root cause:** A protocol parameter `v: Vault` where `struct Vault { inner: Secret(Bits(128)) }` is not treated as containing secret fields; `x = v.inner` is considered public and `A -> B: x` is not flagged. Direct `v: Secret(Bits(128))` control is flagged. Distinct from `EXT-GW5-55` (type alias to `Secret`).
- **Repro (`if_struct_secret_ty3.oven`):**
```oven
level L2
struct Vault:
  inner: Secret(Bits(128))
protocol StructSecretTy(v: Vault)
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      x = v.inner
    A -> B: x
```
```sh
oven bake --no-lean --format json if_struct_secret_ty3.oven    # infoflow ok true, findings []
oven bake --no-lean --format json if_struct_secret_control.oven # v: Secret(Bits): E_INFOFLOW_SECRET_LEAK
```
- **Observed:** `if_struct_secret_ty3` exit `3` (`E_PROVER_EMPTY_PROOF`) but infoflow `{"ok":true,"secret_vars":[],"findings":[]}`. Control with `v: Secret(Bits(128))` reports `E_INFOFLOW_SECRET_LEAK` (`secret_vars:["v","x"]`).
- **Expected:** `Vault.inner` declared `Secret(...)` is secret; reading `v.inner` and sending `x` must be flagged.
- **Fix:** Resolve struct definitions and field types in `is_secret_type`/taint propagation; treat a parameter of struct type containing `Secret` fields as carrying secret taint per field (and fail closed on field reads/writes accordingly).

---

### `EXT-GW5-87` — High — Keyspace entropy lost through `int()`/`bits()` conversions: 16-bit key scores 128 bits

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/keyspace.rs:1065,1740-1840` (`expr_entropy_val` returns `None` for non-user builtin calls such as `int`/`bits`, falling back to generic cipher key bits)
- **Root cause:** A 16-bit sampled key `k <-$ Bits(16)` converted via `ki = int(k); key = bits(ki, 128)` loses entropy tracking; keyspace falls back to AES-128 generic 128-bit key security instead of 16 bits.
- **Repro (`ks_int_bits.oven`):**
```oven
level L2
secparam lambda = 128
game Real:
  k <-$ Bits(16)
  ki = int(k)
  key = bits(ki, 128)
  m <-$ Bits(128)
  return AES128.encrypt(pt = m, key = key)
game Ideal:
  m <-$ Bits(128)
  return 0:128
theorem t_int_bits
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by admit("x") | loss: Adv(PRP(AES128))
```
```sh
oven estimate ks_int_bits.oven --format json        # EXIT 0, 128.0 b, MeetsTarget
oven estimate ks_int_bits_direct.oven --format json # control k || 0:112: EXIT 4, 16.0 b
```
- **Observed:** `ks_int_bits` exit `0`, `status:"MeetsTarget"`, `overall_provable_bits:128.0`, `meets_target:true`, component `Grover/KeySearch(AES-128)` (bottleneck `PRP(AES128)`). Control `key = k || 0:112` exits `4`, `16.0` bits, `meets_target:false`, `E_COMPLEX_BELOW_TARGET`.
- **Ground truth:** 16-bit sample yields only `2^16` possible keys; `int` then `bits(_,128)` is a bijective encoding preserving 16-bit entropy. AES-128 key size does not add entropy.
- **Expected:** Entropy tracking must propagate through `int()` and `bits()` conversions (preserving source sample entropy/min of source width and destination), yielding 16 bits/BelowTarget.
- **Fix:** Model builtins `int`, `bits`, casts/encodings as entropy-preserving/limited conversions (or evaluate concrete expr entropy) rather than returning `None` and falling back to generic cipher key bits; add parity tests.

---

### `EXT-GW5-88` — High — Unrelated algebra `order_bits` leaks into `DDH(Weak)`: 8 bits becomes 128 bits

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:74,414-470,4169-4175` (`RefineProfile.algebra_order_bits` is global, not keyed per algebra name)
- **Root cause:** Declaring a second unused algebra `Strong : PrimeOrderGroup(order_bits = 256)` sets a global `algebra_order_bits` that overrides the explicit `Weak` algebra (`secparam=8`) when estimating `DDH(Weak)`. The tool reports `PollardRho/GGM(256-bit)` and 128 target bits for an 8-bit group.
- **Repro (`algebra_scope_spoof.oven`):**
```oven
level L2
secparam lambda = 128
algebra Weak : PrimeOrderGroup(secparam = 8)
algebra Strong : PrimeOrderGroup(order_bits = 256)
game Real:
  return 0:128
game Ideal:
  return 0:128
theorem t_algebra_spoof
  assuming DDH(Weak)
  claim: Real ~= Ideal
  bound: Adv(DDH(Weak))
proof:
  Real ~> Ideal by admit("x") | loss: Adv(DDH(Weak))
```
```sh
oven estimate algebra_scope_spoof.oven --format json   # EXIT 0, 128.0 b, MeetsTarget
oven estimate algebra_scope_control.oven --format json # only Weak: EXIT 4, 8.0 b
```
- **Observed:** With unrelated `Strong`, exit `0`, `status:"MeetsTarget"`, `overall_provable_bits:128.0`, `meets_target:true`, component `PollardRho/GGM(256-bit)`, target `DDH(Weak)`. Control without `Strong` exits `4`, `8.0` bits, `PollardRho/GGM(secparam=8-bit)`.
- **Ground truth:** `DDH(Weak)` is over the 8-bit-order group (`secparam=8`), at most ~4–8 bits security; unrelated `Strong` must not affect it.
- **Expected:** Algebra parameters must be scoped per algebra name and assumption `DDH(Weak)` must use Weak's order only; report ≤8 bits/BelowTarget.
- **Fix:** Key algebra order/bit parameters by algebra identifier/name (and lexical scope), not a single global profile field; look up `Weak` for `DDH(Weak)`; reject ambiguous/missing per-algebra params.

---

### `EXT-GW5-89` — High — `PreimageResistance(SHA256/SHA512)` scored as collision resistance

- **Category:** 7 (Wrong bit-security) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/assumptions.rs:252-253` (`preimageresistance`/`secondpreimageresistance` aliased to `crhf`); `compiler/crates/proofoven-prover/src/estimator.rs:1136-1172`
- **Root cause:** Assumption formatting lowers `PreimageResistance(SHA-256/512)` to the `crhf` family, so estimator uses collision-search security (`2^(n/2)`) instead of preimage security (`2^n` classical). This understates preimage security and fails moderate targets.
- **Repro:** `preimage_sha256.oven` (`secparam lambda=256; assuming PreimageResistance(SHA256); refine target:192 bits`) and `preimage_sha512.oven` (`SHA512`, target `384 bits`).
```sh
oven estimate preimage_sha256.oven --format json
oven estimate preimage_sha512.oven --format json
```
- **Observed:** Both exit `4`, `BelowTarget`:
  - SHA256: `overall_provable_bits:128.0`, estimate `target_bits:192.0`, component `CollisionSearch(128-bit)`, `meets_target:false`.
  - SHA512: `overall_provable_bits:256.0`, estimate `target_bits:384.0`, component `CollisionSearch(256-bit)`, `meets_target:false`.
- **Ground truth:** Generic preimage resistance for an n-bit hash is ≈`2^n` classical (SHA-256 ~256 bits, SHA-512 ~512 bits; quantum Grover ~128/~256); collision security is ≈`2^(n/2)` (SHA-256 ~128 classical, SHA-512 ~256 classical). A 192-bit preimage target against SHA-256 should pass at 256 bits, not fail at 128.
- **Expected:** Keep `PreimageResistance`/`SecondPreimageResistance` distinct from `CRHF`/collision assumptions; estimator should report 256/512 classical preimage security and satisfy 192/384 targets (unless target exceeds bounds).
- **Fix:** Remove the `preimageresistance -> crhf` alias in assumption resolution; add native preimage/second-preimage estimator families with correct classical/quantum exponents and keep collision-resistance mapping only for CRHF.

---

### `EXT-GW5-90` — High — Reduction falsifier treats `Set` literals as weighted lists: duplicate set elements cause false BURNT

- **Category:** 3 (False BURNT / verified re-executed counterexample) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:1077,1088` (`eval_game_domain` maps `Expr::Set(xs)` with `xs.iter().map(...)`, retaining duplicates/order like a list/weighted distribution)
- **Root cause:** `Expr::Set(xs)` is evaluated as a raw list of elements rather than deduplicating per set semantics (`Value::Set` is deduplicated). `uniform({0,0,1})` is treated as probability mass `{0:2/3,1:1/3}`, so comparing to `uniform({0,1})` yields nonzero TVD and a verified BURNT, although both sets are `{0,1}` with uniform probability.
- **Repro (`red_dup_set.oven`):**
```oven
level L2
game G0:
  x <-$ uniform({0, 0, 1})
  return x
game G1:
  x <-$ uniform({0, 1})
  return x
theorem t_dup_set
  claim: G0 ~=_s G1
  bound: 0
```
```sh
oven attack --pillar reduction --format plain red_dup_set.oven   # EXIT 5
oven eval red_dup_set.oven 'list({0, 0, 1})' --format plain        # EXIT 0 -> [0, 1]
```
- **Observed (exit `5`):** `Verdict 🔥 BURNT (1 verified witness)`, `[RED-FINITE-TVD] ReductionCounterexample target t_dup_set`, `exact finite-domain TVD = 1/6 (0.1667) strictly exceeds claimed bound 0`, trace `Pr[T|Real]=2/3`, `Pr[T|Ideal]=1/2`. `oven eval list({0,0,1})` returns `[0, 1]`. Control where both games use `uniform({0,0,1})` exits `0` `NO ATTACK FOUND`.
- **Ground truth:** Set literals denote sets, not multisets; both games sample uniformly from `{0,1}`, so TVD is exactly `0`.
- **Expected:** Deduplicate `Expr::Set` elements (and restrict to finite unique values) before building the distribution; `t_dup_set` should be equivalent/bound-0 valid.
- **Fix:** For `Expr::Set`, evaluate elements and deduplicate (matching `Value::Set` semantics); only `Expr::List` should preserve duplicates/weighting. Use the same set normalization in both `uniform` and direct domain paths.

---

### `EXT-GW5-91` — Critical — OTP reuse bypass via ciphertext-derived expression (`len(c1) xor r`) treated as decryption exemption

- **Category:** 1 (False safe / missed nonce reuse) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:913-932` (`is_ciphertext_expr_of` returns true for any expression containing an identifier in `ct_bindings` for the sample, including arbitrary compound expressions)
- **Root cause:** The "decrypting a ciphertext produced with this pad is not reuse" exemption (`is_ciphertext_expr_of`) collects all identifiers recursively for any non-Ident/Slice/Field expression and returns true if *any* identifier is a ciphertext of that sample. `len(c1) xor r` contains `c1` (bound to ciphertext of `r`), so using `r` to mask `len(c1)` is dismissed as decryption, even though `len(c1)` is public and `r` is reused as a one-time pad.
- **Repro (`otp_fn_ct.oven`):**
```oven
level L2
fn otp_ct(m1: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  c2 = len(c1) xor r
  return (c1, c2)
```
```sh
oven check --format plain otp_fn_ct.oven    # EXIT 0
oven attack --format json otp_fn_ct.oven    # EXIT 0, ok:true
oven check --format plain otp_fn_ct_ctrl.oven # EXIT 5 E_TYPE_NONCE_REUSE
```
- **Observed:** `otp_fn_ct` `check` exit `0`, `0 error(s)`, `attack` exit `0`/`ok:true`, `bake --no-lean` exit `0` `NoClaims`. Control with `l = len(c1); c2 = l xor r` exits `5` `E_TYPE_NONCE_REUSE`: `one-time pad sampled via <-$ masks two distinct values ('m1' and 'l') in 'xor'`.
- **Ground truth:** `c1 = r xor m1`; `c2 = len(c1) xor r` masks public `len(c1)` with the same pad `r`, so `c1 xor c2 = m1 xor len(c1)` leaks `m1`. It is not a valid decryption of `c1` with `r`.
- **Expected:** Only a direct ciphertext value (or structurally valid decryption expression of the same sample) should be exempt; any new `xor` with the same pad must trigger `E_TYPE_NONCE_REUSE`.
- **Fix:** Restrict `is_ciphertext_expr_of` to direct identifiers/field/slice extraction of a ciphertext, not arbitrary expressions that merely mention one; require actual decryption/roundtrip pattern recognition and fail closed on compound expressions.

---

### `EXT-GW5-92` — Critical — OTP reuse bypass via any expression mentioning the pad (`(r & 0) xor r`)

- **Category:** 1 (False safe / missed nonce reuse) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:934-975` (`expr_mentions_same_sample` + `consume_otp_mask_binding` skip when `other_expr` syntactically contains any identifier bound to the same sample)
- **Root cause:** To allow Even-Mansour `P(x xor k) xor k`, the detector skips any second use where the other operand expression mentions the same sample. This is overbroad: `(r & 0) xor r` mentions `r` but is numerically just `r` (masking zero causes reuse and exposes the pad). Control replacing `r & 0` with `m1 & 0` is caught.
- **Repro (`otp_fn_same.oven`):**
```oven
level L2
fn otp_same(m1: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  c2 = (r & 0) xor r
  return (c1, c2)
```
```sh
oven check --format plain otp_fn_same.oven     # EXIT 0
oven attack --format json otp_fn_same.oven     # EXIT 0, ok:true
oven check --format plain otp_fn_same_ctrl.oven # EXIT 5 E_TYPE_NONCE_REUSE
```
- **Observed:** `otp_fn_same` check exit `0` `0 error(s)`, attack exit `0` `ok:true`. Control with `c2 = (m1 & 0) xor r` exits `5`: `one-time pad sampled via <-$ masks two distinct values ('m1' and 'm1 & 0') in 'xor'`.
- **Ground truth:** `r & 0 = 0`, so `c2 = r`; publishing `c2` reveals the pad, allowing immediate decryption of `c1`. The expression is not a valid key-whitening roundtrip, just plain reuse.
- **Expected:** Trigger `E_TYPE_NONCE_REUSE` on `c2 = (r & 0) xor r` and similar algebraic identities; only exempt genuine Even-Mansour `P(x xor k) xor k` patterns where the sample is used inside a nontrivial permutation/PRP call.
- **Fix:** Replace syntactic `expr_mentions_same_sample` skip with structural matching for the Even-Mansour shape (`xor` around a nontrivial function/permutation call whose input is `x xor r`) and evaluate/const-fold expressions that collapse to the pad; fail closed on other mentions.

---

### `EXT-GW5-93` — High — Type-alias field modulus ignored by ZK detector: fabricated `F_65537` witnesses and false UNSAT

- **Category:** 3 (False BURNT/fabricated witnesses; also false UNSAT reason) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:576-650` (`detect_circuit_prime_checked` recognizes only literal `Field(...)`/`Z_p`/`F_p` names/attrs, never resolves `TypeAlias` targets)
- **Root cause:** `type Small = Z_17` used on `zk_tx`/private params is not resolved before prime detection; the detector falls back to default `F_65537`. A circuit declared over `Z_17` is therefore analyzed over `F_65537`, producing fabricated dual-root witnesses or false UNSAT/over-constrained verdicts.
- **Repro A (`zk_alias_37.oven`):**
```oven
level L1
type Small = Z_17
zk_tx QuadAlias37(x: Small)
  private: (w: Small)
  require:
    w * w == 37
```
```sh
oven attack --pillar zk --format plain zk_alias_37.oven   # EXIT 5
```
- **Observed A (exit `5`):** `E_ZK_QUADRATIC_MULTIROOT` (`re-executed`) claims `w=13243` and `w=52294` satisfy `w^2 == 37 (mod 65537)`; AC4 says `QuadAlias37 (F_65537, 1 constraint) ... UNDER-CONSTRAINED`. Ground truth: `37 mod 17 = 3`, squares mod 17 are `{0,1,2,4,8,9,13,15,16}`, so `w^2 == 3 (mod 17)` has **no solution**.
- **Repro B (`zk_alias_43.oven`):** same alias with `w*w == 43`; exit `5`, AC4 reports `QuadAlias43 (F_65537, ...) ... OVER-CONSTRAINED UNSAT`. Ground truth: `43 mod 17 = 9`, roots `3` and `14` exist (direct `Field(17)` control `zk_direct_43.oven` reports `F_17` roots `3` and `14`).
- **Expected:** Resolve type aliases to `Z_17`/`Field(17)` before choosing the field; analyze both circuits modulo 17 with correct satisfiability/witnesses, not `F_65537`.
- **Fix:** Resolve `TypeAlias`/qualified type paths and attrs before prime detection; propagate resolved modulus from `zk_tx` parameter types/aliases; reject unresolved/conflicting modulus types rather than silently defaulting to 65537.

---

### `EXT-GW5-94` — High — Vacuous `small_lwe` target with maximal `error_bound` yields verified `KeyRecovery` witness for `s=0`

- **Category:** 3 (False BURNT / fabricated KeyRecovery witness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:5150-5245` (`audit_lwe` only rejects negative `error_bound`; trivial zero-secret check accepts any `error_bound` including `>= floor(q/2)`), `:5226` (`zero_s` check)
- **Root cause:** For modulus `q=101`, centered residues lie in `[-50,50]`; with `error_bound=50`, every possible secret `s ∈ Z_101` satisfies `||(A*s - b) mod q||_∞ <= 50`. The instance is vacuous, not a key-recovery attack. `audit_lwe` accepts `error_bound=50` (only negative rejected), tries `s=[0]`, verifies the vacuous inequality, and reports a re-executed `BRK-LWE-LATTICE` `KeyRecovery` witness with text "via lattice reduction" despite `Checked: 0 attack class(es)`.
- **Repro (`lwe_vacuous.json`):**
```json
{"kind":"small_lwe","label":"vacuous_lwe","a":[["1"]],"b":["50"],"q":"101","error_bound":"50"}
```
```sh
oven attack lwe_vacuous.json --format plain   # EXIT 5
```
- **Observed (exit `5`):** `ATTACK FOUND & VERIFIED`, `[BRK-LWE-LATTICE] Small-LWE secret recovered for target vacuous_lwe via lattice reduction`, witness `reexecuted_verified=true`, `recovered: s=[0x0]`, horizon `error_bound = 50`; `Checked: 0 attack class(es)`.
- **Ground truth:** The centered absolute distance of every residue mod 101 is ≤50, so any `s` satisfies the bound; no secret was recovered and no attack class ran. `error_bound=50` (≥ `floor(q/2)`) makes `small_lwe` unsatisfiable as a key-recovery problem.
- **Expected:** Reject vacuous LWE parameters (`error_bound < floor(q/2)`, ideally `< (q-1)/2`) as invalid/no-attack; do not emit a `KeyRecovery` witness for `s=0` unless it is uniquely determined (and only attribute to lattice reduction when search actually executed).
- **Fix:** Validate `error_bound < floor(q/2)` (and maybe require nonzero noise/secret constraints); if noise bound covers all residues, return invalid/`W_KEY_LWE_INVALID` not Burnt. Track actual searched classes and do not label trivial zero check as lattice reduction.

---

### `EXT-GW5-95` — Medium — VM/AST divergence: out-of-range `Byte` bitwise ops wrap in VM but error in AST

- **Category:** 6 / 4 (Engine-layer VM vs tree-walker divergence) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/vm.rs:3397-3456` (`Op::BitXor`/`BitAnd`/`BitOr` fast paths for `Byte op Int` mask `Int` with `& 0xFF`), `compiler/crates/proofoven-eval/src/eval.rs:10526` (`eval_bin_xor` strict path), `value.rs:277-297` (`as_u8` errors on out-of-range)
- **Root cause:** VM bitwise fast paths coerce `Int` to byte by masking `& 0xFF`, silently wrapping values >255. The AST/tree-walker uses `Value::as_u8()` and returns `Byte value out of range`. Calling the same function with an explicit default argument (`f(0)`) executes VM path, while omitting the argument (`f()`) executes AST path (or vice versa), changing result/test outcome.
- **Repro (`byte_xor_parity.oven`):**
```oven
level L0
fn f(dummy: Int = 0) -> Byte:
  b: Byte = 1
  i: Int = 300
  return b xor i

test "explicit default arg (VM path)":
  assert(f(0) == 45)

test "omitted default arg (AST path)":
  assert(f() == 45)
```
```sh
oven test --format plain byte_xor_parity.oven  # EXIT 1
oven eval byte_xor2.oven 'f(0)' --format plain # EXIT 0 -> 0x2d
oven eval byte_xor2.oven 'f()' --format plain  # EXIT 1 error out of range
```
- **Observed:** `oven test` exit `1`: explicit `f(0)` test ✓ PASS; omitted `f()` ✗ FAIL `Byte value out of range: 300 is not in 0..=255`. `oven eval f(0)` -> `0x2d` exit0; `oven eval f()` -> same range error exit1.
- **Ground truth:** Both calls should have identical semantics. Either both reject out-of-range `300` for Byte XOR, or both agree on a documented wrapping rule; currently VM silently wraps `300 & 0xFF = 44`, `1 xor 44 = 45`, AST errors. This can make tests pass/fail depending on invocation path/codegen.
- **Expected:** VM fast paths must enforce the same range checks / width rules as AST `eval_bin_*`; remove `&0xFF` masking for `Byte op Int` (use checked conversion or route out-of-range to fallback error) so VM/AST parity holds.
- **Fix:** Match VM op semantics to `Value::as_u8` strict conversion (or update both layers consistently); add differential fuzz/parity tests for Byte/Int/Field bitwise and shift ops across >255/negative/overflow inputs.

---

### `EXT-GW5-96` — Critical — Simulator secret-escape guard bypassed via block-bodied lambda assignment

- **Category:** 1 (False PROOFED / hidden invalid simulator) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:7126-7152` (`scan_expr_for_secret_escapes` only scans `Stmt::Return(Some(e)) | Stmt::Expr(e)` in `LambdaBody::Block`, missing `Stmt::Assign`), `compiler/crates/proofoven-ir/src/adequacy.rs:899-969` (no `Expr::Ident` arm for bare honest-party variables)
- **Root cause:** A simulator closure block can assign an honest-party private coin/state to a local (`y = a`) and return only `y`; the secret-escape scanner inspects the `return y` expression but not the assignment RHS. `E_PROVER_SECRET_ESCAPE` never sees `a`, while the adequacy gate also misses bare honest-party identifiers. The simulator therefore reads honest private state and the simulation theorem is `PROOFED` instead of Burnt.
- **Repro (`sim_lambda_thm.oven`):**
```oven
level L2
algebra G : PrimeOrderGroup(secparam = 128)
functionality F:
  parties: A, B
  leakage: none: Nat
  on input(A, Msg(x)):
    deliver(B, x)
protocol P:
  parties: A, B
  round 1:
    A:
      a <-$ Z_q
      A = G.g ^ a
    A -> B: A
simulator Sim_A for P realizing F:
  x <-$ G
  output x
simulator Sim_B for P realizing F:
  f = (x) => {
    y = a
    return y
  }
  out = f(0)
  output out
theorem t
  threat semi-honest static (1-of-2, PPT)
  claim: P realizes F
  bound: 0
proof:
  case corrupt(A) using Sim_A:
    by stat_tvd (x)
  case corrupt(B) using Sim_B:
    by stat_tvd (x)
```
```sh
oven bake --no-lean --format plain sim_lambda_thm.oven  # EXIT 0 PROOFED
oven bake --no-lean --format plain sim_direct_thm.oven  # direct `y = a`: EXIT 5 BURNT
```
- **Observed:** Lambda-wrapped version exits `0`, `== ProofOven Bake [◌ PROOFED] ==`, `Stage 3 ... 1 theorem(s) → PROOFED`; no `E_PROVER_SECRET_ESCAPE`. Direct control exits `5`, `BURNT`, `[E_PROVER_SECRET_ESCAPE] secret escape in 'corrupt(B) / simulator Sim_B': 'a' references honest party private state/coin` at `y = a`.
- **Ground truth:** Lambda wrapping preserves the read of honest party `A`'s private sample `a`; simulator `Sim_B` must not access it. Expected `E_PROVER_SECRET_ESCAPE`/Burnt.
- **Fix:** Scan all statements inside lambda bodies (`Assign`, `If`, loops, etc.) recursively for secret escapes, and add bare honest-party variable identifiers in adequacy checks; do not accept `PROOFED` if any secret-escape candidate is hidden in an assignment.

---

### `EXT-GW5-97` — Critical — Helpers containing `assert`/`verify` treated as pure; dead-code elimination proves false perfect equivalence at loss 0

- **Category:** 1 (False PROOFED / false perfect equivalence) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:1765-1795` (`stmts_are_directly_impure` checks only condition expressions of `Verify`/`Assert`, never marks statement effectful), `:2150` (`is_pure_expr_with_params` treats unknown user calls as pure unless in `effect_params`), `:2512` (`eliminate_dead_assigns` drops dead "pure" call)
- **Root cause:** A helper with `assert(x != 0, ...)` or `verify ... else abort` aborts for some inputs, so calling it is effectful. `collect_impure_fns` fails to add such helpers to `effect_params`; canonicalization then eliminates `y = check(x)` as a dead pure assignment, erasing the abort distribution. `Real` (aborts with prob 1/2) becomes identical to `Ideal` (never aborts), yielding zero-loss `PROOFED`.
- **Repro (`game_assert_half.oven`):**
```oven
level L2
fn check(x: Bits(1)) -> Bits(1):
  assert(x != 0:1, "zero")
  return x
game Real:
  x <-$ Bits(1)
  y = check(x)
  return 0:1
game Ideal:
  x <-$ Bits(1)
  return 0:1
theorem t_assert_half
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by egg ()
```
```sh
oven bake --no-lean --format plain game_assert_half.oven        # EXIT 0 PROOFED
oven bake --no-lean --format plain game_sample_control.oven     # sample helper impure: EXIT 5 BURNT
oven test --format plain game_assert_rt.oven                    # runtime assert zero FAIL
```
- **Observed:** `game_assert_half` exits `0`, `== ProofOven Bake [◌ PROOFED] ==`, `✓ verified Real ~> Ideal by egg | loss: 0`, Stage 5 `✓ MEETS TARGET · Perfect-IT`. Helper with `z <-$ Bits(128)` control exits `5` with `E_PROVER_REWRITE_FAIL` (`direct game lowering failed to equate Real and Ideal`). Helper with `verify x != 0:1 else abort("zero")` (`game_assert_half_control.oven`) also exits `0` `Proofed`. Runtime `check(0:1)` test exits `1` `assertion failed: zero`.
- **Ground truth:** `x <-$ Bits(1)` hits `0` with probability 1/2; `Real` aborts with probability 1/2 while `Ideal` never aborts, so `Real ~= Ideal` with loss 0 is false. The aborting call must not be eliminated as dead pure code.
- **Expected:** Mark any helper containing `assert`/`verify ... abort` (or aborting control effect) as impure/effectful; preserve call in canonicalization and reject zero-loss equivalence (`E_PROVER_REWRITE_FAIL`/Burnt).
- **Fix:** Classify `Stmt::Assert`/`Verify`/abort-capable expressions as observable effects in `collect_impure_fns`; add such callees to `effect_params`; never dead-code-eliminate calls to abort-capable helpers. Apply to nested calls/helpers too.

---

### `EXT-GW5-98` — High — Assumption-game keyspace cap misses `Z_q`/`uniform(2^16)`: 16-bit PRF key scores 128 bits `MeetsTarget`

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:5225-5330` (`sample_dist_key_bits` only accepts `Expr::Ident` named `z<digits>` and does not resolve `Z_q` through numeric env or numeric `uniform(n)`), compare `keyspace.rs:628-690` (`dist_bits` handles both)
- **Root cause:** Assumption-game keyspace introspection uses a separate helper that fails to resolve `k <-$ Z_q` (with `q = 2^16`) or `k <-$ uniform(2^16)`. It returns no cap, so the `PRF` assumption retains generic 128-bit security despite a 16-bit sampled keyspace.
- **Repro (`assump_zq2.oven`):**
```oven
level L2
secparam lambda = 128
const q = 2^16
assumption PRF:
  game Real:
    k <-$ Z_q
    return k
  game Ideal:
    k <-$ Z_q
    return k
game Real:
  return 0:128
game Ideal:
  return 0:128
theorem t_zq
  assuming PRF
  claim: Real ~= Ideal
  bound: Adv(PRF)
proof:
  Real ~> Ideal by egg ()
```
```sh
oven estimate --format plain assump_zq2.oven     # EXIT 0 MEETS TARGET, 128.0 b
oven estimate --format plain assump_bits16b.oven # control Bits(16): EXIT 4, 16.0 b
oven estimate --format plain assump_uniform.oven # uniform(2^16): EXIT 0, 128.0 b
```
- **Observed:** `assump_zq2` exit `0`, `✓ MEETS TARGET`, `Provable: 128.0 b`, component `PRF GenericSymmetric/Grover 128.0/64.0`. Control with `Bits(16)` exits `4`, `BELOW TARGET`, `Provable: 16.0 b / 8.0 b`, component annotated `[assumption game keyspace cap]`. `uniform(2^16)` variant also exit `0`, 128 bits.
- **Ground truth:** `Z_q` with `q=2^16` has 2^16 possible keys (16 bits entropy); `uniform(2^16)` likewise. A PRF assumption over that key distribution is capped at ≤16 bits classical/8 quantum.
- **Expected:** Apply the same keyspace cap as `Bits(16)`/`dist_bits`, yielding 16.0/8.0 bits and `BelowTarget` exit 4 (or fixed assumption parameter diagnostics).
- **Fix:** Share keyspace `dist_bits` with estimator assumption-game introspection; resolve numeric environment constants (`q`) and support `Z_q`/`uniform(n)`/range domains consistently; add parity tests.

---

### `EXT-GW5-99` — Critical — Infoflow ignores `using` clause expressions of call nodes, hiding evaluated sinks

- **Category:** 1 (False safe / false `infoflow.ok:true`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2545` (`Expr::Call { callee, args, .. }` discards `using`), `:1251` (`collect_secret_params_in_expr` also discards `using`); `eval_expr_val` never evaluates `using` values
- **Root cause:** The parser/evaluator evaluates `Expr::Call.using` expressions call-by-value before invoking the function, but the infoflow evaluator's `Expr::Call` pattern uses `..` and skips `using` entirely. Sinks/taint inside `using` expressions (e.g., `myfn(using H = leak(secret))(1:128)`) are invisible.
- **Repro (`if_using3_nothreat.oven`):**
```oven
level L2
fn leak(x: Bits(128)) -> Bits(128):
  output x
  return x
fn myfn(x: Bits(128)) -> Bits(128):
  return x
protocol UsingSink(secret: Bits(128))
  parties: A, B
:
  round 1:
    A:
      y = myfn(using H = leak(secret))(1:128)
    A -> B: 0
```
```sh
oven bake --no-lean --format json if_using3_nothreat.oven  # EXIT 0, infoflow ok true
oven bake --no-lean --format json if_using_ctrl_nothreat.oven # control y=leak(secret): EXIT 3
oven test --format plain if_using_abort.oven                # runtime abort BOOM_EVALUATED
```
- **Observed:** `if_using3_nothreat` exit `0`, `ok:true`, `verdict:"NoClaims"`, `infoflow:{"ok":true,"findings":[]}`. Control `y = leak(secret)` exits `3`, `infoflow.ok:false`, `E_INFOFLOW_SECRET_LEAK` at `output` (`variable x`). Runtime test `myfn(using H = boom(...))` fails with `abort: BOOM_EVALUATED`, confirming `using` args execute.
- **Ground truth:** `leak(secret)` in the `using` clause executes `output secret` before `myfn` runs, so the protocol leaks `secret`.
- **Expected:** Evaluate all `using` expressions with effects/taint (and include them in structural secret inference) before applying the callee; report `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Pattern-match `using` in `Expr::Call` during infoflow evaluation/taint collection and evaluate each `using` value like positional/named arguments; add `using` traversal to `collect_expr_idents`/secret-param inference.

---

### `EXT-GW5-100` — Critical — Infoflow fixed-point loop analysis caps at 4 iterations without convergence; taint on iteration 5 missed

- **Category:** 1 (False safe / false `infoflow.ok:true`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:11` (`const MAX_LOOP_FIXPOINT_ITERS: usize = 4;`), loops `:1744,1779,1819` iterate at most 4 times with no non-convergence check before final emission
- **Root cause:** `Stmt::For`/`While`/`Loop` run a bounded four-iteration fixpoint. A chain of assignments `x0 = x1; ...; x5 = secret` inside `for i in 0..6` needs 5 iterations for `x0` to become tainted. After 4 iterations `iter_env` still has `x0` public; the final effect pass uses that stale environment and misses `output x0`. Distinct from `EXT-GW5-83` (`ProtoStmt::LoopRound` single-pass), this is the `Stmt::For/While/Loop` fixpoint path.
- **Repro (`if_loop5.oven`):**
```oven
level L2
protocol ChainLeak(secret: Bits(128)):
  threat malicious static (1-of-2, PPT)
  parties: A, B
  round 1:
    A:
      x0 = 0
      x1 = 0
      x2 = 0
      x3 = 0
      x4 = 0
      x5 = 0
      for i in 0..6:
        x0 = x1
        x1 = x2
        x2 = x3
        x3 = x4
        x4 = x5
        x5 = secret
      output x0
    A -> B: 0
```
```sh
oven bake --no-lean --format json if_loop5.oven        # EXIT 0, infoflow ok true, findings []
oven bake --no-lean --format json if_loop5_control.oven # direct output secret: EXIT 3
oven test --format plain loop_test.oven                 # runtime 1 PASSED (x0==secret)
```
- **Observed:** `if_loop5` exit `0`, `ok:true`, `verdict:"NoClaims"`, `infoflow:{"ok":true,"secret_vars":["secret","x1","x2","x3","x4","x5"],"findings":[]}`; `x0` remains absent/public. Direct `output secret` control exits `3` with `E_INFOFLOW_SECRET_LEAK`. Runtime test `loop_test.oven` exits `0`, `✓ 1 PASSED: chain propagates secret after 5 iterations (x0 == secret after 0..6 loop)`.
- **Ground truth:** Loop executes 6 iterations; after iteration 5, `x0` carries `secret`, so `output x0` leaks it.
- **Expected:** Run fixed-point analysis until convergence (with monotone widening/no cap) or fail closed/report non-convergence when the iteration cap is reached; `output x0` must be tainted and yield `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** Iterate monotone taint flow to fixed point (taint lattice height is finite), or at minimum if cap is reached mark analysis inconclusive/fail closed and include all tainted vars before emission; test chains requiring >4 rounds and nested loops.

---

### `EXT-GW5-101` — Critical — Forged V2 cert bypasses `$kp$` key-pair provenance via keygen-argument mutation between assignments; dual-certified by Rust + Lean

- **Category:** 2 (Forged certificate accepted) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-certcheck/src/game_ir.rs:35-62` (`valid_kp_assign` checks canonical projection only), `:269-312` (`validate_game_limits` stores `kp_keygens: BTreeMap<&str, &CryptoExpr>` and compares only syntactic keygen App AST, no SSA/value equality on its free-variable arguments); `crypto_expr.rs:737-749,791-798` (`key_pair_meta` only checks canonical `$kp$` names, shared by KEM/TDP/Paillier/ElGamal/GM rules); Lean mirror `lean/ProofOven/Kernel/GameIr.lean:50-63,592-618`
- **Root cause:** Both `pk$kp$1 := ProjFst(pke_keygen(seed))` and `sk$kp$1 := ProjSnd(pke_keygen(seed))` use the *same syntactic keygen expression*, so the AST-equality check passes. Between the assignments the game mutates `seed = 0`; `pk` therefore derives from `pke_keygen(seed₀)` while `sk` derives from `pke_keygen(0)`, i.e. from two different keygen evaluations. `key_pair_meta` still treats them as a valid pair and `rw_kem_encaps_decaps_roundtrip` proves false zero-loss equivalence.
- **Repro cert:** `kp_mutated_seed.cert.json` (both games: sample `seed: Bits(128)`; assign `pk$kp$1 = ProjFst(pke_keygen(seed))`; assign `seed = 0`; assign `sk$kp$1 = ProjSnd(pke_keygen(seed))`. `G_Mallory` returns `kem_decaps(sk$kp$1, ProjFst(kem_encaps(pk$kp$1,1)))`; `G_Alice` returns `some(ProjSnd(kem_encaps(pk$kp$1,1)))`; hop uses `rw_kem_encaps_decaps_roundtrip`, loss 0.)
```sh
oven verify-cert kp_mutated_seed.cert.json --format plain          # EXIT 0
oven verify-cert kp_mutated_seed.cert.json --both --format plain   # EXIT 0
oven verify-cert kp_clean.cert.json --format plain                # control unmutated: EXIT 0 (valid baseline)
oven verify-cert kp_conflict.cert.json --format plain             # control different keygen AST: EXIT 3
```
- **Observed:** Rust-only exit `0`, `✓ ACCEPTED (ProofCertificateV2 · Rust-Checked)`, digest `4e00727de14afb83...`. `--both` exit `0`:
```text
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=4e00727de14afb83
```
Clean unmutated-seed control is accepted (valid baseline). Conflict control with `pke_keygen(other)` exits `3` `E_CERT_V2_INVALID_GAME_IR`: `game G_Alice has conflicting keygen expressions for $kp$1`. The checker catches syntactically different keygen ASTs but not same-AST argument mutation.
- **Ground truth:** `seed` is overwritten between the two derivations, so `pk$kp$1` and `sk$kp$1` are projections of different keygen evaluations and do not form a valid key pair. The rewrite `kem_decaps(sk, fst(kem_encaps(pk,r))) = some(snd(kem_encaps(pk,r)))` is invalid; the certificate must be rejected.
- **Fix:** Require key-pair provenance over the evaluated keygen call/value, not AST text: freeze SSA values of keygen arguments, forbid writes/reassignments to free variables of the keygen expression between `pk$kp$<id>` and `sk$kp$<id>` assignments (or emit explicit keygen-result IDs), and compare evaluated identities/symbol versions in both Rust and Lean. Apply to all `key_pair_meta`-guarded rewrite rules.

---

### `EXT-GW5-102` — Critical — Infoflow ignores `Stmt::Recv` source expression and binds target public

- **Category:** 1 (False safe / false `infoflow.ok:true`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1676-1680` (`Stmt::Recv` always binds pattern to `FlowVal::public()`, never evaluates `source`)
- **Root cause:** Runtime `eval_stmt_recv` evaluates the source expression and copies its value, but infoflow binds the receive target as public and ignores the source entirely. Therefore `x <- secret` loses secret taint, and sinks inside the source (`y <- leak(secret)`) are never evaluated.
- **Repro (`recv_leak.oven`):**
```oven
level L2
protocol RecvLeak(secret: Bits(128)):
  threat malicious static (1-of-2, PPT)
  parties: A, B
  round 1:
    A:
      x <- secret
    A -> B: x
```
```sh
oven bake --no-lean --format json recv_leak.oven              # EXIT 0, infoflow ok true
oven bake --no-lean --format json recv_direct_control.oven     # x = secret control: EXIT 3
oven test --format plain recv_test.oven                         # runtime copies secret: PASS
```
- **Observed:** `recv_leak` exit `0`, `ok:true`, `verdict:"NoClaims"`, `infoflow:{"ok":true,"secret_vars":["secret"],"findings":[]}`. Sink variant `recv_sink.oven` (`y <- leak(secret)` where `leak` outputs its arg) also exits `0`, infoflow ok true, findings `[]`. Control `x = secret` exits `3` with `E_INFOFLOW_SECRET_LEAK`. Runtime test `x <- secret; return x` passes, confirming source value is copied.
- **Ground truth:** `x <- secret` copies the secret into `x`; sending `x` leaks it. `y <- leak(secret)` executes `output secret`.
- **Expected:** Evaluate `source` with current pc/effects, bind pattern to its taint, and report `E_INFOFLOW_SECRET_LEAK`.
- **Fix:** In infoflow `Stmt::Recv`, evaluate the source expression with effects/taint before binding the destination pattern; propagate FlowVal/taint to pattern bindings and collect sink effects from source.

---

### `EXT-GW5-103` — Critical — Simulator secret-escape scan ignores `using` clause expressions

- **Category:** 1 (False PROOFED / invalid simulator) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:6965` (`Expr::Call { callee, args, .. }` drops `using` in secret-escape scan); mirror gap `compiler/crates/proofoven-ir/src/adequacy.rs:929-934`
- **Root cause:** `scan_expr_for_secret_escapes` traverses callee/args but ignores `Expr::Call.using` expressions. A simulator can read honest-party private `a` inside `helper(using H = a)(0)`; the scan sees only `helper(0)` and misses the escape, yielding `PROOFED` while direct `out = a` is Burnt.
- **Repro (`sim_using_escape.oven`):**
```oven
level L2
algebra G : PrimeOrderGroup(secparam = 128)
functionality F:
  parties: A, B
  leakage: none: Nat
  on input(A, Msg(x)):
    deliver(B, x)
protocol P:
  parties: A, B
  round 1:
    A:
      a <-$ Z_q
      A = G.g ^ a
    A -> B: A
fn helper(x: Bits(128)) -> Bits(128):
  return x
simulator Sim_A for P realizing F:
  x <-$ G
  output x
simulator Sim_B for P realizing F:
  out = helper(using H = a)(0:128)
  output out
theorem t
  threat semi-honest static (1-of-2, PPT)
  claim: P realizes F
  bound: 0
proof:
  case corrupt(A) using Sim_A:
    by stat_tvd (x)
  case corrupt(B) using Sim_B:
    by stat_tvd (x)
```
```sh
oven bake --no-lean --format plain sim_using_escape.oven    # EXIT 0 PROOFED
oven bake --no-lean --format json sim_using_control.oven    # direct out = a: EXIT 5 BURNT
oven test --format plain using_eval_test2.oven               # using arg evaluated: assertion
```
- **Observed:** `sim_using_escape` exit `0`, `== ProofOven Bake [◌ PROOFED] ==`, Stage 3 `1 theorem(s) → PROOFED`, no diagnostics. Direct control exits `5`, `Burnt`, `[E_PROVER_SECRET_ESCAPE]` `'a' references honest party private state/coin`. Runtime test `helper(using H = boom(secret))(0)` fails with `assertion failed: USING_EVALUATED`, proving `using` args are evaluated.
- **Ground truth:** `using H = a` evaluates `a`, reading honest party `A`'s private sample; simulator `Sim_B` must not access it.
- **Expected:** `E_PROVER_SECRET_ESCAPE`/Burnt; scan `using` expressions in simulator/reduction/proof expressions and adequacy isolation.
- **Fix:** Traverse `Expr::Call.using` in `scan_expr_for_secret_escapes` and adequacy checks (including nested calls); treat secret reads in `using` exactly like positional/named argument reads.

---

### `EXT-GW5-104` — Critical — Helper wrapping effectful adversary/oracle method call treated pure; dead/reorder canonicalization proves false equivalence

- **Category:** 1 (False PROOFED / unsound game canonicalization) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:1701-1720,1765-1820` (`collect_impure_fns`/`expr_is_directly_impure` misses dotted method calls), `:2150-2215` (`is_pure_expr_with_params` trusts `effect_params` only)
- **Root cause:** Direct adversary/oracle calls `A.guess(...)` are modeled as effectful, but a user helper `fn call_adv(A,m) = A.guess(m)` is classified as pure because `expr_is_directly_impure` doesn't propagate through dotted method calls in helper bodies. Dead-call elimination/canonicalization then removes or reorders stateful adversary queries, proving invalid equivalences at loss 0.
- **Repro (`helper_adv_dead.oven`):**
```oven
level L2
fn call_adv(A, m):
  return A.guess(m)
module M:
  game L(A):
    x = call_adv(A, 0)
    return 0
  game R(A):
    return 0
  theorem t_helper_dead
    claim: L ~= R
    bound: 0
  proof:
    L ~> R by egg | loss: 0
```
```sh
oven bake --no-lean --format json helper_adv_dead.oven       # EXIT 0 Proofed
oven bake --no-lean --format json direct_adv_dead.oven       # direct A.guess: EXIT 5 Burnt E_PROVER_REWRITE_FAIL
oven bake --no-lean --format json helper_adv_reorder.oven    # swapped order via helper: EXIT 0 Proofed
oven bake --no-lean --format json direct_adv_reorder.oven    # direct reorder: EXIT 5 Burnt
```
- **Observed:** `helper_adv_dead` exit `0`, `ok:true`, `verdict:"Proofed"`, proof chain `✓ verified L ~> R by egg | loss: 0`; only warning unlinked games. Direct `A.guess(0)` control exits `5`, `Burnt`, `E_PROVER_REWRITE_FAIL`. Helper-wrapped swapped order also exits `0` Proofed; direct reorder exits `5` Burnt.
- **Ground truth:** `A.guess` is stateful/oracle effect; adversary calls cannot be dropped or reordered. Wrapping in a helper preserves effectfulness.
- **Expected:** Mark helpers calling adversary/oracle methods as effectful transitively (`effect_params`); preserve calls in canonicalization and reject dead/reordered equivalence (`E_PROVER_REWRITE_FAIL`).
- **Fix:** Extend `expr_is_directly_impure`/`collect_impure_fns` to detect dotted method calls on adversary/oracle/stateful handles and propagate impurity through helper call graph (fixed point over user fns), not only syntactic direct calls.

---

### `EXT-GW5-105` — Critical — Default `oven attack` / `--pillar all` skips trace-equivalence pillar, hiding verified distinguisher

- **Category:** 4 (Hidden uncertainty / false `NO ATTACK FOUND`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:9477` (`run_equiv` matches only `"equiv" | "equivalence" | "trace-equiv"`, not `"all"`), `:9390` default `pillar_norm = "all"`
- **Root cause:** `oven attack` defaults to `pillar_norm = "all"` and reports `Checked: 4 attack class(es)`, but `run_equiv` is only dispatched for explicit equiv spellings, not `"all"`. A protocol containing a clearly distinguishable `diff(0,1)` returns exit `0` `NO ATTACK FOUND`, while `--pillar equiv` finds and re-executes a distinguisher (exit 5).
- **Repro (`diff_output.oven`):**
```oven
level L1
protocol DiffOutput
  parties: Alice, Bob
:
  round 1:
    Alice:
      output diff(0, 1)
```
```sh
oven attack --format plain diff_output.oven        # EXIT 0 NO ATTACK FOUND
oven attack --pillar equiv --format plain diff_output.oven # EXIT 5 DISTINGUISHED
```
- **Observed:** Default attack exit `0`, `Result NO ATTACK FOUND WITHIN MODEL`, `Checked: 4 attack class(es)`, pillar `all`. `--pillar equiv` exit `5`: `✗ DiffOutput — DISTINGUISHED (reexecuted_verified=true, nodes=1)`, `Equality test ax_0 == 0 evaluates to true on Left but false on Right`.
- **Expected:** `--pillar all`/default must include the equivalence/trace pillar, or explicitly state it was skipped/unmodeled and fail closed rather than claiming `NO ATTACK FOUND`.
- **Fix:** In `run_equiv`, dispatch when `pillar_norm == "all"` (or central pillar registry enumerates all pillars for `all`); include equiv in `Checked` count and horizon receipt; add default-vs-explicit parity test.

---

### `EXT-GW5-106` — High — RSA assumption ignores exponent `e`: `RSA(bits=3072, e=1)` scores 128 bits `MeetsTarget`

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:4246-4295` (`FactoringRsa` uses only modulus bits), `assumption_resolve.rs` records named `e` in `named_params` but no exponent validation
- **Root cause:** RSA estimator uses only `bits`/modulus size and ignores exponent parameter `e`. With `e=1`, RSA inversion `y=x^1 (mod N)` is trivially inverted (`x=y`), advantage 1/0 bits, yet report uses GNFS 3072-bit estimate 128 bits.
- **Repro (`rsa_e1_3072.oven`):**
```oven
level L2
secparam lambda = 128
game Real:
  return 0:128
game Ideal:
  return 0:128
theorem t_rsa_e1_3072
  assuming RSA(bits=3072, e=1)
  claim: Real ~= Ideal
  bound: Adv(RSA(bits=3072, e=1))
proof:
  Real ~> Ideal by admit("x") | loss: Adv(RSA(bits=3072, e=1))
```
```sh
oven estimate --format json rsa_e1_3072.oven   # EXIT 0 MeetsTarget 128 b
```
- **Observed:** exit `0`, `status:"MeetsTarget"`, `overall_provable_bits:128.0`, target 128, bottleneck `RSA(3072,1)`, component `GNFS(3072)` / assumption `RSA(3072,1)`.
- **Ground truth:** For `RSA(bits,e)` as in stdlib `RSA(N,e)`, `y=x^e mod N`, inversion oracle `B`; `e=1` gives `y=x` and trivial inversion advantage 1 (0 bits). More generally small/trivial `e` must not inherit GNFS modulus security; exponent validation/cap is required.
- **Expected:** Validate/derive security from exponent: reject `e=1` (or score 0 bits/BelowTarget), handle `e=3`/small exponents with appropriate assumption semantics, and cap by exponent-related trivial attacks.
- **Fix:** Parse/resolve `e` in RSA assumption, reject invalid/trivial exponents (`e<=1`, `gcd(e,phi)` not modeled), score `e=1` at 0 bits or error, and document exponent handling for standard RSA assumptions.

---

### `EXT-GW5-107` — High — EUF_CMA on 8-bit-tag MAC scores 128 bits (tag-width cap missing)

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/assumption_resolve.rs:660-663` (only hash return widths collected into `hash_out_types`), `estimator.rs:1470-1530,4754-4840` (user-defined symmetric branch generic 128 bits)
- **Root cause:** For user-defined MAC schemes, the estimator does not derive a cap from the tag/verification output width. A MAC whose `tag`/`verify` type is `Bits(8)` has only 256 possible tags, so EUF_CMA advantage is at least ~2^-8, but the assumption retains generic AES-128-style 128-bit security.
- **Repro (`mac_tag8.oven`):**
```oven
level L2
import std.notions.EUF_CMA
module TinyTag(secparam lambda = 128):
  fn H8(x: Bits(128)) -> Bits(8):
    return x[0:1]
  scheme WeakMAC is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(8):
      return H8(k xor m)
    verify(k: Bits(128), m: Bits(128), t: Bits(8)) -> Bool:
      return t == H8(k xor m)
  theorem weak_mac_euf
    assuming EUF_CMA(WeakMAC)
    claim: WeakMAC is EUF_CMA
    bound: Adv(EUF_CMA(WeakMAC))
  proof:
    WeakMAC ~> Ideal by admit("x") | loss: Adv(EUF_CMA(WeakMAC))
  refine weak_mac_euf:
    target: classical 64 bits
```
```sh
oven estimate --format json mac_tag8.oven   # EXIT 0 MeetsTarget 128 b
```
- **Observed:** exit `0`, `ok:true`, `status:"MeetsTarget"`, `overall_provable_bits:128.0`, `target_bits:64.0`, `meets_target:true`, component `EUF_CMA(WeakMAC)` estimator `GenericSymmetric/Grover`; only warnings `W_ADMIT_HOP` and `W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE`.
- **Ground truth:** Any MAC with 8-bit tag has 256 possible tags; a one-query forgery guess succeeds with probability 1/256 (~8 bits), so EUF_CMA security ≤8 bits classical, not 128. A 64-bit target must fail.
- **Expected:** Cap EUF_CMA/PRF/PRP/etc. user-scheme assumptions by output/tag/state width parsed from scheme signatures; report ≤8 bits (and ≤4 quantum), exit `BelowTarget`.
- **Fix:** Extend output-width extraction to all scheme methods (`tag`, `verify`, `keygen`/outputs) and apply tag-width caps to EUF_CMA (and similar MAC/signature/PRF assumptions); reject/warn on missing widths rather than defaulting to 128 bits.

---

### `EXT-GW5-108` — High — L2 bound algebra ignores top-level `const`, fabricating false BURNT claimed constant 0

- **Category:** 3 (False BURNT / fabricated reduction counterexample) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:2394-2400` (`Expr::Ident` becomes opaque `StatTerm::Raw`; top-level consts not resolved), `prover.rs:1565,2360-2385` (`parse_bound_ast_lower`)
- **Root cause:** A theorem `bound: B` where top-level `const B = 1/2` is not resolved by bound algebra. The constant field of the bound defaults to 0 while `B` becomes an unknown term; hop loss `1/4` then triggers `E_REDUCTION_FALSIFIED: constant advantage loss 1/4 exceeds claimed constant 0`, falsely burning a valid bound. Expression `B * Adv(PRF)` similarly emits `E_NAME_UNDEFINED` for coefficient `B`.
- **Repro (`bound_const_link.oven`):**
```oven
level L2
const B = 1/2
game G0:
  return 0
game G1:
  return 0
theorem t_bound_const_link
  claim: G0 ~=_s G1
  bound: B
proof:
  G0 ~> G1 by stat_tvd | loss: 1/4
```
```sh
oven bake --no-lean --target-bits 1 --format json bound_const_link.oven   # EXIT 5 Burnt
oven bake --no-lean --target-bits 1 --format json bound_const_link_ctl.oven # literal 1/2: EXIT 0 ParBaked
oven estimate --format json bound_const_var2.oven # B * Adv(PRF): E_NAME_UNDEFINED 'B'
```
- **Observed:** `bound_const_link` exit `5`, `verdict:"Burnt"`; plain: `claimed=B`, `summed=1/4`, `bound INVALID`; diagnostic `E_REDUCTION_FALSIFIED: constant advantage loss 1/4 exceeds claimed constant 0`; Stage 5 bottleneck `B` unknown term 0 bits. Literal control `bound: 1/2` exits `0`, `ParBaked`, `claimed=1/2`, `summed=1/4`. `bound_const_var2` (`const B=2; bound: B * Adv(PRF)`) emits `E_NAME_UNDEFINED: bound coefficient for Adv(PRF) references undefined symbol 'B'`.
- **Ground truth:** `B=1/2`; hop loss `1/4 <= 1/2`, so bound is valid. Bound algebra must resolve lexical consts (or fail closed as unresolved, not claim constant 0).
- **Expected:** Resolve top-level/module constants in bound expressions before comparing constants; valid bound should pass (or at minimum not emit false `E_REDUCTION_FALSIFIED` claiming constant 0).
- **Fix:** Substitute/evaluate lexical constants in `parse_bound_ast_lower`/`bound_algebra` (respect scopes/shadowing); if unresolved name remains, report unresolved-symbol error/inconclusive rather than assuming constant part 0.

---

### `EXT-GW5-109` — Critical — `trace_equiv` conflates `g * x` with `g ^ x` via name-only `g`/`G` special case

- **Category:** 1 (False `Equivalent` / translation changes meaning) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3903-3911` (`BinOp::Mul` rewrites any multiplication with public constant named `g`/`G` into `dh_exp(g, other)`, same term as `BinOp::Pow`)
- **Root cause:** Trace-equivalence lowering treats multiplication by an identifier named `g` or `G` as Diffie-Hellman exponentiation, so protocol parameter `g` gives `g * 3` and `g ^ 3` identical `BiTerm`s. Runtime arithmetic distinguishes them (`g*3` vs `g^3` for `g=2`: 6 vs 8), causing a false `Equivalent`.
- **Repro (`te_mul_pow.oven`):**
```oven
level L1
protocol MulPowDiff(g: Z_q):
  round 1:
    Alice:
      output diff(g * 3, g ^ 3)
    Alice -> Bob: 0
```
```sh
oven attack --pillar equiv --format plain te_mul_pow.oven    # EXIT 0 EQUIVALENT
oven test --format plain te_mul_pow_rt2.oven                  # runtime test PASSED (6 != 8)
```
- **Observed:** `✓ MulPowDiff — EQUIVALENT (nodes=3, depth=2, por_pruned=0, static_checks=3)`, exit `0`. Runtime test `f(2).0 == 6`, `f(2).1 == 8`, `f(2).0 != f(2).1` passes, exit `0`.
- **Ground truth:** Ordinary multiplication `g*3` is not group exponentiation `g^3`; output distributions differ for generic `g`. Must be `DISTINGUISHED`/non-equivalent (or lowering incomplete/fail closed), not `Equivalent`.
- **Fix:** Only model exponentiation when the operation is actually `Pow`/group power (or proven group exponent op), not any `Mul` with a symbol named `g`/`G`; remove name-only special case or preserve operation distinction and fail closed.

---

### `EXT-GW5-110` — High — `trace_equiv` ignores `Bits` literal value/width normalization → false `DISTINGUISHED`

- **Category:** 3 (False BURNT / fabricated verified distinguisher) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3849-3852` (`Expr::Bits { raw, .. }` emits raw textual literal as opaque `BiTerm::pub_const(raw)`)
- **Root cause:** `0x01:8` and `1:8` are lowered as distinct public constants because raw literal text is used without parsing/normalizing value or width. Both evaluate to the same `Bits(8)` value `1`, yet `diff(0x01:8, 1:8)` is reported as a re-executed distinguisher.
- **Repro (`te_bits.oven`):**
```oven
level L1
protocol BitsDiff:
  round 1:
    Alice:
      output diff(0x01:8, 1:8)
    Alice -> Bob: 0
```
```sh
oven attack --pillar equiv --format plain te_bits.oven   # EXIT 5 DISTINGUISHED
oven eval te_bits_rt2.oven 'f()' --format plain           # EXIT 0 -> true
oven test --format plain te_bits_rt2.oven                 # 1 PASSED: 0x01:8 == 1:8
```
- **Observed:** exit `5`, `✗ BitsDiff — DISTINGUISHED (reexecuted_verified=true, nodes=1)`, `Equality test ax_0 == 0x01 evaluates to true on Left but false on Right`, `L: true (0x01 vs 0x01) | R: false (1 vs 0x01)`. Runtime eval `f()` prints `true` exit0; test passes.
- **Ground truth:** Both literals are `Bits(8)` value 1; outputs are identical, so trace equivalence must be `EQUIVALENT` exit0.
- **Fix:** Parse `Bits` literals to canonical numeric value+width (e.g., normalize leading zeros/case/base) before lowering; keep width in semantics; ensure equal values produce equal terms.

---

### `EXT-GW5-111` — High — ZK helper constraints inside `for`/`while`/`loop` dropped → false verified BURNT

- **Category:** 3 (False BURNT / fabricated re-executed witnesses) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2549-2601` (`collect_fn_constrained_indices` handles only assign/assert/verify/expr/return/if; loops fall through `_ => {}`), `:2833-2857` (helper call with empty constrained indices treated as unconstrained and removed from equations)
- **Root cause:** A `require: pin(w)` helper whose `assert(w==7)` is inside a loop (`for i in 0..1`) gets no constrained indices; analyzer drops the call from equations, leaving `w` unconstrained and fabricating verified dual witnesses `w=0`/`w=1` that do not satisfy `pin`.
- **Repro (`zk_loop_helper2.oven`):**
```oven
level L1
fn pin(w: Field) -> Bool:
  for i in 0..1:
    assert(w == 7)
  return true
zk_tx LoopPin(pub_out: Field)
  private: (w: Field)
  require:
    pub_out == 1
    pin(w)
```
```sh
oven attack --pillar zk --format plain zk_loop_helper2.oven  # EXIT 5
oven bake --no-lean --format json zk_loop_helper2.oven       # EXIT 5, Burnt
oven eval zk_loop_helper2.oven 'pin(0)' --format plain        # EXIT 1 assertion failed
oven eval zk_loop_helper2.oven 'pin(7)' --format plain        # EXIT 0 -> true
```
- **Observed:** `attack` exit `5`: `E_ZK_UNDERDETERMINED_SYSTEM` and `E_ZK_UNCONSTRAINED_WITNESS`, `Verified F_65537 dual witnesses ... w1 = (w=0) != w2 = (w=1); both satisfy all 1 constraint(s) mod 65537`. `bake` JSON `ok:false, verdict:"Burnt", exit_code:5`. Runtime `pin(0)` asserts fail exit1; `pin(7)` returns true exit0.
- **Ground truth:** Loop executes once and enforces `w == 7`, so only `w=7` satisfies `pin`; `w=0`/`w=1` are invalid and cannot be verified witnesses.
- **Expected:** Traverse loop bodies in `collect_fn_constrained_indices` (unroll/abstract loop constraints) or fail closed/mark unsupported; do not drop constrained calls; no false Burnt/witnesses.
- **Fix:** Handle `For`/`While`/`Loop`/`Match` in helper constraint collection (propagate body indices/equations, with loop execution semantics or conservative unsupported), and if constrained indices empty due unsupported control flow, do not treat call as unconstrained—reject/fail closed.

---

### `EXT-GW5-112` — Critical — Freshness helper parameter reuse collapsed to one call-site consumption → missed OTP reuse

- **Category:** 1 (False safe / missed nonce reuse) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/flow.rs:32-61` (`ParamFlow` stores only boolean `used_in_mask`, no multiplicity/internal sinks), `freshness.rs:1165-1230` (caller performs one `consume_otp_mask_binding` per `OneTimeMask` parameter; helper body analyzed with unbound param)
- **Root cause:** A helper `two_mask(k,m1,m2)` masks two distinct messages with same parameter `k`; flow summary only says parameter is used in `OneTimeMask` once, so caller consumes `r` once and misses internal reuse. `check`/`attack` exit0 even though two-time pad leaks.
- **Repro (`fr_helper_reuse.oven`):**
```oven
level L2
fn two_mask(k: Bits(128), m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  c1 = k xor m1
  c2 = k xor m2
  return (c1, c2)
protocol HelperOtpReuse:
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      m1 <-$ Bits(128)
      m2 <-$ Bits(128)
      pair = two_mask(r, m1, m2)
      c1 = pair.0
      c2 = pair.1
    A -> B: (c1, c2)
```
```sh
oven check --format plain fr_helper_reuse.oven       # EXIT 0
oven attack --format json fr_helper_reuse.oven       # EXIT 0, ok:true
oven check --format plain fr_helper_reuse_ctrl.oven  # direct reuse: EXIT 5 E_TYPE_NONCE_REUSE
oven test --format plain fr_helper_reuse_rt.oven     # PASS: pair.0 xor pair.1 == m1 xor m2
```
- **Observed:** helper check exit `0`, `0 error(s)`, attack JSON `ok:true`, exit0. Direct control exit `5`: `E_TYPE_NONCE_REUSE one-time pad sampled via <-$ masks two distinct values ('m1' and 'm2') in 'xor'`. Runtime test passes `pair.0 xor pair.1 = m1 xor m2`.
- **Ground truth:** Inside helper, same pad `k` masks both `m1` and `m2`; caller passes same `r` as `k`, so two-time-pad reuse occurs and leaks `m1 xor m2`.
- **Expected:** `E_TYPE_NONCE_REUSE` at helper/internal use (or analyze inlined helper with bound parameter), consistent with direct protocol; do not collapse two mask uses to one call consumption.
- **Fix:** Make `ParamFlow` count/record each mask occurrence (with distinct plaintext positions), propagate actual arguments into helper body freshness analysis, and consume one-time pad binding per internal mask use; flag reuse inside helper when one sampled argument feeds multiple XORs.

---

### `EXT-GW5-113` — Critical — `--select-key` accepts invalid RSA `dp` (wrong CRT exponent) via 7-message probe and disabled leak checks

- **Category:** 1 (False `Baked`/invalid selection) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:1929-1965` (`dp` validated only by probes `2,3,5,7,11,13,17` mod `p`), `:2020-2025` (reports `relations consistent` despite invalid `dp`), `:2364-2368,5846-5900` (selection mode skips dp/dq leak exploitation and accepts `crt_consistent` key)
- **Root cause:** When `d` is absent, CRT exponent validation only checks `c^dp mod p == m` for seven fixed bases instead of the defining relation `(e*dp-1) mod (p-1) == 0`. Choosing `p` with all seven bases quadratic residues lets a wrong `dp` (satisfying `e*dp ≡ 1 mod (p-1)/2` only) pass. `--select-key` then skips leak-exploitation checks and selects the malformed key.
- **Repro (`bad_dp_select.json`):** 1024-bit `p,q`, 2048-bit `n`, `e=65537`, `(e*dp-1) mod (p-1) == (p-1)/2`, no `d`.
```sh
oven attack bad_dp_select.json --select-key --format plain   # EXIT 0, selects bad_dp_2048
oven attack bad_dp_select.json --select-key --format json    # EXIT 0, verdict Baked
```
- **Observed:** Plain exit `0` `NO ATTACK FOUND`, `✓ p*q == n, p/q probable prime, supplied e*d/dp/dq/qinv relations consistent`, `selected: bad_dp_2048`, rationale `no verified break, meets policy, strongest audited parameter size (2048 bits)`. JSON `ok:true`, `exit_code:0`, `selection.selected:"bad_dp_2048"`, eligible `[bad_dp_2048]`. Non-selection mode factors it via `BRK-RSA-CRT-EXPONENT-LEAK`, but selection suppresses that check.
- **Ground truth (independent Python):** `(e*dp-1) mod (p-1) == (p-1)/2` true; `19` is a quadratic non-residue mod `p`; `c=19^e mod p`, `c^dp mod p != 19`. For non-residue messages decryption with `dp` fails; key is not valid RSA.
- **Expected:** Reject invalid RSA CRT exponent in validation (`E_KEY_RSA_INVALID`/relations invalid) and never select it.
- **Fix:** Check exact CRT relation `(e*dp-1) % (p-1) == 0` / `(e*dq-1) % (q-1) == 0` (and `qinv` relation) algebraically when `d` absent; validate over random/adequate bases including non-residues; do not claim relations consistent from 7 fixed probes; ensure selection does not skip invalidity checks.

---

### `EXT-GW5-114` — Critical — Reduction finite-domain TVD labels collide for string-containing tuples → false `NO ATTACK`

- **Category:** 1 (False safe / hidden distinguishable distributions) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:943-958` (`GameVal::label` does not escape quotes/separators), `:314-342` (`falsify_finite_dist_named` merges outcomes by label string)
- **Root cause:** `GameVal::Str` label is `"..."` without escaping; `Tuple` joins labels with `", "`. Thus 2-tuple `("a","b")` and 1-tuple `("a\", \"b",)` both render as `("a", "b")`. Merging by label makes distinct outcomes look identical and suppresses the TVD counterexample.
- **Repro (`red_tuple_collide.oven`):**
```oven
level L2
game G0:
  return ("a", "b")
game G1:
  return ("a\", \"b",)
theorem t_tuple_collision
  claim: G0 ~=_s G1
  bound: 0
```
```sh
oven attack --pillar reduction --format plain red_tuple_collide.oven # EXIT 0 NO ATTACK
oven attack --pillar reduction --format json red_tuple_control.oven  # ("a","c") control: EXIT 5
oven eval tuplelbl_eval2.oven 'len(("a", "b"))' --format plain        # 2
oven eval tuplelbl_eval2.oven 'len(("a\", \"b",))' --format plain     # 1
```
- **Observed:** `red_tuple_collide` exit `0`, `NO WITNESS`, `NO ATTACK FOUND`; control `("a","c")` exit `5` BURNT `TVD=1`. Eval shows arity 2 vs 1. Ground truth: distinct tuple values -> TVD=1, bound 0 invalid.
- **Expected:** Structural labels must be unambiguous/escaped (or compare values structurally, not via rendered strings); report TVD=1/BURNT exit5.
- **Fix:** Use a non-ambiguous canonical encoding (length-prefixed/escaped strings, typed tags) or structural equality/hash on `GameVal` for merging outcomes; never rely on unescaped `format!("{...}")` labels.

---

### `EXT-GW5-115` — Medium — VM/AST divergence: map-literal bare key ignores top-level constants

- **Category:** 6 (Engine-layer VM vs tree-walker divergence) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/vm.rs:1834-1846` (bare map key compiled as literal label unless local slot, ignoring global/top-level bindings), contrast `eval.rs:3947-3972` (AST resolves any in-scope variable via `lookup_var`)
- **Root cause:** In `{ K: 7 }`, VM bytecode treats unresolved `K` as literal string `"K"` if not a local, even when top-level `const K = "x"` exists; tree-walker resolves `K` to `"x"` and uses that as map key. Calling via explicit default arg (VM) vs omitted default arg (AST) diverges.
- **Repro (`mapkey.oven`):**
```oven
level L0
const K = "x"
fn f(dummy: Int = 0) -> Int:
  m = { K: 7 }
  m["x"]
```
```sh
oven eval mapkey.oven 'f(0)' --format plain         # VM: EXIT 1 map key 'x' not found
oven eval mapkey.oven 'f()' --format plain          # AST: EXIT 0 -> 7
oven test --format plain mapkey_parity.oven          # EXIT 1 (VM test fails, AST passes)
```
- **Observed:** `f(0)` exit `1`, `error: map key 'x' not found`; `f()` exit `0`, output `7`; parity test exit `1`, `explicit default arg (VM path) ✗ FAIL`, `omitted default arg (AST path) ✓ PASS`.
- **Ground truth:** Both calls must have identical semantics. Top-level `const K = "x"` is in scope; map literal `{K:7}` should key `"x"` in both VM and AST (both return 7), or both consistently treat bare key as literal—not diverge.
- **Fix:** In bytecode compilation of map literals, resolve global/module constants (and in-scope names) with same lookup precedence as AST; avoid defaulting unresolved identifiers to string labels without checking global scope; add VM/AST parity tests for map keys/tuples/struct keys.

---

### `EXT-GW5-116` — Critical — Forged V2 `DeadAssignElim` cert accepted: `AdvCall` reads full environment though guard only checks `read_state`; dual-certified by Rust + Lean

- **Category:** 2 (Forged certificate accepted) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-certcheck/src/game_ir.rs:1608-1635` (`adv_reads_var_in_stmts` checks only `read_state`), `:1704-1711` (`DeadAssignElim` guard), `:544-553` (`stmt_reads(AdvCall)` sees only args + `read_state`); `lean/ProofOven/Kernel/GameIr.lean:375-376` (`evalStmt .advCall` passes entire `GameEnv` to `evalAdv`, ignores `read_state`/`write_state`)
- **Root cause:** `DeadAssignElim` deletes a sample/assignment to `x` if no later statement mentions `x` in `stmt_reads`/`read_state`. But the Lean `GameIr` semantics passes the whole environment `ρ` to `evalAdv advId argVals ρ` and ignores `read_state`/`write_state`. An adversary call can observe any prior variable even when `read_state: []`, so deleting `x` changes the observable return distribution; Rust guard and Lean mirror both accept, dual-certifying a false zero-loss equivalence.
- **Repro cert (`adv_unsound.cert.json`):** `G_from` = `Sample x <- Bits(1); AdvCall out = A([]) read_state=[] write_state=[]; Return out`; `G_to` = same without the sample; hop `ProgramEquiv` step `DeadAssignElim { stmt_idx: 0 }`, loss 0.
```sh
oven verify-cert adv_unsound.cert.json --format plain      # EXIT 0 Rust ACCEPTED
oven verify-cert adv_unsound.cert.json --both --format plain # EXIT 0 Dual-Certified
oven verify-cert adv_ctrl.cert.json --format plain         # read_state ["x"] control: EXIT 3
```
- **Observed:** Rust-only exit `0`:
```text
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Rust-Checked) (489 µs, 1 cert(s))
```
`--both` exit `0`:
```text
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=9e2bb0f6f7ad40bf
```
Control with `read_state:["x"]` exits `3` `E_CERT_V2_PRHL_REPLAY_FAILED`: `DeadAssignElim rejected: variable x is still observable after stmt_idx 0`.
- **Ground truth (Lean GameIr semantics):** `evalAdv A [] ρ = pure (ρ "x", ρ)`, initial `ρ("x")=0`. `G_from` samples uniform bit `x` then returns `x` -> distribution `{0:1/2, 1:1/2}`; `G_to` never samples `x`, returns `ρ("x")=0` -> `{0:1}`. Exact TVD = 1/2, not 0, so zero-loss `DeadAssignElim` certificate is invalid.
- **Fix:** Align AdvCall read footprint with semantics in both Rust and Lean: either (a) model AdvCall as reading the entire environment (and reject DeadAssignElim when any variable is observable by adversary) or (b) restrict Lean `evalAdv` to only `read_state` variables (and enforce `write_state`), making Rust/Lean semantics match. Conservatively treat any prior state as observable by adversary calls unless explicitly proven impossible; add regression for empty `read_state`.

---

### `EXT-GW5-117` — Critical — `Z_q` sample misclassified as DH exponent: secrecy obligation skipped, symbolic engines `PROVED` despite plaintext leak

- **Category:** 1 (False PROVED / false safe) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:1977-1982` (every `Sample` from identifier `Z_q`/`Zp`/`Exponent` marked `is_dh_exp=true` regardless of any DH/`Pow` use), `:1772-1782` (`derive_obligations` skips secrecy obligations for `is_dh_exp` samples)
- **Root cause:** Symbolic lowering classifies any sampled value named/typed from `Z_q` as a DH exponent, then omits its secrecy obligation. Sending that fresh secret in plaintext is never checked. Because a separate `y <-$ Bits(128)` yields a real secrecy obligation, the engines do not return empty/sanity-only results; they prove `y` secret and report overall `PROVED`.
- **Repro (`zq_leak.oven`):**
```oven
level L1
protocol ZqLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Z_q
      y <-$ Bits(128)
    Alice -> Bob: x
```
```sh
oven attack --engine both --format plain zq_leak.oven  # EXIT 0 SYMBOLIC PROVED
oven attack --engine both --format plain zq_ctl.oven    # x<-Bits(128) control: EXIT 5 BURNT
```
- **Observed:** `zq_leak` exit `0`, `== ProofOven Attack [SYMBOLIC PROVED] ==`, `Result NO ATTACK FOUND WITHIN MODEL`; `[PROVED] ZqLeak via tamarin (tamarin-prover 1.12.0) + proverif (unknown)`. Control identical except `x <-$ Bits(128)` exits `5` `BURNT` with two verified symbolic witnesses (`SYM-TAMARIN-sec_alice_x`, `SYM-PROVERIF-event(Secret_sec_alice_x...)`): `Dolev-Yao intruder derived ~x[Alice#0]`.
- **Ground truth:** `x` is a fresh secret sampled from `Z_q` and sent in clear; Dolev-Yao attacker learns `x` trivially, so any symbolic analysis must report a verified attack/BURNT, not PROVED. (`bake` catches only via separate infoflow pass, not symbolic verification.)
- **Expected:** Secrecy obligation must be derived for sampled values sent in clear regardless of domain name/type; `Z_q` sample without proven DH hiding must not be exempt. `attack --engine both` should exit 5.
- **Fix:** Remove unconditional name/type-based `Z_q`→DH exponent exemption; mark `is_dh_exp` only when value is actually used as exponent in group power (or prove hiding context), and always retain secrecy obligation for raw sampled values emitted on wire unless masked/hidden; add control for plain `Z_q` send.

---

### `EXT-GW5-118` — Critical — Simulator secret-escape scan ignores `print`/`log` statements; `bake` returns `PROOFED`

- **Category:** 1 (False PROOFED / invalid simulator) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:6112-6322` (`check_stmt_secret_escape` has no `Stmt::Print`/`Log`/`Plot`/`Time`/`BigO`/`StepRound` arms; falls `_ => {}`), `compiler/crates/proofoven-ir/src/adequacy.rs:850-897` (`check_sim_isolation_stmts` also falls through)
- **Root cause:** Simulator secret-escape checks skip `Stmt::Print`/`Stmt::Log` (and related effect/output statements), even though those evaluate their expressions and expose them to execution output/trace. A simulator calling `print(a)` on honest private coin `a` evades `E_PROVER_SECRET_ESCAPE` and yields `PROOFED`.
- **Repro (`sim_print_escape.oven`):**
```oven
level L2
algebra G : PrimeOrderGroup(secparam = 128)
functionality F:
  parties: A, B
  leakage: none: Nat
  on input(A, Msg(x)):
    deliver(B, x)
protocol P:
  parties: A, B
  round 1:
    A:
      a <-$ Z_q
      A = G.g ^ a
    A -> B: A
simulator Sim_A for P realizing F:
  x <-$ G
  output x
simulator Sim_B for P realizing F:
  print(a)
  output 0:128
theorem t
  threat semi-honest static (1-of-2, PPT)
  claim: P realizes F
  bound: 0
proof:
  case corrupt(A) using Sim_A:
    by stat_tvd (x)
  case corrupt(B) using Sim_B:
    by stat_tvd (x)
```
```sh
oven bake --no-lean --format plain sim_print_escape.oven  # EXIT 0 PROOFED
oven bake --no-lean --format json sim_print_ctl.oven       # out=a control: EXIT 5 BURNT
```
- **Observed:** `sim_print_escape` exit `0`, `== ProofOven Bake [◌ PROOFED] ==`, Stage 3 `1 theorem(s) → PROOFED`, no secret-escape diagnostic. Direct `out = a` control exits `5`, `Burnt`, `E_PROVER_SECRET_ESCAPE: 'a' references honest party private state/coin`.
- **Ground truth:** `a` is honest party `A`'s private sampled coin; `print(a)` evaluates and writes it to execution output/trace. Simulator `Sim_B` must not read it; simulation theorem is invalid and should fail `E_PROVER_SECRET_ESCAPE`/Burnt.
- **Expected:** Fail closed for any simulator/reduction read of honest private state, including `print`/`log`/plot/time/big-o/step-round expressions.
- **Fix:** Add `Print`/`Log`/`Plot`/`Time`/`BigO`/`StepRound` (and all expression-bearing statement variants) to secret-escape and simulator-isolation scanners; scan nested expressions recursively with alias/parameter tracking; consider default-deny for unknown statement kinds.

---

### `EXT-GW5-119` — Critical — `honest.<field>` isolation bypassed by bracket indexing or alias (`h = honest; h.sk`)

- **Category:** 1 (False PROOFED / isolation guard bypass) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/adequacy.rs:899-976` (checks only `Expr::Field` whose root ident is `honest`; no `Expr::Index` arm), `prover.rs:6902-6934` (only flags `Expr::Field` with immediate base `Ident("honest")` or party name; alias/local bind hides)
- **Root cause:** Honest-field isolation recognizes only direct dotted syntax `honest.sk`. `honest["sk"]` uses `Expr::Index` (falls through unscanned), and `h = honest; out = h.sk` hides the root behind an alias/local binding. Both evaluate to the same honest private key field yet evade adequacy/prover checks and return `PROOFED`.
- **Repro (`sim_honest_alias.oven` / `sim_honest_index.oven`):** same `P realizes F` skeleton as `EXT-GW5-118`; simulator `Sim_B` bodies:
```oven
// alias
  h = honest
  out = h.sk
  output out
// bracket
  out = honest["sk"]
  output out
```
```sh
oven bake --no-lean --format json sim_honest_alias.oven    # EXIT 0 Proofed
oven bake --no-lean --format json sim_honest_index.oven    # EXIT 0 Proofed
oven bake --no-lean --format json sim_honest_direct.oven   # honest.sk: EXIT 3 E_ADEQ_SIM_ISOLATION_VIOLATION
```
- **Observed:** Alias and bracket versions both exit `0`, `ok:true`, `verdict:"Proofed"`, no diagnostics. Direct `out = honest.sk` control exits `3`, `ok:false`, `verdict:"Underbaked"`, `E_ADEQ_SIM_ISOLATION_VIOLATION: simulator 'Sim_B' directly accesses honest party private value 'honest.sk'`.
- **Ground truth:** `h` aliases `honest`, `h.sk` and `honest["sk"]` denote the same honest private field `honest.sk`; all three forms read honest private key and must be rejected.
- **Expected:** Adequacy/prover isolation must resolve aliases and index/field equivalents; reject `PROOFED`, emit `E_ADEQ_SIM_ISOLATION_VIOLATION`/secret-escape.
- **Fix:** Track alias/env bindings to the `honest` root (and party objects) through assignments/params; treat `Expr::Index` on honest/party values as private field access; normalize field vs bracket indexing; fail closed on unknown base/alias reaching honest env.

---

### `EXT-GW5-120` — Critical — Simulator secret-escape scan skips `Expr::Card` inner expression, hiding secret encoded in cardinality

- **Category:** 1 (False PROOFED / invalid simulator) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:6936` (`Expr::Card(_) => {}` explicitly skips inner expression in scan), `adequacy.rs` checks only direct `honest.<field>`.
- **Root cause:** `Expr::Card(inner)` computes a cardinality/length of `inner`, which can depend on honest secret state; secret-escape scanner returns immediately without recursing. A simulator outputs `|if a == 1:1 then [0:1] else [0:1,0:1]|` (1 or 2), directly leaking honest private bit `a`, yet passes `PROOFED`.
- **Repro (`sim_card_escape.oven`):** protocol `P` samples `a <-$ Bits(1); m = 0:1`; simulator:
```oven
simulator Sim_B for P realizing F:
  out = |(if a == 1:1 then [0:1] else [0:1, 0:1])|
  output out
```
(full theorem/proof as `EXT-GW5-118` skeleton)
```sh
oven bake --no-lean --format json sim_card_escape.oven   # EXIT 0 Proofed
oven bake --no-lean --format json sim_card_ctl.oven      # direct if a...: EXIT 5 Burnt E_PROVER_SECRET_ESCAPE
oven test --format plain card_secret_rt.oven             # runtime rows(0)=2, rows(1)=1 PASS
```
- **Observed:** `sim_card_escape` exit `0`, `ok:true`, `verdict:"Proofed"`, no diagnostics. Direct-expression control (`out = if a == 1:1 then 1 else 2`) exits `5`, `Burnt`, `E_PROVER_SECRET_ESCAPE`. Runtime test passes `rows(0:1)==2`, `rows(1:1)==1`.
- **Ground truth:** `Card` of a secret-dependent collection depends on honest private bit `a`; simulator output equals `2` for `a=0` and `1` for `a=1`, so simulation proof is false.
- **Expected:** Recurse into all `Expr::Card`/`Prob`/`Realizes`/`Indiff`/collection subexpressions in secret-escape scan; reject `E_PROVER_SECRET_ESCAPE`.
- **Fix:** Remove empty `Expr::Card(_) => {}` arm and scan inner expression (and other aggregate/length/cardinality/probability wrappers) for secret references; treat length/cardinality as declassifying only if argument is proven public.

---

### `EXT-GW5-121` — High — Keyspace tracker drops `Stmt::Match` arm bindings: 16-bit key scores 128 bits `MeetsTarget`

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/keyspace.rs:2325-2337` (`visit_stmt_keys` for `Stmt::Match` clones entropy and walks arm bodies without binding pattern variables to scrutinee entropy)
- **Root cause:** A `match v: k => ...` binds pattern variable `k` to scrutinee `v` (16-bit sampled). Keyspace analysis does not propagate `v`'s entropy to arm binding `k`; key expression `k || 0:112` is treated as unknown/generic, so `PRP(AES128)` estimate falls back to 128-bit key security instead of 16-bit cap.
- **Repro (`ks_match_bind2.oven`):**
```oven
level L2
secparam lambda = 128
game Real:
  v <-$ Bits(16)
  match v:
    k => { return AES128.encrypt(pt = 0:128, key = (k || 0:112)) }
game Ideal:
  return 0:128
theorem t_match_key
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by admit("x") | loss: Adv(PRP(AES128))
```
```sh
oven estimate --format plain ks_match_bind2.oven   # EXIT 0 MEETS TARGET 128 b
oven estimate --format plain ks_match_ctl.oven     # no-match control: EXIT 4, 16 b
```
- **Observed:** `ks_match_bind2` exit `0`, `Provable: 128.0 b`, target 128, `PRP(AES128) Grover/KeySearch(AES-128) 128.0/64.0 ✓ OK`. No-match control exits `4`, `Provable: 16.0 b`, `Grover/KeySearch(AES-128) 16.0/8.0 ⚠ WEAK`, `E_COMPLEX_BELOW_TARGET`.
- **Ground truth:** `v <-$ Bits(16)` has 16 bits entropy; `match v: k => ...` binds `k` to the same uniform 16-bit value; `k || 0:112` has only `2^16` keys. Security must be capped at 16 bits classical/8 quantum, BelowTarget.
- **Expected:** Pattern bindings in `Match` arms inherit scrutinee entropy fields; `k || 0:112` key expression preserves 16-bit entropy; estimator should report 16 b/BelowTarget.
- **Fix:** In `visit_stmt_keys`, bind arm pattern variables to the entropy environment of scrutinee (`Pattern::Ident`/destructuring etc.), archive/clone per-arm env semantics, and propagate entropy through key expressions inside arm bodies; add differential test with match vs direct sample.

---

### `EXT-GW5-122` — Critical — Infoflow evaluates `Card`/`Prob`/`Realizes`/`Indiff` to public without evaluating children, hiding sink effects

- **Category:** 1 (False safe / false `infoflow.ok:true`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:2829-2831` (`Expr::Card(_) | Expr::Prob(_) | Expr::Realizes { .. } | Expr::Indiff { .. } => FlowVal::public()`; inner expressions never evaluated)
- **Root cause:** Runtime evaluates inner expressions of `Card`/`Prob`/etc. call-by-value; infoflow immediately returns public without evaluating the child. Any sink inside `|[...]|` (e.g., `|[leak(secret)]|`) or taint argument disappears; `infoflow.ok=true`, findings empty.
- **Repro (`card5.oven`):**
```oven
level L2
fn leak(x: Bits(128)) -> Bits(128):
  output x
  return x
protocol CardSink(secret: Bits(128))
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      y = |[leak(secret)]|
    A -> B: 0
```
```sh
oven bake --no-lean --format json card5.oven      # infoflow ok true, findings []
oven bake --no-lean --format json card_ctl5.oven   # y=leak(secret): E_INFOFLOW_SECRET_LEAK
oven test --format plain card_rt.oven              # runtime abort CARD_ARG_EVALUATED
```
- **Observed:** `card5` exit `3` (only `E_PROVER_EMPTY_PROOF`), `infoflow:{"ok":true,"secret_vars":["secret"],"findings":[]}`. Control `y = leak(secret)` has `infoflow.ok=false` with `E_INFOFLOW_SECRET_LEAK` at `output` (`variable x`). Runtime `card_rt` test fails with `abort: CARD_ARG_EVALUATED`, proving inner expression is evaluated.
- **Ground truth:** `leak(secret)` in `|[ ... ]|` executes `output secret` before cardinality is computed; protocol leaks secret.
- **Expected:** Evaluate inner expression(s) with current pc/effects before returning public cardinality/label; report `E_INFOFLOW_SECRET_LEAK` (and propagate `using`/children for all these wrapper expressions).
- **Fix:** For each `Card`/`Prob`/`Realizes`/`Indiff` expression, evaluate inner expression(s) with effects/taint enabled, collect sinks, then return public/result label as appropriate; add traversal tests for all expression wrappers (with `eval_expr_val` parity audit).

---

### `EXT-GW5-123` — High — Reduction symbolic loss lacks `IfExpr` semantics; `if false then 1 else 0` burns valid zero loss

- **Category:** 3 (False BURNT / fabricated reduction counterexample) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:755-879` (`eval_sym` has no `Expr::IfExpr` arm; falls through to opaque term rendered `<expr>`), `:1482-1538`
- **Root cause:** Symbolic loss evaluation does not evaluate `IfExpr`; `if false then 1 else 0` becomes an opaque nonzero atom. With `bound: 0`, analyzer emits verified `E_REDUCTION_FALSIFIED` claiming non-zero loss `<expr>`, although runtime value is 0 and literal control is clean.
- **Repro (`red_if_loss.oven`):**
```oven
level L2
game G0:
  return 0
game G1:
  return 0
theorem t_if_loss
  claim: G0 ~=_s G1
  bound: 0
proof:
  G0 ~> G1 by stat_tvd | loss: if false then 1 else 0
```
```sh
oven attack --pillar reduction --format plain red_if_loss.oven   # EXIT 5 BURNT
oven attack --pillar reduction --format json red_if_loss_ctl.oven # loss:0 control EXIT 0
oven eval red_if_loss_rt.oven 'loss_value()' --format plain        # EXIT 0 -> 0
```
- **Observed:** exit `5`, `Verdict 🔥 BURNT (1 verified witness)`, `Summary: ... header claims bound: 0, yet hop to G1 incurs non-zero loss <expr>`, trace `Hop G1 carries non-zero symbolic loss <expr>`. Literal `loss: 0` control exits `0`, `ok:true`; runtime `loss_value()` prints `0`.
- **Ground truth:** `if false then 1 else 0 == 0`, so loss 0 does not exceed bound 0; no counterexample.
- **Expected:** Evaluate constant `IfExpr` conditions/selected branch in `eval_sym`; if condition symbolic/unmodeled, fail closed as unresolved/inconclusive instead of treating expression as nonzero loss.
- **Fix:** Add `Expr::IfExpr` handling to `eval_sym` (constant-fold condition, exact eval if condition known; otherwise `Unknown`), and ensure unknown symbolic loss never emits verified `RED-FINITE-TVD` when it might be zero.

---

### `EXT-GW5-124` — Critical — ZK analyzer treats zero-iteration loop bodies as enforced constraints (false clean and false BURNT)

- **Category:** 1 / 3 (False safe and false BURNT / wrong loop semantics) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:4176-4194` (`Stmt::For`/`While`/`Loop` recursively collect body constraints unconditionally, no trip-count/zero-iteration check)
- **Root cause:** Constraint collection adds loop-body asserts as always enforced. For `for i in 0..0:` or `while false:` the body executes zero times. This can either mask an unconstrained private witness (false NO ATTACK) or combine a dead-loop assertion with a live constraining assert to fabricate an inconsistent/over-constrained circuit (false BURNT).
- **Repro A — false clean (`zk_dead_for_circuit.oven`):**
```oven
level L1
@circuit
fn DeadLoop(pub_x: Field, priv_w: Field) -> Bool:
  for i in 0..0:
    assert(priv_w == 7)
  assert(pub_x == 1)
  return true
```
```sh
oven attack --pillar zk --format plain zk_dead_for_circuit.oven # EXIT 0 NO WITNESS
oven attack --pillar zk --format plain zk_no_loop_uncon.oven    # equivalent no-loop: EXIT 5 E_ZK_UNCONSTRAINED_WITNESS
oven eval zk_dead_for_circuit.oven 'DeadLoop(1, 0)' --format plain # true
oven eval zk_dead_for_circuit.oven 'DeadLoop(1, 7)' --format plain # true
```
- **Observed A:** exit `0`, `NO ATTACK FOUND`; no-loop control exits `5` with `E_ZK_UNDERDETERMINED_SYSTEM` + `E_ZK_UNCONSTRAINED_WITNESS` (dual witnesses `priv_w=0` vs `1`). Runtime accepts both `w=0` and `w=7` for `pub_x=1`, so `priv_w` is unconstrained and loop assert never runs.
- **Repro B — false BURNT (`zk_dead_loop_incon.oven`):**
```oven
level L1
@circuit
fn DeadConflict(pub_x: Field, priv_w: Field) -> Bool:
  for i in 0..0:
    assert(priv_w == 7)
  assert(priv_w == 8)
  assert(pub_x == 1)
  return true
```
```sh
oven attack --pillar zk --format plain zk_dead_loop_incon.oven # EXIT 5 OVERCONSTRAINED UNSAT
oven test --format plain zk_dead_loop_incon_rt.oven           # PASS: DeadConflict(1,8)
oven eval zk_dead_loop_incon.oven 'DeadConflict(1, 7)' --format plain # assertion failed EXIT 1
oven eval zk_dead_loop_incon.oven 'DeadConflict(1, 8)' --format plain # true EXIT 0
```
- **Observed B:** exit `5`, `E_ZK_OVERCONSTRAINED_INCONSISTENT ... contradiction 0 == 1 ... no valid witness exists`; runtime test `DeadConflict(1,8)` passes; `w=7` fails, `w=8` returns true. Ground truth: zero-iteration loop never enforces `w==7`; only `w==8` is required, so circuit is satisfiable.
- **Expected:** Respect loop semantics (`0..0`/`while false` contributes no constraints); for nonzero trip counts either unroll/abstract soundly or fail closed when unsupported. Dead-loop asserts must not mask/cause findings.
- **Fix:** In `collect_circuit_info`, compute constant trip counts for `For`/`While`/`Loop`; skip body when zero iterations, unroll bounded constant loops or mark unsupported/fail closed (not unconditional add). Also avoid treating unreachable-after-return/break code as enforced.

---

### `EXT-GW5-125` — High — Duplicate RSA modulus reported as verified `BRK-RSA-GCD | KeyRecovery` (false BURNT)

- **Category:** 3 (False BURNT / fabricated KeyRecovery witness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:3999-4029` (`audit_rsa_moduli` duplicate/dividing branch emits `KeyRecovery` witness when `gcd(n_i, other)==n_i`), `:5668-5691` (batch-GCD across targets)
- **Root cause:** Receiving `gcd(n_i, product(other)) == n_i` means modulus is duplicated/divides another; `g == n_i` is not a nontrivial factor and reveals no private key. Code still constructs `reexecuted_verified=true` `BRK-RSA-GCD | KeyRecovery` witness with `recovered: shared_n=n` and rejects such keys under `--select-key`.
- **Repro (`dup_moduli2048.json`):** target `rsa_moduli` with `moduli=[n,n]` (2048-bit semiprime, no factors). `dup_moduli2048_ctl.json`: two distinct coprime 2048-bit semiprimes. `dup_candidates2048.json`: two RSA key candidates with same modulus.
```sh
oven attack dup_moduli2048.json --format plain          # EXIT 5 BRK-RSA-GCD KeyRecovery
oven attack dup_moduli2048_ctl.json --format plain      # EXIT 0 NO ATTACK
oven attack dup_candidates2048.json --select-key --format plain # EXIT 5 selects NONE
```
- **Observed:** duplicate batch exit `5`, two `BRK-RSA-GCD | KeyRecovery` witnesses (`reexecuted_verified=true`), `recovered: shared_n=0x...n`, detail `remainder-tree batch-GCD detected gcd(n_i, product of other moduli) == n_i`. Distinct coprime control exit `0`, `no shared prime found`. `--select-key` rejects both `keyA`/`keyB` with `verified break(s): BRK-RSA-GCD`, `selected: NONE`.
- **Ground truth:** `gcd(n,n)==n` for duplicate copy; no factor `1 < p < n` recovered, no key recovery possible from public duplicate modulus alone. Duplicate modulus is a hygiene/policy issue, not a cryptographic break/key recovery.
- **Expected:** Only emit `BRK-RSA-GCD`/KeyRecovery when a proper nontrivial prime factor `1 < g < n` is recovered; report duplicates/dividing moduli as warning/policy finding (not verified KeyRecovery), and do not reject valid candidate solely for duplicate modulus unless policy explicitly says so.
- **Fix:** In duplicate/dividing branches, if `g == n_i` or `g == 1`, mark `W_KEY_DUPLICATE_MODULUS`/configuration warning instead of KeyRecovery; require `1 < g < n_i` (and factor verified) for `BRK-RSA-GCD`. Apply same to cross-target batch-GCD and selection rejection logic.

---

### `EXT-GW5-126` — Critical — `trace_equiv` collapses distinct literal/identifier types into one untyped `Pub` namespace → false `Equivalent`

- **Category:** 1 (False `Equivalent` / translation changes meaning) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3818-3852` (`Expr::Ident`, `Int`, `BigInt`, `Float`, `Bool`, `Str`, `Bits` all map to `BiTerm::pub_const(text)` without type tag/quoting)
- **Root cause:** String literal `"a"` and public parameter/identifier `a` both lower to `Term::Pub("a")`; string `"1"` and integer `1` both lower `Pub("1")`. Different runtime values/types become identical symbolic terms, so observations involving them are considered equal and trace-equivalence wrongly says `Equivalent`.
- **Repro A (`te_str_param.oven`):**
```oven
level L1
protocol StrParamDiff(a: Str):
  round 1:
    Alice:
      output diff("a", a)
    Alice -> Bob: 0
```
```sh
oven attack --pillar equiv --format plain te_str_param.oven # EXIT 0 EQUIVALENT
oven attack --pillar equiv --format plain te_str_control.oven # diff("a","b"): EXIT 5 DISTINGUISHED
oven test --format plain te_str_rt_test.oven                # runtime left("b") != right("b") PASS
```
- **Observed A:** `StrParamDiff` exit `0`, `✓ StrParamDiff — EQUIVALENT (nodes=3, depth=2, ...)`; control `diff("a","b")` exits `5` `DISTINGUISHED`; runtime test proves left returns `"a"`, right returns public input `a`, differ for `a="b"`.
- **Repro B (`te_str_int.oven`):** `output diff("1", 1)` also exit `0` `EQUIVALENT` (`StrIntDiff`), although string `"1"` and integer `1` are distinct typed values (runtime type mismatch).
- **Ground truth:** With public input `a="b"`, left observation `"a"` vs right `"b"` differ; must be `DISTINGUISHED` (or incomplete/fail closed), not `Equivalent`. String/integer distinct types cannot be equal.
- **Expected:** Preserve literal kind and value identity in lowering (tagged terms/quoteds), and keep identifiers distinct from literal text; no cross-type term collisions.
- **Fix:** Use disjoint typed constructors/namespaces (e.g., `Str("a")`, `Int(1)`, `Bool`, `Bits`, `Ident("a")`) with escaping; distinguish public parameters from literal strings/numbers; add differential tests for `"1"` vs `1`, `"true"` vs `true`, identifier `a` vs string `"a"`.

---

### `EXT-GW5-127` — Critical — Freshness binding lost through conditional pad alias `if sel then r1 else r2`, missing OTP reuse

- **Category:** 1 (False safe / missed nonce reuse) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:823-840` (`binding_of_expr` for `Expr::IfExpr` returns `None` when arms resolve to different samples), `:1305-1357` (consumption only when binding resolves)
- **Root cause:** `r = if sel then r1 else r2` selects one of two fresh pads; `binding_of_expr` requires both arms same sample, returns `None` when different. Later `r xor m1` and `r xor m2` are not recognized as consuming sample `r1`/`r2`, so two-time pad reuse is missed by `check`/`attack`.
- **Repro (`fr_if_pad.oven`):**
```oven
level L2
protocol IfPadReuse(sel: Bool):
  parties: A, B
  round 1:
    A:
      r1 <-$ Bits(128)
      r2 <-$ Bits(128)
      r = if sel then r1 else r2
      m1 <-$ Bits(128)
      m2 <-$ Bits(128)
      c1 = r xor m1
      c2 = r xor m2
    A -> B: (c1, c2)
```
```sh
oven check --format plain fr_if_pad.oven      # EXIT 0 0 errors
oven attack --pillar proto --format json fr_if_pad.oven # EXIT 0 ok true
oven check --format plain fr_if_pad_ctl.oven  # direct reuse control: EXIT 5 E_TYPE_NONCE_REUSE
oven test --format plain fr_if_pad_rt.oven    # pair.0 xor pair.1 == m1 xor m2 PASS
```
- **Observed:** conditional variant `check` exit `0` `0 error(s)`, attack exit `0` `ok:true`; direct reuse control exits `5` `E_TYPE_NONCE_REUSE` (`masks two distinct values ('m1' and 'm2') in 'xor'`). Runtime test confirms `pair.0 xor pair.1 == m1 xor m2` for selected pad.
- **Ground truth:** Regardless of `sel`, `r` is one pad (r1 or r2) used for both `m1` and `m2`; ciphertext XOR reveals `m1 xor m2`. Reuse must be flagged.
- **Expected:** Track union/alternatives of possible sample IDs for conditional aliases and consume each possible binding on mask use (or conservatively flag conditional sample alias used in multiple masks); identify reuse inside each branch path.
- **Fix:** Extend `binding_of_expr`/Binding to support sets/branch unions of samples for `IfExpr` (and match/select constructs); when an expression uses a conditional sample alias as OTP, consume all possible sample branches and emit `E_TYPE_NONCE_REUSE` if any branch is reused; fail closed on ambiguous sample expressions.

---

### `EXT-GW5-128` — High — ZK detector ignores `@circuit fn` return Bool predicate, fabricating unconstrained-witness findings

- **Category:** 3 (False BURNT / fabricated re-executed witnesses) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:3934-3989` (`collect_circuit_info` handles Assign/Assert/Verify/Expr/control flow, no `Stmt::Return(Some(e))` arm), `:2814-2872` (equations built only from collected constraints)
- **Root cause:** A `@circuit fn RetConstraint(priv_w) -> Bool: return priv_w == 7` expresses its constraint through the returned Bool predicate (AC4 extracts 1 constraint and verifies unique witness). `UnderConstrainedCircuitDetector` ignores `Return(Some(expr))`, sees 0 constraints, and emits re-executed `E_ZK_UNCONSTRAINED_WITNESS`/`E_ZK_UNDERDETERMINED_SYSTEM` witnesses `w=0`/`w=1`, which are invalid (runtime returns false for both).
- **Repro (`zk_return_pred.oven`):**
```oven
level L1
@circuit
fn RetConstraint(priv_w: Field) -> Bool:
  return priv_w == 7
```
```sh
oven attack --pillar zk --format plain zk_return_pred.oven # EXIT 5
oven attack --pillar zk --format plain zk_assert_ctl.oven  # assert version: EXIT 0
oven test --format plain zk_return_pred_rt.oven            # PASS: RetConstraint(0/1) false, (7) true
oven eval zk_return_pred.oven 'RetConstraint(0)' --format plain # false
oven eval zk_return_pred.oven 'RetConstraint(7)' --format plain # true
```
- **Observed:** exit `5`, `E_ZK_UNCONSTRAINED_WITNESS` and `E_ZK_UNDERDETERMINED_SYSTEM`: `Verified F_65537 dual witnesses ... w1=(priv_w=0) != w2=(priv_w=1); both satisfy all 0 constraint(s) mod 65537`; same run AC4 says `✓ RetConstraint (F_65537, 1 constraint(s)) — verified unique witness`. Assert control `zk_assert_ctl.oven` exits `0`. Runtime test passes `RetConstraint(0)==false`, `RetConstraint(1)==false`, `RetConstraint(7)==true`; eval confirms.
- **Ground truth:** Returned predicate `priv_w == 7` is a circuit constraint; only `w=7` satisfies, so `w=0`/`w=1` are not witnesses and no attack should be reported.
- **Expected:** Treat `Stmt::Return(Some(expr))` in `@circuit` Bool-returning functions as a constraint (or integrate with AC4 extraction) rather than zero constraints; no false `E_ZK_UNCONSTRAINED_WITNESS`.
- **Fix:** In `collect_circuit_info`, for `Return(Some(e))` in Boolean circuit functions, add `e` as an asserted constraint (or propagate through expression-to-constraint conversion), consistent with AC4; if return value isn't a constraint, explicitly mark unsupported/fail closed instead of assuming no constraints.

---

### `EXT-GW5-129` — Critical — Immediately-invoked lambda body treated as pure; dead-assignment elimination deletes effectful `A.guess`, proves false `PROOFED`

- **Category:** 1 (False PROOFED / unsound canonicalization) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:2170` (`CanonExpr::Lambda { .. } => true` in `is_pure_expr_with_params`), `:1141` (complex callee lowered to `__apply`), `:2512` (`eliminate_dead_assigns`)
- **Root cause:** Game lowering treats any lambda expression as pure without inspecting its body. An immediately-invoked lambda wrapping an effectful adversary call `((x) => A.guess(x))(0)` is classified pure; dead-assignment elimination removes `y = ...` entirely. Direct `A.guess(0)` is modeled effectful and rejected, so wrapping it in a lambda flips BURNT to `PROOFED`.
- **Repro (`lambda_pure.oven`):**
```oven
level L2
game G0(A):
  y = ((x) => A.guess(x))(0)
  return 0
game G1(A):
  return 0
theorem t_lambda_pure
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 0
```
```sh
oven bake --no-lean --format json lambda_pure.oven       # EXIT 0 Proofed (L2)
oven bake --no-lean --format json lambda_pure_l3.oven    # EXIT 0 Proofed (L3)
oven bake --no-lean --format json lambda_pure_ctrl.oven  # direct A.guess: EXIT 5 Burnt
```
- **Observed:** `lambda_pure` exit `0`, `ok:true`, `verdict:"Proofed"`, `stage:"certify"`, only `W_PROVER_UNLINKED_GAMES`; plain `== ProofOven Bake [◌ PROOFED]`, `✓ verified G0 ~> G1 by egg | loss: 0`. L3 variant also exit `0` `Proofed`. Direct effectful control exits `5`, `Burnt`, `E_PROVER_REWRITE_FAIL`.
- **Ground truth:** Beta-reduction makes `((x) => A.guess(x))(0)` equal `A.guess(0)`; the adversary call is stateful/effectful and cannot be erased. `G0` is not equivalent to `G1` at loss 0.
- **Expected:** Analyze lambda bodies for effects/adversary calls; do not classify lambdas as pure unconditionally; `G0 ~> G1` must fail BURNT (same as direct control).
- **Fix:** In `is_pure_expr_with_params`/`collect_impure_fns`, recursively inspect `CanonExpr::Lambda` body for effectful calls/oracles/aborts and propagate impurity; inline beta-reduction before purity/dead-code classification, and never dead-eliminate calls through lambda/`__apply`.

---

### `EXT-GW5-130` — Critical — V3 `trusted_instance` allowlist accepts non-prime-order named groups as `PrimeOrderGroup`

- **Category:** 4 / 7 (Invalid trusted-instance guard acceptance / wrong group assumption) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-certcheck/src/core_v3.rs:1721-1804` (trusted-instance allowlist at `:1784-1797`); mirror `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:1335-1377`
- **Root cause:** V3 certificate trusted-instance allowlist recognizes names like `BabyJubJub`, `ed25519`, `curve25519`, and `Goldilocks` as satisfying `PrimeOrderGroup`, although these groups are not prime-order (Ed25519/Curve25519 cofactor 8, BabyJubJub/Jubjub cofactor 8, Ed448/X448 cofactor 4; Goldilocks is not a prime-order group). Accepting these declarations misstates the DDH group assumption while the cert is dual-certified.
- **Repro:** Take genuine V3 certificate from `tests/phase11_slice1/elgamal_ind_cpa_v3.oven`, mutate only `trusted_instance` and reseal `core_blake3` to `BabyJubJub satisfies PrimeOrderGroup` (`elgamal_baby.json`), `ed25519` (`elgamal_ed25519.json`), `curve25519` (`elgamal_curve25519.json`), `goldilocks` (`elgamal_goldilocks.json`).
```sh
oven verify-cert elgamal_baby.json --both --format plain   # EXIT 0, dual-certified ACCEPTED
oven verify-cert elgamal_ed25519.json --format plain       # EXIT 0
oven verify-cert elgamal_curve25519.json --format plain    # EXIT 0
oven verify-cert elgamal_goldilocks.json --format plain    # EXIT 0
oven verify-cert elgamal_Z_15.json --format plain          # control Z_15: EXIT 3 rejected
```
- **Observed:** `elgamal_baby` `--both` exit `0`:
```text
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Axioms   [Quot.sound, propext] (forbidden: 0)
```
ed25519/curve25519/goldilocks Rust-only also exit `0` `ACCEPTED`. Control `Z_15 satisfies PrimeOrderGroup` exits `3`, `REJECTED: unrecognized or non-prime-order trusted_instance group Z_15`.
- **Ground truth:** These named curves/groups are not prime-order groups; claiming `PrimeOrderGroup` is false. ElGamal IND-CPA DDH proof is over a prime-order group (or explicitly modeled cofactor/prime-order subgroup with proper encoding/hash-to-subgroup). `Z_15` control is rejected only because not in allowlist.
- **Expected:** Only accept groups actually proven prime-order (or require explicit subgroup/cofactor handling in scheme/model); reject false `PrimeOrderGroup` claims for cofactor curves/Goldilocks or model them as non-prime-order.
- **Fix:** Replace/extend hardcoded allowlist with verified group metadata (order, cofactor, prime subgroup, generator, encoding) and reject claims where cofactor != 1 or order composite; if supporting curve25519/ed25519, require explicit prime-order subgroup abstraction and adjust DDH assumptions/proofs; mirror in Lean.

---

### `EXT-GW5-131` — Critical — Game lowering serializes unsupported AST nodes to opaque `Debug` strings, hiding effects and references (false `PROOFED`)

- **Category:** 1 (False PROOFED / unsound lowering) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:1546-1570` (`Stmt::Match` arm lowering), `:1195` (`lower_syntax_expr` catch-all)
- **Root cause:** Unsupported/non-whitelisted statements inside `match` arms (`Verify`/`Assert`, `Sample`, `If`, loops, `Send`, etc.) and unrecognized expression variants are converted to `CanonExpr::Str(format!("{other:?}"))` instead of being lowered semantically or rejected. Effects vanish and variables mentioned only inside the opaque Debug string become invisible to liveness/dead-assignment elimination, so distinct games canonicalize identically.
- **Repro (`match_dead_assert.oven`):**
```oven
level L2
game G0:
  x <-$ Bits(1)
  a = 0
  match x:
    0:
      assert(a == 1)
    _:
      return 0:1
  return 0:1
game G1:
  x <-$ Bits(1)
  a = 1
  match x:
    0:
      assert(a == 1)
    _:
      return 0:1
  return 0:1
theorem t_match_dead_assert
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by egg ()
```
```sh
oven bake --no-lean --format plain match_dead_assert.oven   # EXIT 0 PROOFED
```
- **Observed:** exit `0`, `== ProofOven Bake [◌ PROOFED] ==`, `✓ verified G0 ~> G1 by egg | loss: 0`, Stage 5 `✓ MEETS TARGET · Perfect-IT`; only `W_PROVER_UNLINKED_GAMES`; L3 variant also `Proofed` exit0.
- **Ground truth:** In `G0`, `x=0` half the time then `assert(a==1)` fails (`a=0`), so `G0` aborts with probability 1/2. In `G1`, `a=1`, so the assert always succeeds and `G1` never aborts. They are not perfectly equivalent at loss 0.
- **Expected:** Lower all match-arm statements/expression variants semantically or fail closed (`E_PROVER_REWRITE_FAIL`/unsupported), never serialize to opaque Debug strings; preserve variable references/effects for liveness.
- **Fix:** Replace wildcard/Debug-string fallback with explicit per-node lowering or `Err(unsupported)` fail-closed; make AST→Canon lowering total over statement/expression enums; add compile-time exhaustiveness or test enumerating all AST variants to ensure no silent stringification.

---

### `EXT-GW5-132` — High — Keyspace entropy model overestimates symbolic modulo: `key = k % k` scores 128 bits `MeetsTarget`

- **Category:** 7 (Wrong bit-security / false `MeetsTarget`) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/keyspace.rs:1602-1658` (`BinOp::Mod` entropy branch)
- **Root cause:** Unlike `Xor`/`Sub`/`Add`/`Div`, the `Mod` entropy arm neither detects algebraically cancelling operands (`same_expr_key`) nor constrains result when divisor is symbolic. For `k % k` with `k <-$ Bits(128)`, divisor is not a known constant, so it falls through to `cap_by_width(sum_sources(sources), max_width)`, preserving full 128-bit entropy although `k % k == 0` always.
- **Repro (`ks_modself.oven`):**
```oven
level L2
secparam lambda = 128
game Real:
  k <-$ Bits(128)
  key = k % k
  m <-$ Bits(128)
  return AES128.encrypt(pt = m, key = key)
game Ideal:
  m <-$ Bits(128)
  return 0:128
theorem t_modself
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by admit("x") | loss: Adv(PRP(AES128))
```
```sh
oven estimate --format json ks_modself.oven   # EXIT 0 MeetsTarget 128 b
oven estimate --format json ks_subself.oven   # key=k-k control: EXIT 4 0 b
oven eval modself_rt.oven 'f(0x1234567890abcdef1234567890abcdef:128)' --format plain # 0
```
- **Observed:** `ks_modself` exit `0`, `ok:true`, `status:"MeetsTarget"`, `overall_provable_bits:128.0`, bottleneck `PRP(AES128)`, component `Grover/KeySearch(AES-128)`, `meets_target:true`. Control `key = k - k` exits `4`, `BelowTarget`, `0.0` bits, `E_COMPLEX_BELOW_TARGET`. Runtime `f(k)` prints `0`.
- **Ground truth:** `k % k` is identically 0 for all k (given non-zero k; 0%0 same bitstring edge); `key=0` has 1 possible value/0 bits entropy, so AES key search is 0 bits, not 128. Must be BelowTarget.
- **Expected:** Entropy analysis must detect identical-operand modulo (`x % x -> 0`, 0 bits) and more generally symbolic correlated modulo should not preserve full operand entropy; fail closed/conservative bound if unknown.
- **Fix:** Add `same_expr_key(lhs, rhs)` handling to `BinOp::Mod` (entropy 0), treat non-constant symbolic modulus conservatively (e.g., cap by possible residues/width), and parity-test entropy rules across Xor/Sub/Add/Div/Mod/Shifts/bitwise ops.

---

### `EXT-GW5-133` — Critical — Block-comment `@allow(two_time_pad)` bypasses Stage-1 nonce-reuse gate (raw-source allow scanner)

- **Category:** 1 (False safe / missed nonce reuse) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:1550-1577,224,243` (`file_allows_two_time_pad` scans raw source lines with `trimmed.contains("two_time_pad")` without tokenizing/excluding comments); analogous raw-source allow scanning in `primitives.rs:3472-3509`, `typecheck.rs:2744-2772`
- **Root cause:** `@allow(two_time_pad)` detection uses substring search over untokenized raw source lines, including comments. Placing `@allow(two_time_pad)` inside a `/* ... */` block comment silently sets file-wide `allow_two_time_pad`, downgrading `E_TYPE_NONCE_REUSE` to warning `W_TYPE_KEY_REUSE_ALLOWED` and making `check` exit 0 on a real two-time-pad reuse.
- **Repro (`twotime_comment_bypass.oven`):**
```oven
/*
@allow(two_time_pad)
*/
level L1
protocol TwoTime
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      r <-$ Bits(128)
      m1 <-$ Bits(128)
      m2 <-$ Bits(128)
      c1 = r xor m1
      c2 = r xor m2
    Alice -> Bob: (c1, c2)
```
```sh
oven check --format plain twotime_comment_bypass.oven   # EXIT 0 WARNING
oven check --format plain twotime_ctl.oven              # no comment: EXIT 5 E_TYPE_NONCE_REUSE
```
- **Observed:** bypass exit `0`, `0 error(s), 1 warning(s)`, `[W_TYPE_KEY_REUSE_ALLOWED] @allow(two_time_pad) suppressed one-time key/nonce reuse on 'r'`. Control identical without comment exits `5`, `E_TYPE_NONCE_REUSE`, `0 warnings`. Both files have identical digest `c7dc13c7b389b2aa` (only comment differs).
- **Ground truth:** A comment is not an attribute/directive; `@allow(two_time_pad)` inside `/* ... */` must not be recognized. Two-time pad reuse must remain `E_TYPE_NONCE_REUSE`/exit5.
- **Additional round-15 manifestation (same root cause):** same block comment before `level L2` function `f(m1,m2)` with two XORs gives `check` exit `0` with only `W_TYPE_KEY_REUSE_ALLOWED` warning; `bake --no-lean` exits `3` `Underbaked` with warning instead of `E_TYPE_NONCE_REUSE`. Function-scope reuse is suppressed identically.
- **Expected:** Parse allow directives from tokens/AST only, never raw substring scan; comments/strings must not suppress security diagnostics.
- **Fix:** Replace `file_allows_two_time_pad`/other raw-source `contains` allow scanners with lexer/token/AST-based attribute extraction (e.g., actual `@allow` annotation tokens at top level); add unit tests for comments/strings/identifiers containing directive text.

---

### `EXT-GW5-134` — Critical — `trace_equiv` static-equivalence closure cap silently returns `Equivalent` after 16 rounds

- **Category:** 1 (False `Equivalent` / hidden truncation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:954` (`for _round in 0..16`), `:884` (`entries.len() >= max_terms`), `:841` (`Equivalent` return)
- **Root cause:** `compute_biframe_closure` stops after fixed 16 projection/destructor rounds and `max_terms` caps, but does not propagate truncation flags to `StaticEquivResult::Inconclusive`. After cap exhaustion it falls through to `Equivalent`. A static-equivalence distinguisher requiring >16 projections is missed.
- **Repro (`deep_pair_fresh30.oven`):** 30 nested pair projections containing `diff(s1,s2)` vs `diff(s1,s3)` and outputs `t0,t1`; attacker can distinguish via `fst^30(t0)` vs `t1`.
```sh
oven attack --pillar equiv --format json deep_pair_fresh30.oven  # EXIT 0 equivalent
oven attack --pillar equiv --format json deep_pair_fresh10.oven  # depth 10 control: EXIT 5 distinguished
```
- **Observed:** depth30 exit `0`, `ok:true`, `trace_equiv:[{"protocol":"DeepPairRelFresh30","status":"equivalent","verdict":{"Equivalent":{"max_depth_reached":8,"nodes_explored":9,"static_checks":4}}}]`. Depth10 control exits `5`, `status:"distinguished"`, `reexecuted_verified:true`, equality test `ax_1 == fst^10(ax_0)` true Left (s1==s1) false Right (s3!=s2).
- **Ground truth:** On Left both branches use `s1`, so `fst^30(t0)=s1=t1`; on Right `fst^30(t0)=s2 != s3=t1`, so attacker distinguishes with equality. Must not be `Equivalent`.
- **Expected:** When closure/depth/term caps stop before fixed point, return `Inconclusive`/budget error, never `Equivalent`.
- **Fix:** Propagate `truncated`/limit-hit flags from `compute_biframe_closure` (round cap, max_terms cap, node cap) to result; return `Inconclusive` on any truncation; increase depth only with explicit complete/unbounded closure guarantee.

---

### `EXT-GW5-135` — Critical — `Stmt::Match` freshness merge is arm-order dependent and drops earlier-arm aliases, hiding OTP reuse

- **Category:** 1 (False safe / missed nonce reuse / invariance violation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:734-743` (`merged.merge_branches(&arm_env, env)`), `:164-196` (`merge_branches` overwrites `self.bindings = next_bindings` from only its two arguments)
- **Root cause:** In match-arm analysis, each arm is merged into a running `merged` environment via `merge_branches(&arm_env, &original_env)`. `merge_branches` recomputes `bindings` intersection using only current arm and original env, discarding aliases accumulated from prior arms. Final alias set depends on arm order; swapping semantically equivalent arms changes whether OTP reuse is detected. Same overwrite affects `ct_bindings` and `consts`.
- **Repro (`match_order_clean.oven` vs `match_order_leak.oven`):** identical protocol except match arm order:
```oven
      c1 = r xor m1
      z = r
      match sel:
        1 => { z = r; 0 }   // clean version: 1 then 0
        0 => { z = m2; 0 }  // leak version swaps 0 and 1
      c2 = z xor m2
```
When `sel==1`, `z=r`, so `c2 = r xor m2` reuses pad `r` already used in `c1`.
```sh
oven check --format plain match_order_clean.oven  # arms 1,0: EXIT 0, 0 errors
oven check --format plain match_order_leak.oven   # arms 0,1: EXIT 5 E_TYPE_NONCE_REUSE
```
- **Observed:** arms `1,0` exit `0`, `0 error(s), 0 warning(s)`; swapped arms `0,1` exit `5`, `E_TYPE_NONCE_REUSE` on `r` at `c2 = z xor m2`. Files are semantically identical (sel is fresh bit).
- **Ground truth:** Arm order cannot affect semantics; reuse exists on `sel==1` path regardless of arm syntax order. Both must flag `E_TYPE_NONCE_REUSE`.
- **Additional round-15 manifestation of same `merge_branches` root cause (differing sample bindings dropped):** `fresh_if_merge.oven`: `r <-$ Bits(128); if sel: r <-$ Bits(128); c1=r xor m1; c2=r xor m2`. Branch intersection keeps only bindings identical in both branches, so merged env loses sample binding for `r` entirely; `oven check fresh_if_merge.oven` exit `0` `Ok` diagnostics `[]`, while no-`if` control `fresh_if_merge_ctrl.oven` exits `5` `E_TYPE_NONCE_REUSE`; `oven bake fresh_if_merge_bake.oven` exits `0` `Proofed`. Both branches use same pad for two masks, so must flag reuse. Fix `merge_branches` to preserve/union possible `Binding` alternatives (sets/lattice) for differing sample bindings as well as order-independent intersection semantics; fail closed on ambiguity.
- **Expected:** Compute intersection/fixpoint over all arms' environments associatively (order-independent), preserving accumulated aliases from previous arms; both files exit5.
- **Fix:** Fix `merge_branches` to intersect with `self`'s existing accumulated bindings (or collect all arm envs and fold intersection from original env exactly once) AND represent differing sample bindings as branch alternatives/conservative taint rather than dropping them; clone running merged env seeds per arm; add order-permutation and if-resample reuse tests for match/if branches.

---

### `EXT-GW5-136` — Medium — Lexer panic on malformed `\x` string escape before multibyte UTF-8

- **Category:** 4/robustness (Parser panic/DoS) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-syntax/src/lexer.rs:689-699` (`lex_hex_escape`, `let slice = &self.src[self.pos..self.pos + count];` at `:693` slices byte range without UTF-8 boundary check)
- **Root cause:** On `\x` escape, lexer slices two bytes at `self.pos` before checking ASCII hex digits or char boundaries. If next character is multibyte (e.g. `€`, 3 bytes), `self.pos + 2` lands mid-character and Rust string slicing panics instead of returning syntax error.
- **Repro (`hexescape.oven`):**
```oven
level L1
fn f() -> Str:
  return "\x€a"
```
```sh
oven check --format plain hexescape.oven
```
- **Observed:** exit `101` panic:
```text
thread 'main' panicked at crates/proofoven-syntax/src/lexer.rs:693:30:
end byte index 38 is not a char boundary; it is inside '€' (bytes 36..39 of string)
```
- **Ground truth/expected:** Malformed escape must yield a clean diagnostic (`E_SYN_UNEXPECTED_TOKEN`/invalid hex escape), never panic/abort; malformed stdlib/parser inputs should not crash CLI.
- **Fix:** Check `self.pos + count <= self.src.len()` and `self.src.is_char_boundary(self.pos + count)` before slicing, or operate on bytes and validate ASCII hex digits without string slicing; add fuzz/panic tests for malformed escapes with multibyte chars, EOF, and combining marks.

---

### `EXT-GW5-137` — Critical — Module-nested protocols bypass symbolic lowering: auto `attack` reports NO ATTACK, explicit engines MODEL-ILLFORMED

- **Category:** 1 (False safe / false NO ATTACK; engine dispatch scope mismatch) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:143-160` (`collect_protocol_names_with_network` recursively collects module-nested protocols), `proofoven-engines/src/ir_model.rs:408-434` (`lower_to_symbolic_model`/`lower_named_protocol` scan only top-level `source.items`), `bake.rs:264-330` (auto path discards lowering errors when `explicit == false`)
- **Root cause:** Engine dispatch discovers module-nested protocol names recursively, but the symbolic lowering only searches top-level items. In default auto mode lowering errors are discarded, so nested protocols are silently skipped and `attack` returns `NO ATTACK`/exit0 with `symbolic_engines:null`. Explicit `--engine both` surfaces the mismatch as `MODEL-ILLFORMED`.
- **Repro (`module_proto.oven`):**
```oven
level L1
module M:
  protocol ModLeak
    threat malicious static (1-of-2, PPT)
    parties: Alice, Bob
  :
    round 1:
      Alice:
        s <-$ Bits(128)
      Alice -> Bob: s
```
```sh
oven check --format json module_proto.oven                    # EXIT 0 ok:true
oven attack --format json module_proto.oven                   # EXIT 0 NO ATTACK
oven attack --engine both --format json module_proto.oven     # EXIT 1 MODEL-ILLFORMED
oven attack --format json top_proto.oven                      # identical top-level: EXIT 5
```
- **Observed:** auto `attack` exit `0`, `{"ok":true,"exit_code":0}`, 0 witnesses, no diagnostics, `symbolic_engines:null`. `--engine both` exit `1`, `ok:false`, `E_SYN_UNEXPECTED_TOKEN`, `MODEL-ILLFORMED ... lowering failed: protocol 'ModLeak' not found`. Top-level control exits `5` (replayed symbolic attack).
- **Ground truth:** `ModLeak` is the same plaintext-fresh-secret protocol and must get the same attack analysis as top-level protocol; skipping it yields false `NO ATTACK`.
- **Expected:** Symbolic lowering resolves module-qualified protocol names recursively, or auto/explicit engine paths fail closed consistently when protocol not found; never silently omit declared protocols.
- **Fix:** Use the same scoped declaration collector in lowering (qualified names/module env) as in discovery; never discard explicit engine lowering errors in auto mode; fail closed or report unsupported if protocol cannot be lowered.

---

### `EXT-GW5-138` — Critical — `cook --to rust --verify-aeneas` fabricates `VERIFIED` from exit-0 tools without artifacts/Lean verification

- **Category:** 1 (False `VERIFIED` / false translation certificate) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/cook.rs:850-935` (`run_aeneas_pipeline` returns `{"status":"verified"}` solely on charon/aeneas exit0), `:1640-1715` (`cmd_cook` prints VERIFIED and attaches `aeneas_meta`)
- **Root cause:** Aeneas pipeline treats exit code 0 of `charon`/`aeneas` as proof that LLBC extraction and Lean translation succeeded, without checking for `.llbc`/`.lean` output files, compiling Lean, or verifying any theorem/translation condition. Mock commands that do nothing but `exit 0` yield `aeneas.status:"verified"`, `llbc_extracted:true`, and plain `VERIFIED`.
- **Repro (`cook_rust.oven`):** mock `charon`/`aeneas` in `/tmp/.../mockbin` each `#!/bin/sh\nexit 0`.
```sh
PATH=/tmp/.../mockbin:$PATH oven cook --to rust --verify-aeneas --out cookout --format json cook_rust.oven
PATH=/tmp/.../mockbin:$PATH oven cook --to rust --verify-aeneas --out cookout --format plain cook_rust.oven
find cookout -maxdepth 3
```
- **Observed:** exit `0`, JSON `{"ok":true,"to":"rust","aeneas":{"status":"verified","llbc_extracted":true,"aeneas_bin":".../aeneas","charon_bin":".../charon"}}`; plain `Tier 2 Aeneas + Charon LLBC→Lean: VERIFIED`. `find cookout` shows only `cook_rust.rs` and empty `aeneas_lean/` directory; no `.llbc`/`.lean` files.
- **Ground truth:** No LLBC file exists, no Lean was generated/compiled/checked; there is no evidence of a verified translation. Marking it `VERIFIED` is false.
- **Expected:** Require produced `.llbc`/Lean artifacts and compile/kernel-check them (or run real Aeneas verification); otherwise report only command success as unverified/fail closed.
- **Fix:** In `run_aeneas_pipeline`, verify output files exist and non-empty, invoke Lean build/proof check, and set `status:"verified"` only on actual successful verification; otherwise `translated_unverified`/error and do not print VERIFIED.

---

### `EXT-GW5-139` — Critical — Simulator/protocol model-linkage metadata ignored: unrelated `for P realizing F` accepted as `PROOFED`

- **Category:** 1 (False PROOFED / invalid simulation linkage) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:804-808,6444-6488` (`TopDecl::Simulator` stores name/body only; `for_proto`/`realizing` discarded; protocol `realizes` not matched against theorem claim)
- **Root cause:** `analyze_sim_claim_candidate` checks only that simulator name and protocol/functionality names exist; it never verifies `simulator Sim for Proto realizing Func` matches the theorem claim `P realizes F`, nor that `protocol P realizes F` matches. Unrelated simulators/protocols satisfy the claim; V3 synthesis indexes simulator bodies by name only.
- **Repro (`sim_wrong_target.oven`):** theorem `claim: P realizes F`, but simulators declared `simulator Sim_A/Sim_B for OtherProto realizing OtherF`. `sim_proto_wrong_realizes.oven`: `protocol P realizes OtherF` while theorem claims `P realizes F`.
```sh
oven bake --no-lean --format json sim_wrong_target.oven        # EXIT 0 Proofed
oven bake --no-lean --format json sim_proto_wrong_realizes.oven # EXIT 0 Proofed
```
- **Observed:** both exit `0`, `ok:true`, `verdict:"Proofed"`, no diagnostics (only maybe unlinked warning? none). `sim_wrong_target` theorem verdict `Baked`/`Proofed` per JSON.
- **Ground truth:** A simulator for `OtherProto`/`OtherF` does not simulate `P` realizing `F`; protocol declaring `realizes OtherF` cannot discharge a claim `P realizes F`. Both proofs are invalid.
- **Expected:** Validate simulator target protocol/functionality and protocol `realizes` against theorem claim endpoints; reject mismatches (`E_ADEQ_*`/Underbaked).
- **Fix:** Preserve/validate `for_proto` and `realizing` metadata (and protocol `realizes`) in IR/analyzer; require exact endpoint match before accepting simulator cases or V3 synthesis, including module-qualified names.

---

### `EXT-GW5-140` — Critical — `oven attack` drops non-`Raw` Stage-1 errors: invalid Underbaked model returns `ok:true`, exit 0 `NO ATTACK`

- **Category:** 1 (False `ok:true`/false safe on invalid model) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:9543-9547` (`stage1_raw_errors` filters only `Severity::Error && verdict_impact == Raw`), `cmd_attack` final verdict/exit does not fold non-Raw Stage-1 diagnostics
- **Root cause:** Attack's Stage-1 precheck only treats `Raw` errors as fatal. Adequacy errors with verdict impact `Underbaked` (e.g., `E_ADEQ_UNDECLARED_ASSUMPTION`) are discarded; attack proceeds and returns success if no witness, unlike `check`/`bake` which reject.
- **Repro (`attack_adeq_under.oven`):**
```oven
level L1
algebra G : PrimeOrderGroup(secparam = 128)
game G0:
  return 0
game G1:
  return 0
theorem t
  claim: G0 ~= G1
  bound: Adv(DDH(G))
proof:
  G0 ~> G1 by reduce DDH(G) | loss: Adv(DDH(G))
```
```sh
oven check --format json attack_adeq_under.oven   # EXIT 3 E_ADEQ_UNDECLARED_ASSUMPTION
oven bake --no-lean --format json attack_adeq_under.oven # EXIT 3 Underbaked
oven attack --format json attack_adeq_under.oven  # EXIT 0 ok:true
```
- **Observed:** `check`/`bake` exit `3`, `ok:false`, `verdict:"Underbaked"`, `E_ADEQ_UNDECLARED_ASSUMPTION`. `attack` exit `0`, `{"ok":true,"exit_code":0}`, diagnostics `[]`; plain `== ProofOven Attack [NO WITNESS] ==`, `Result NO ATTACK FOUND WITHIN MODEL`.
- **Ground truth:** The model/proof is invalid (uses `DDH` without `assuming`). Attack must fail closed with the Stage-1 error/exit3, not report `NO ATTACK`.
- **Expected:** Fold every Stage-1 `Severity::Error` (Raw/Underbaked/BurntWeak/Burnt) into `attack` verdict/diagnostics/exit; match `check`/`bake`.
- **Fix:** Remove `verdict_impact == Raw` filter or compute worst Stage-1 verdict and propagate all Stage-1 errors/warnings into attack output/diagnostics/exit before running attack pillars; add parity test across check/bake/attack.

---

### `EXT-GW5-141` — High — Source `refine target:` overrides explicit CLI/manifest `--target-bits`, returning false `MeetsTarget`/`Baked`

- **Category:** 7 (Wrong bit-security / target precedence override) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/estimator.rs:1652` (`let target_bits = profile.target_bits.unwrap_or(cfg.target_bits)` gives source refine precedence); `proofoven-cli/src/estimate.rs` reports CLI `target_bits` while estimates use source target
- **Root cause:** Source-level `refine ... target:` overrides `--target-bits`/kitchen target instead of CLI/manifest requirement being minimum. Requested 256-bit target is reported at top-level, but per-estimate target silently becomes 128 and `meets_target`/`Baked` is true.
- **Repro:** `target_override_ctl.oven` = ElGamal IND-CPA proof with source `refine eg_pke_cpa: target: classical 128 bits`.
```sh
oven estimate --target-bits 256 --format json target_override_ctl.oven  # EXIT 0 MeetsTarget
oven bake --no-lean --target-bits 256 --format json target_override_ctl.oven # EXIT 0 Baked
oven estimate --target-bits 256 --format json target_override_256.oven   # source target256: EXIT 4 BelowTarget
```
- **Observed:** source-128/CLI-256: estimate exit `0`, `status:"MeetsTarget"`, top-level `target_bits:256.0`, estimate `target_bits:128.0`, `overall_provable_bits:128.0`, `meets_target:true`; bake exit `0`, `ok:true`, `verdict:"Baked"`, `target_bits:256.0`. Control source-256/CLI-256 exits `4` `BelowTarget` (`estimates[0].target_bits:256`) and bake `BurntWeak` exit4.
- **Ground truth:** CLI `--target-bits 256` requires ≥256-bit security; 128-bit provable security cannot be `MeetsTarget`/`Baked`. Source `refine target` cannot weaken an explicit user/CI requirement.
- **Expected:** Explicit CLI/manifest target takes precedence or effective target is `max(source_target, cli_target)`; `target_bits` top-level and per-estimate agree; exit4/BelowTarget/BurntWeak for 128<256.
- **Fix:** In estimator, clamp/precedence target to explicit external requirement (e.g., `cfg.target_bits` when set by CLI/manifest, otherwise source default; or max of both); propagate effective target into estimate entries/report; test override precedence and mixed source/CLI targets.

---

### `EXT-GW5-142` — Medium — `oven lock` drops package/pack metadata and silently accepts missing declared source directories

- **Category:** 4/robustness (Lockfile integrity/provenance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/kitchen.rs:581` (`collect_oven_files` returns `Ok(())` when dir missing), `:697-698` (`packages: BTreeMap::new(), packs: BTreeMap::new()` hardcoded in `build_lockfile`/`write_lockfile`)
- **Root cause:** Lockfile builder hardcodes empty package/pack maps and never reads manifest `[dependencies.*]`/`[pantry.packs.*]`, so running `oven lock` clobbers package metadata written by `oven pantry install`; `pantry audit` then reports dependencies unlocked. Missing declared `src_dirs`/`test_dirs` are treated as empty rather than error.
- **Repro:**
  - Fresh project with dependency `local-aead` installed via `oven pantry install local-aead --path ./local_pkg`: lock has `[packages.local-aead]`; `oven pantry audit` exit `0` `ok:true`. Then `oven lock --format json` exit `0`, output `lock` has only `files` (no package metadata); lockfile loses `[packages.local-aead]`; `oven pantry audit --format json` now exit `1`, `ok:false`, finding `"unlocked"`: `dependency in ProofOven.kitchen is missing from proofoven.lock` (`target:"local-aead"`).
  - Project with `src_dirs=["missing_src"]`, `test_dirs=["missing_tests"]`: `oven lock --format json` exits `0`, `file_count:0`, `files:{}` with no error/warning despite declared dirs nonexistent.
- **Ground truth:** `oven lock` must preserve/repopulate declared package/pack lock entries (or integrate with pantry install metadata); missing declared source/test dirs are configuration errors, not empty workspaces.
- **Expected:** Lock generation includes manifest dependencies/packs and preserves previously installed metadata; nonexistent declared dirs fail with clear error.
- **Fix:** Populate `packages`/`packs` from manifest/pantry metadata (merge with resolved packages) in `build_lockfile`; error when any declared `src_dirs`/`test_dirs` path is missing; add regression tests for install→lock→audit and missing dirs.

---

### `EXT-GW5-143` — Medium — `bake --emit-cert` emits mixed V3+V1 JSON array that its own `verify-cert` rejects

- **Category:** 4/robustness (Self-inconsistent certificate bundle) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:3835-3888` (mixed bundle array with differing schema versions), `:11730-11775` (`detect_schema_version_v3` inspects only first array item; `cmd_verify_cert` parses entire array as one schema)
- **Root cause:** V3 certificate emission path writes a JSON array `[V3, V1]` when a file has both V3-targeted and generic V1 theorems. `verify-cert` auto-detects schema from first element (`schema_version==3`) and deserializes all elements as V3; V1 item fails as malformed, so a certificate bundle emitted by ProofOven itself cannot be verified.
- **Repro (`mixed_certs.oven` with ElGamal V3 scheme theorem + generic game equivalence theorem):**
```sh
oven bake --no-lean --emit-cert mixed_certs.json --format json mixed_certs.oven # EXIT 0 Proofed
oven verify-cert mixed_certs.json --format json                                 # EXIT 3 rejected
```
- **Observed:** bake exit `0`, `ok:true`, `verdict:"Proofed"`; emitted array schema versions `[3,1]`. `verify-cert` exits `3`, `ok:false`, `accepted:false`, error `cert[1]: malformed ProofCertificateV3 JSON: unknown field axioms ...`.
- **Ground truth:** Own emitted bundle should round-trip/verify; `[V3,V1]` requires per-item schema dispatch (or homogeneous/wrapped certificate bundle).
- **Expected:** `verify-cert` detects schema per array item and validates each with correct V3/V1 checker; emit homogeneous/tagged bundle; self-emitted mixed certs must verify.
- **Fix:** Dispatch each item based on individual `schema_version`/shape, or emit a versioned envelope/separate cert files; add round-trip tests for mixed theorem types and arrays.

---

### `EXT-GW5-144` — Critical — `@constant_time` enforcement model/visitor incomplete: misses secret branches, receive taint, and variable-time ops

- **Category:** 1 (False safe / false `@constant_time` acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:1803-1814` (`Verify`/`Assert` only check_ct_expr, not secret-dependent branch), `:1827-1835` (`Stmt::Recv` doesn't taint pattern bindings), `:1344-1360` (`Expr::Binary` only Div/Mod vartime; Pow ignored), `:1368-1412` (`Expr::Call` vartime only hardcoded lattice methods, misses mod_pow)
- **Root cause:** `@constant_time` verifier uses partial manual AST/op denylist: secret conditions in `verify`/`assert` abort paths are not treated as secret branches; `x <- sk` doesn't update secret state; exponentiation/Pow and number-theoretic `mod_pow` are treated constant-time despite variable-time evaluator algorithms. All violating functions pass `check` with exit0/ok:true.
- **Repro/manifestations:**
```oven
@constant_time fn ct_check(sk: Secret(Bits(128))) -> Bits(128):
  verify sk == 0:128 else abort("leak"); return 0:128          // check exit 0
@constant_time fn ct_check2(sk: Secret(Bits(128))) -> Bits(128):
  assert(sk == 0:128, "leak"); return 0:128                    // check exit 0
@constant_time fn ct_recv(sk: Secret(Bits(128))) -> Bits(128):
  x <- sk; if x == 0:128: return 1:128; return 0:128            // check exit 0
@constant_time fn ct_pow(sk: Secret(Int)) -> Int: return 2 ^ sk // check exit 0
@constant_time fn ct_modpow(sk: Secret(Int)) -> Int: return mod_pow(2, sk, 17) // exit 0
```
- **Controls:** `ct_assign` (`x = sk; if x==0 ...`) exit `1` `E_TYPE_SECRET_BRANCH`; `ct_div` (`sk / 3`) exit `1` `E_TYPE_SECRET_VARTIME_OP`.
- **Observed:** all violating functions exit `0`, `ok:true`, `diagnostics:[]`; controls fail as above.
- **Ground truth:** Secret-dependent abort (`verify`/`assert`), branches derived from received secret values, secret-exponent `^`, and `mod_pow` with secret exponent have secret-dependent timing/termination or variable-time implementations; `@constant_time` claim is false.
- **Expected:** Exhaustive constant-time analysis: treat `Verify`/`Assert` conditions as secret branches, propagate taint through `Recv`/all bindings, model exponentiation/modular exponentiation as vartime for secret exponents, default-deny unknown secret-dependent ops; emit `E_TYPE_SECRET_BRANCH`/`E_TYPE_SECRET_VARTIME_OP`.
- **Fix:** Refactor constant-time analyzer around exhaustive AST visitor and taint state (all statement variants propagate bindings; all conditional/aborting constructs branch-check), expand vartime operation model/default-deny for secret operands (Pow/mod_pow etc), and add differential tests for every AST/operator variant.

---

### `EXT-GW5-145` — Critical — Cross-party read isolation bypassed by uppercase-call heuristic, container projection, and global-name shadowing

- **Category:** 1 (False safe / cross-party private read accepted) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:5936-5997` (`collect_transmitted_idents`; `is_msg_ctor` at `:5966` treats any uppercase callee not crypto-denylisted as transparent message constructor; `Expr::Index`/`Field` at `:5956-5964` adds whole base container), `:5889-5899` (`check_party_read` early-returns if `global_names.contains(var)`)
- **Root cause:** Receiver visibility analysis is AST-shape/name-based and over-approximates what was transmitted: (1) any uppercase-named callee `Wrap(sk)` is treated as transparent constructor, marking `sk` visible; (2) sending `pair.0` marks whole container `pair` visible, letting Bob read `pair.1`; (3) a top-level declaration with same name `sk` suppresses cross-party read of Alice's party-local `sk`. All yield check exit0/ok:true.
- **Repro/manifestations:** `xp_wrap.oven` (`Alice -> Bob: Wrap(sk); Bob: x=sk`), `xp_container.oven` (`Alice -> Bob: pair.0; Bob: x=pair.1` where `pair=(pub,sk)`), `xp_global.oven` (`const sk=0:128; Alice samples sk; Bob reads sk`), all exit `0`, `ok:true`, diagnostics `[]`. Control `xp_direct.oven` (`Alice -> Bob: m=H(sk); Bob: x=sk`) exits `1`, `E_TYPE_CROSS_PARTY_READ`.
- **Ground truth:** `Wrap(sk)` transmits `sk` only through an opaque function (or at minimum is not proven to hide it); Bob must not read Alice-private `sk`; sending `pair.0` reveals only field 0, not field 1; top-level const with same name must not shadow party-local private state. All three are cross-party private reads.
- **Expected:** Per-path/value-level visibility: only explicitly modeled public constructors/hiding functions may declassify arguments (uppercase name never grants transparency); container projection reveals only selected field/element, direct reference to whole container not other fields; variable scoping must use party-local declaration before global names; reject with `E_TYPE_CROSS_PARTY_READ`.
- **Fix:** Replace uppercase/name heuristics with explicit whitelist of known message constructors/crypto hide functions; represent visibility per value path/projection rather than container-granularity; resolve party-local identifiers with proper lexical scope so global declarations don't hide local cross-party reads; fail closed on unknown constructors.

---

### `EXT-GW5-146` — Critical — Termination checker accepts `Int` measures as well-founded; negative input recursion bypasses `decreases`

- **Category:** 1 (False termination/well-foundedness; soundness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:6382-6460` (`check_decreases_measures` doesn't require Nat/non-negative measure), `:7002-7050` (`measure_strictly_decreases`), `:7173-7220` (`expr_strictly_smaller_than_var`)
- **Root cause:** `decreases n` is accepted for `Int` parameters and `n - 1` / `n/2` / `n>>1` are treated as strictly decreasing on all integers. Integer order is not well-founded for negatives (`-1 -> -2 -> ...`), and floor division `-1/2 == -1` never decreases. At L3 this passes termination checks for a function that overflows stack at `f(-1)`.
- **Repro (`term_sub.oven`):**
```oven
level L3
fn f(n: Int) -> Int decreases n:
  if n == 0:
    return 0
  return f(n - 1)
```
```sh
oven check --format json term_sub.oven   # EXIT 0 ok:true
oven eval term_sub.oven 'f(-1)' --format plain # EXIT 1 call stack overflow
oven eval '(-1) / 2' --format plain      # EXIT 0 -> -1
oven check --format json term_shift.oven # f(n>>1): EXIT 0
```
- **Observed:** `term_sub` check exit `0`, `ok:true`, diagnostics `[]`; runtime `f(-1)` exits `1` stack overflow; `(-1)/2` evaluates `-1`. `term_shift` (`decreases n`, recurse `f(n>>1)`) also check exit0 (overflow on negative bit-shift value too).
- **Ground truth:** `f` does not terminate on negative inputs (`-1 -> -2 -> ...`); `n/2` with floor semantics doesn't strictly decrease negative odd values; an `Int` measure is not well-founded. L3 termination soundness claim is false.
- **Expected:** Require `Nat`/proven non-negative measures (or explicit non-negativity proof/guard) for structural `decreases`; for `Int`, reject unless a well-founded variant bound proves nonnegative; handle floor div/shift behavior for negative values correctly; fail closed at L3.
- **Fix:** In `check_decreases_measures`, require measure type `Nat` or a proven `n >= 0` precondition; reject `Int`/signed measures otherwise; validate `n/2`/`n>>1` strictly decrease only under non-negativity; add runtime/termination regression tests with negative inputs.

---

### `EXT-GW5-147` — Medium — Declarative plugin strict condition `secparam > N` is evaluated as `secparam >= N`

- **Category:** 4 (Guard/policy false negative) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/plugin_registry.rs:944-956` (`parse_declarative_cond` maps both `BinOp::Ge` and `BinOp::Gt` to `DeclarativeRule::MinSecParam(n)`), `:1068-1100` (`MinSecParam` flags only `val < min_bits`)
- **Root cause:** Parser collapses strict `>` and non-strict `>=` comparisons into same `MinSecParam` rule; `MinSecParam` fails only when `val < n`, so `secparam > 128` does not flag `secparam lambda = 128` even though equality violates strict inequality.
- **Repro (`plugin_gt.oven`):**
```oven
level L1
secparam lambda = 128
detector StrictLambda on proto:
  code = "E_POLICY_STRICT_LAMBDA"
  severity = "error"
  secparam > 128
  repair_hint = "Raise secparam above 128."
```
```sh
oven attack --plugin StrictLambda --pillar proto --format json plugin_gt.oven    # EXIT 0, findings []
oven attack --plugin StrictLambda --pillar proto --format json plugin_min129.oven # min_secparam=129: EXIT 5, finding
```
- **Observed:** `plugin_gt` exit `0`, `ok:true`, `plugin_audit.findings:[]`; control with `min_secparam = 129` exits `5` and reports `E_POLICY_STRICT_LAMBDA` for `lambda=128` (`witness: secparam lambda = 128 < 129`).
- **Ground truth:** `128 > 128` is false; strict `>` policy must fire at equality (minimum allowed would be 129). Collapsing to `>=` is wrong.
- **Expected:** Preserve strict vs non-strict threshold; `>` should fail when `val <= n`, `>=` when `val < n`; report finding/exit5 for `plugin_gt`.
- **Fix:** Add distinct rule variant (e.g., `MinSecParamStrict`) or store strict flag in `MinSecParam`; parse `Gt` vs `Ge` separately; evaluate `val > min` vs `val >= min`; add boundary tests.

---

### `EXT-GW5-148` — Critical — Canonical value serialization is type/boundary-ambiguous: ZKP proofs and signatures verify for different values; multi-arg hashes collide

- **Category:** 1 (False verification / statement-message substitution) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/mod.rs:131-215` (`value_to_bytes_compact` erases type tags/uses unescaped concatenation), `proofoven-eval/src/stdlib/crypto.rs:4297-4302` (`encode_hash_inputs` concatenates argument serializations with no framing), consumers `stdlib/zk_and_helpers.oven:72-154` (`ZKP.prove/verify`), `crypto.rs:4547-4780` (BLS/FROST/AdaptorSig hashing), `:7152-7178` (BLS sign/verify)
- **Root cause:** Compact value serialization does not encode types or lengths. `"abc"`, `Hex("616263")`, and `[97,98,99]` serialize identically; empty `Str`/`Bytes`/`List`/`Tuple`/`Unit` all serialize to empty bytes. `encode_hash_inputs` concatenates multiple argument encodings with no framing. Any protocol/verifier that binds `SHA256(value_to_bytes_compact(value))` or hashes message arguments therefore treats distinct values as identical: a valid ZKP proof or BLS signature transfers across different typed values, and multi-argument hashes collide.
- **Repro/manifestations:**
```oven
// zk_collide.oven
fn test_collide() -> Tuple:
  proof = ZKP.prove("tag", "abc", "witness")
  return (ZKP.verify("tag", "abc", proof),
          ZKP.verify("tag", Hex("616263"), proof),
          ZKP.verify("tag", [97, 98, 99], proof))
// bls_collide.oven
sk = 12345; pk = BLS12_381.generator_g2()*sk; sig = BLS12_381.sign(sk, "abc")
return (BLS12_381.verify(pk,"abc",sig),
        BLS12_381.verify(pk,Hex("616263"),sig),
        BLS12_381.verify(pk,[97,98,99],sig))
// hashargs.oven
a = SHA256(Utf8("ab"), Utf8("c")); b = SHA256(Utf8("a"), Utf8("bc")); c = SHA256(Utf8("abc"))
return (a == b, b == c)
```
```sh
oven eval --format plain zk_collide.oven 'test_collide()'   # (true, true, true)
oven eval --format plain bls_collide.oven 'probe()'         # (true, true, true)
oven eval --format plain hashargs.oven 'probe()'            # (true, true)
```
- **Observed:** all exit `0`: ZKP proof for statement `"abc"` verifies for `Hex("616263")` and `[97,98,99]`; BLS signature over `"abc"` verifies for `Hex("616263")` and list-of-bytes; `SHA256("ab","c") == SHA256("a","bc") == SHA256("abc")`.
- **Ground truth:** Those are distinct values of distinct types (or different argument tuples); a proof/signature bound to one statement/message must not verify for another, and multi-argument hashes must be injective/domain-separated (length-prefixed or tuple encoding). Current behavior allows statement/message substitution and hash collisions.
- **Expected:** `ZKP.verify` rejects different typed values; BLS verify rejects different message value; `SHA256("ab","c") != SHA256("a","bc")`.
- **Fix:** Replace compact concatenation with canonical injective encoding: explicit type tags, length prefixes, element counts, unambiguous map/struct/tuple framing; domain-separate and length-prefix multi-argument hash encoding. Migrate all consumers (ZKP, BLS, FROST, AdaptorSig, hash builtins) to the canonical serializer with cross-type substitution tests.

---

### `EXT-GW5-149` — Critical — Threshold ElGamal DLEQ proof omits `c2`/outer tag/statement context; tampered ciphertext and wrong-tag replay accepted

- **Category:** 1 (False verification / proof-context substitution) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/crypto.rs` (`threshold_exp_dleq_challenge` ~5382-5406 omits `c2`; `verify_dleq_proof` ~4603-4672; `verify_zkp_proof` DLEQ branch ~4674-4700 ignores caller tag/other statement tuple fields; `combine_dlog_small` ~5782-5834 trusts `d_r.c2`), `stdlib/self_hosted.rs:2867-2893` (dispatch)
- **Root cause:** DLEQ challenge binds `(tag, curve, g, pk_share, c1, share, a1, a2)` but not `c2` (or harness round). `ZKP.verify` for a `DLEQProof` extracts `ThresholdPartialDec` map and calls `verify_dleq_proof(d_r, proof, None)`, ignoring outer requested `tag` and other tuple elements. `verify_partial_dec`/`combine_dlog_small` accept the proof and trust untrusted `d_r.c2`. A server can alter `c2` arbitrarily while keeping the proof valid, changing combined plaintext (`5`→`8`), and replay under wrong tag/statement.
- **Repro (`theta3.oven`):**
```oven
enc = ElGamal.ThresholdExp(Ristretto255, "2-of-2")
(pk, sk_s, sk_l) = enc.keygen()
(ct, wit) = enc.encrypt(pk, 5)
(d_r, pi) = enc.partial_dec_with_proof(sk_s, ct, "round-1")
G = Ristretto255.generator()
d_r2 = d_r
d_r2["c2"] = d_r["c2"] + G * 3
return (ZKP.verify("round-1", (1, d_r), pi),
        ZKP.verify("totally-wrong-tag", (999, d_r), pi),
        ZKP.verify("round-1", (2, d_r2), pi))
```
Direct combine variant `theta2.oven`: verifies/combines original `(true,5)`, then tampered `d_r2` `(true,8)`.
```sh
oven eval --format plain theta3.oven 'probe()' # (true, true, true)
oven eval --format plain theta2.oven 'probe()' # (true, 5, true, 8)
```
- **Observed:** both exit `0`. Proof verifies under `"totally-wrong-tag"` with statement `(999,d_r)`, and after changing `d_r["c2"]` by `G*3`; `verify_partial_dec` returns true for tampered share and `combine_dlog_small` returns plaintext `8` instead of `5`.
- **Ground truth:** DLEQ must bind full partial-decryption statement including `c2` and outer tag/round; tampering `c2` or changing tag/statement must invalidate proof and combination must not accept unbound `c2`.
- **Expected:** tampered/wrong-tag verifications `false`; combine rejects or returns original `5`, never `8`.
- **Fix:** Include `c2` (and full statement including outer tag/round/context) in DLEQ challenge/transcript; verify exact proof type/tag/statement tuple in `ZKP.verify`; `combine_dlog_small` must verify proof against the actual ciphertext/share it uses and reject mismatched wrapper fields; add tamper/replay tests.

---

### `EXT-GW5-150` — Medium — Property trials share mutated root-scope globals; `reset_for_trial` truncates scopes without restoring bindings

- **Category:** 6 (Evaluator lifecycle / false property failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs:732-760` (`reset_for_trial` truncates `scopes` to index 1 without restoring `scopes[0]`), `proofoven-eval/src/runner.rs:86-95` (single EvalSession reused across all property trials), `:193-225` shrink loop, `:634-660` scheme auto-properties
- **Root cause:** Root user bindings (`scopes[0]`) cloned once into session are not snapshotted/restored between trials. A top-level mutable binding modified in trial 1 persists into later trials, so property outcomes depend on execution order/history rather than isolated trial seed.
- **Repro (`state_leak.oven`):**
```oven
level L1
counter = 0
property "each trial starts from pristine global state" (trials = 4):
  counter = counter + 1
  assert(counter == 1, "global state leaked across property trials")
```
```sh
oven test --format plain state_leak.oven
oven test --format json state_leak.oven
```
- **Observed:** exit `1`, `1 FAILED`, property trials `2`, detail `assertion failed: global state leaked across property trials (left: 2 == right: 1)`; JSON `results[0].outcome.error` same, `trials:2`.
- **Ground truth:** Each trial should start from pristine initial program state (`counter=0` then increment to 1), so all trials satisfy `counter==1`; leaking `2` into trial 2 is evaluator state contamination and yields false property failure.
- **Expected:** Property passes 4/4 (subject to random behavior, this deterministic property should pass); each trial isolates root bindings snapshot.
- **Fix:** Snapshot initial root scope in session and restore it in `reset_for_trial` (plus clear other mutable evaluator state/VM memory) before each trial/shrink; add state-isolation property regression for top-level bindings and scheme auto-properties.

---

### `EXT-GW5-151` — Critical — Stage-1 static checking omits protocol/functionality/game/simulator bodies; ill-typed and undefined protocol/game code accepted and `PROOFED`

- **Category:** 1 (False `ok:true` / false `PROOFED`; Stage-1 checker traversal gap) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:10648-10893` (`check_types_in_scope` has no arms for `TopDecl::Protocol`, `Functionality`, `Game`, `Simulator`, `Oracle`, `Assumption`, `Refine`), `:8999-9057` (`check_leak_and_output_names_in_stmts` skips assignment RHS/conditions/sends/verifications), `:9059-9123` (`check_protocol_names` only checks `output`/`leak` and collects bindings), `:8757-9098` (dispatch)
- **Root cause:** Protocol/functionality/game/simulator bodies are never passed through the name/type checkers. `check_types_in_scope` typechecks fn/zk_tx/tests/reductions/modules but silently skips Protocol/Functionality/Game/Simulator/Oracle/Assumption/Refine declarations; protocol name resolution is a reduced visitor checking only `output`/`leak`, not assignment RHS, conditions, sends, handlers, or verifications. Stage 1 therefore reports zero diagnostics for undefined variables and type mismatches in protocol/game bodies, and later stages can return `PROOFED`/`ok:true`.
- **Repro/manifestations:**
```oven
// t11_fn.oven (control)
level L2
fn bad(k: Bits(128)) -> Bits(128):
  return k xor "a"
// t11.oven (protocol body)
level L2
protocol BadXorType
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      x = na xor "a"
      m1 = senc(na, na)
    Alice -> Bob: m1
// undef_send.oven: Alice -> Bob: secret_never_defined
// t4b.oven: level L3 game BadGame00: x = 1 + true; return x  (with equivalent game/theorem)
```
```sh
oven check t11_fn.oven --format json    # EXIT 1 E_TYPE_MISMATCH
oven check t11.oven --format json       # EXIT 0 ok:true diagnostics:[]
oven bake --no-lean --format json t11.oven # EXIT 0 ok:true verdict Proofed
oven check undef_send.oven --format json # EXIT 0 ok:true []
oven check t4b.oven --format json       # EXIT 0 ok:true []
oven bake --no-lean --format json t4b.oven # EXIT 0 Proofed
```
- **Observed:** `t11_fn` exit `1`, `E_TYPE_MISMATCH` (`bitwise operator cannot be applied to Bits(128) and Str`). `t11` exit `0`, `ok:true`, `diagnostics:[]`; `bake` exit `0`, `verdict:"Proofed"`, `stage:"certify"`, no error diagnostics; Tamarin result `PROVED` for `BadXorType`. `undef_send` undefined wire identifier accepted exit0. `t4b` `1 + true` in game accepted exit0; bake `Proofed`, whereas same expression in a `fn` is `E_TYPE_MISMATCH`.
- **Ground truth:** `Bits xor Str` and `Int + Bool` are type errors; undefined identifier in send is a name error. Stage 1 must reject with `E_TYPE_MISMATCH`/`E_NAME_UNDEFINED`/`Raw`, and `bake` must not return `Proofed`/`ok:true`.
- **Expected:** Type/name check every protocol/functionality/game/simulator/oracle body and every expression (RHS, conditions, send messages, verify/assert, handlers) before proof/certification; reject invalid code at Stage 1.
- **Fix:** Add exhaustive `check_types_in_scope` arms for all top-level declarations (recursing into protocol/functionality/game/simulator/oracle/refine bodies), replace limited protocol name walker with full AST expression visitor, and add differential tests ensuring expressions rejected in `fn` are also rejected in protocol/game contexts.

---

### `EXT-GW5-152` — Medium — `std.notions.INT_CTXT` catalog entry missing from typechecker notion allowlist; valid import rejected

- **Category:** 4 (False rejection / duplicated catalog drift) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/assumptions.rs:380-408` (`is_known_std_notion` manual allowlist omits `int_ctxt`); compare `proofoven-prover/src/notions_lib.rs:24-135` (`STD_NOTIONS_V1` includes `INT_CTXT`), `proofoven-ir/src/schemes.rs:129`, `proofoven-ir/src/typecheck.rs:8041`
- **Root cause:** `is_known_std_notion` duplicates the standard-notion catalog as a hardcoded list of 14 other notions and omits `INT_CTXT` even though `STD_NOTIONS_V1`, schemes/prelude support, and embedded source define it (`lookup_std_notion` finds/parses it). `import std.notions.INT_CTXT` and claims/capabilities relying on the allowlist fail as unknown.
- **Repro:**
```sh
printf 'level L2\nimport std.notions.INT_CTXT\n' > imp_intctxt.oven
printf 'level L2\nimport std.notions.PRF\n' > imp_prf.oven
oven check imp_intctxt.oven --format json
oven check imp_prf.oven --format json
```
- **Observed:** `imp_intctxt` exit `1`, `ok:false`, `E_IMPORT_NOT_FOUND`: `symbol INT_CTXT not found in std.notions`. `imp_prf` control exit `0`, `ok:true`, no diagnostics.
- **Ground truth:** `INT_CTXT` is a declared embedded standard notion and should resolve/import like the other 14 catalog entries.
- **Expected:** `import std.notions.INT_CTXT` succeeds; all consumers see it consistently.
- **Fix:** Remove the duplicated allowlist; derive `is_known_std_notion` from `STD_NOTIONS_V1`/single source of truth (or include `int_ctxt` and add exhaustiveness test ensuring every catalog entry is importable and known to typecheck/capability resolution).

---

### `EXT-GW5-153` — Critical — Claim endpoint normalization strips call arguments: `G(0) ~=_s G(1)` proved via bare `G ~> G`

- **Category:** 1 (False PROOFED / invalid claim binding) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:8181-8207` (`extract_claim_game_endpoints` `normalize_ep` splits at `(` and drops all arguments for non-`Real(`/`Ideal(` names), used `:1817-1884`, `:5939-5985`
- **Root cause:** Endpoint normalization replaces anything not literally starting with `Real(`/`Ideal(` by `split('(').next()`. Thus parameterized games `G(0)` and `G(1)` both canonicalize to `"G"`. Claim endpoint binding, hop continuity, and lemma comparisons compare only stripped names, so proving `G ~> G` satisfies claim `G(0) ~=_s G(1)`.
- **Repro (`claim_arg_test.oven`):**
```oven
level L2
module ClaimArgTest:
  game G(x: Bits(8)):
    return x
  theorem false_distinct_instances
    threat unbounded passive
    claim: G(0) ~=_s G(1)
    bound: 0
  proof:
    G ~> G by egg | loss: 0
```
```sh
oven bake --no-lean --format json claim_arg_test.oven # EXIT 0 ok:true verdict Proofed
```
- **Observed:** exit `0`, `ok:true`, `verdict:"Proofed"`, theorem `false_distinct_instances` Baked, hop `G ~> G` Verified (`✓ verified G ~> G by egg | loss: 0`), linkage printed `about free-standing games (G(0), G(1))` despite proof using bare `G`.
- **Ground truth:** `G(0)` returns `0:8`; `G(1)` returns `1:8`; distributions are distinguishable (TVD=1), so `G(0) ~=_s G(1)` is false and `G ~> G` does not prove it. Bare `G` is not either instantiated game.
- **Expected:** Preserve full endpoint expressions/arguments and module qualification in claim/hop/lemma binding; mismatch between `G(0)`/`G(1)` and `G` must fail evidence binding (Underbaked/Burnt), not `Proofed`.
- **Fix:** Represent endpoints as full AST/typed game instantiations (name+args+module); compare normalized structured expressions; only allow bare-name matching when declaration is genuinely nullary; add tests for distinct arguments and module-qualified names.

---

### `EXT-GW5-154` — Critical — Compound claim shapes (`and`/`or`) bypass endpoint binding and unchecked-claim accounting; false conjunct ignored

- **Category:** 1 (False PROOFED / unsupported claim fail-open) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:2166-2217`, `:2320-2360`, `:2147-2163`, `:1817-1884`, `:2811-2842`, `:8181-8207` (`unchecked_claim_label`/claim topic binding recognizes only top-level `BinOp::Indist*`/`Realizes`/`Indiff`, no `_ => unchecked` fallback)
- **Root cause:** Claim validation and proof-topic binding only recognize top-level indistinguishability/realizes/indiff expressions. A boolean compound claim like `(A ~=_s B) and (C ~=_s D)` is neither recursively validated nor bound to proof endpoints; `unchecked_claim_label` has no fallback for unknown top-level claim forms. A proof containing one verified hop `A ~> B` satisfies the theorem while the false conjunct `C ~=_s D` is ignored.
- **Repro (`claim_conj.oven`):**
```oven
level L2
module ClaimConj:
  game A: return 0
  game B: return 0
  game C: return 0
  game D: return 1
  theorem t_conj
    threat unbounded passive
    claim: (A ~=_s B) and (C ~=_s D)
    bound: 0
  proof:
    A ~> B by egg | loss: 0
```
```sh
oven bake --no-lean --format json claim_conj.oven    # EXIT 0 Proofed (L2)
oven bake --no-lean --format json claim_conj_l3.oven # EXIT 0 Proofed (L3)
```
- **Observed:** both exit `0`, `ok:true`, `verdict:"Proofed"`; theorem `t_conj` Baked; only hop `A ~> B` Verified; false `C ~=_s D` (`C` returns 0, `D` returns 1) ignored; no unchecked-claim warning/error.
- **Ground truth:** Conjunction requires both `A~=B` (true) and `C~=D` (false, TVD=1); theorem is false.
- **Expected:** Parse/validate compound claims recursively and require proof for every conjunct, or reject unsupported compound claim shapes fail-closed; unknown claim forms must set unchecked gap/Underbaked.
- **Fix:** Add explicit grammar/validator for all allowed claim forms; decompose `and` into required obligations (each bound/verified) and reject `or`/unsupported with Underbaked; ensure `unchecked_claim_label` defaults to error for unhandled claim variants.

---

### `EXT-GW5-155` — Critical — Bare-name global proof maps ignore module/proof-local scope: game/lemma shadowing yields false `PROOFED` and false `BURNT`

- **Category:** 1 (False PROOFED/BURNT via scope collision) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:6193-6342` (`collect_resolved_games` keyed bare name); `prover.rs:483-508`, `:606-755`, `:1623`, `:3042` (`lemma_proved`/`lemma_claims`/`local_games` bare-name maps), `:3967-4006`
- **Root cause:** Game/lemma/bound/reduction resolution uses global bare-name `BTreeMap`s populated by flattening all modules. Duplicate game names in sibling modules overwrite earlier definitions; proof-local `game G:` overwrites claim endpoint `G` in `local_games`; duplicate lemma names overwrite `lemma_claims`, causing false endpoint-mismatch burns.
- **Repro A (`module_game_shadow2.oven`, false PROOFED):**
```oven
level L2
module A:
  game RealA:
    x <-$ Bits(128)
    return x
  game IdealA:
    return 0:128
  theorem t_false
    claim: RealA ~=_s IdealA
    bound: 0
  proof:
    RealA ~> IdealA by egg | loss: 0
module B:
  game RealA: return 7:128
  game IdealA: return 7:128
```
- **Repro B (`local_game_shadow.oven`, false PROOFED):** module has `game G: x<-$Bits(128); return x`, `game H: return 0`, theorem claims `G ~=_s H`, proof declares `game G: return 0:128; G ~> H by egg`; local `G` shadows claim `G`, making false claim `Proofed`.
- **Repro C (`lemma_module_shadow.oven`, false BURNT):** module A and B both declare `lemma L`; module A theorem cites its own `L`, but global `lemma_claims` last-wins resolves to module B's endpoints: exit5 Burnt `E_PROVER_LEMMA_ENDPOINT_MISMATCH: cited lemma 'L' proves 'B1 ~ B2', which does not match hop 'A1 ~> A2'`.
```sh
oven bake --no-lean --format json module_game_shadow2.oven # EXIT 0 Proofed
oven bake --no-lean --format json local_game_shadow.oven   # EXIT 0 Proofed
oven bake --no-lean --format json lemma_module_shadow.oven # EXIT 5 Burnt
# L3 variants of A/B also EXIT 0 Proofed
```
- **Observed:** module_game_shadow2 Bakes theorem using module B's `RealA==IdealA` (detail `proved RealA == IdealA (7:128)`) ignoring module A's random-vs-constant games. local_game_shadow uses proof-local `G` instead of claim endpoint `G`. lemma_module_shadow falsely burns valid module-A citation because module B's `L` overwrote bare map.
- **Ground truth:** Module A's `RealA` samples random 128-bit while `IdealA` returns constant 0 -> false equivalence. Proof-local `G` is a local helper, not the top-level claim endpoint; claiming `G~=H` needs global `G`. Lexical module A `lemma L` must resolve to A's lemma.
- **Expected:** Resolve declarations by lexical/module-qualified scope and immutable declaration IDs; reject duplicate/shadow collisions with claim endpoints; proof-local games must not mask claim games; lemma citation resolves in caller's lexical scope.
- **Fix:** Replace flattened bare-name maps with scoped symbol tables keyed by qualified path/declaration ID; keep proof-local games in separate namespace; detect duplicate bare names within active scope or qualify on collection; resolve lemma/claim references using caller module env; add shadowing tests.

---

### `EXT-GW5-156` — Critical — `claim: Scheme is Notion` ignores notion applicability kinds: MAC accepted as `IND_CPA` and `Proofed`

- **Category:** 1 (False PROOFED / invalid scheme-notion claim) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/notions_lib.rs:14,46-130,229-245` (`StdNotionSpec.applicable_kinds` and `notions_for_scheme_kind` exist but unused); `proofoven-cli/src/bake.rs:2482-2582` (`validate_claim_notion_resolution` checks name only); `prover.rs:1508-1557,4350-4415`
- **Root cause:** Standard notion catalog declares `applicable_kinds` and provides `notions_for_scheme_kind`, but claim validation and prover never call it. `validate_claim_notion_resolution` only checks notion existence, not that notion applies to scheme kind. A `MAC` scheme can claim `IND_CPA` (PKE/SymEnc-only), be linked to a reduction, and report `Proofed`/Baked.
- **Repro (`notion_mismatch.oven`):** valid `scheme MyMac is MAC` with keygen/tag/verify (using PRF F); theorem `claim: MyMac is IND_CPA`, reduction for PRF.
```sh
oven check notion_mismatch.oven                         # EXIT 0 0 errors/warnings
oven bake --no-lean --format json notion_mismatch.oven  # EXIT 0 Proofed
```
- **Observed:** check exit `0`, `ok:true`, no diagnostics; bake exit `0`, `verdict:"Proofed"`, theorem `mac_claims_indcpa` Baked; `scheme_notion_claim` records `scheme_name:"MyMac", notion_name:"IND_CPA"` although `IND_CPA` applies only to PKE/SymEnc.
- **Ground truth:** A MAC (tag/verify) is not an encryption scheme and cannot satisfy IND_CPA; claim is type-invalid and must be rejected at adequacy/notion resolution (`Underbaked`), never `Baked`/`Proofed`.
- **Expected:** Validate scheme kind vs notion `applicable_kinds` for every claim; reject mismatched notion with Underbaked/unknown-notion-for-kind error.
- **Fix:** Call `notions_for_scheme_kind`/`StdNotionSpec.applicable_kinds` in `validate_claim_notion_resolution` and prover scheme-notion path; require scheme kind compatible with notion; apply to module/alias-resolved schemes and custom notions; add negative tests (MAC->IND_CPA, PKE->EUF_CMA, etc.).

---

### `EXT-GW5-157` — Critical — `HopStatus::Inconclusive` ignored in theorem verdict/admit accounting; L2 reports `Proofed`/`Baked` with deferred proof

- **Category:** 1 (False PROOFED / hidden unchecked hop) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:2707-2716` (Inconclusive only added to `conditional_on`), `:2811-2842` (theorem verdict ignores hop statuses), `:4396-4415` (scheme-notion reduction sets `HopStatus::Inconclusive` without incrementing `admit_count`), `:4055-4057`
- **Root cause:** `verify_decl` derives theorem verdict from failure/underbaked/weak/admit_count/raw, with no check of `HopStatus::Inconclusive`. Scheme-notion reductions explicitly defer endpoint/proof validation to Stage 4 V3 by setting hop status Inconclusive + `scheme_notion_claim`, but L2 never runs Stage 4 yet reports theorem `Baked`/overall `Proofed` with zero admits. Any deferred/inconclusive hop can thus produce `Proofed` without mechanical proof.
- **Repro (`scheme_inconclusive_l2.oven`):** valid MAC scheme with `claim: MyMac is EUF_CMA`; reduction `R` for PRF whose body simply returns `f(0)==0:128` unrelated to MAC; proof `by reduce PRF(F) using R`.
```sh
oven bake --no-lean --format json scheme_inconclusive_l2.oven # EXIT 0 Proofed
```
- **Observed:** exit `0`, `ok:true`, `verdict:"Proofed"`, theorem `mac_euf_cma_bogus` Baked, `admit_count:0`, proof chain `? inconclusive Start ~> Goal by reduce | loss: Adv(PRF(F))`; Stage 4 note `ProofCertificateV3 requires L3 (current level L2)` yet overall status `NO ATTACK FOUND`, `Proofed`.
- **Ground truth:** The single hop is inconclusive/deferred with no verified scheme-specific reduction or endpoint proof; L2 cannot claim `Proofed`/`Baked` with zero admits while hop status is Inconclusive. At L3 later V3 lowering rejects endpoint mismatch, confirming L2 proof had no mechanical basis.
- **Expected:** Fold every `HopStatus::Inconclusive` into unchecked/admitted accounting (increment admit_count or mark Underbaked/ParBaked/nonzero exit depending level); never report `Proofed`/`Baked` while any hop is inconclusive/deferred.
- **Fix:** In `verify_decl`, scan hop statuses: treat `Inconclusive` as admitted/unchecked (increment `admit_count`/has_underbaked) and propagate verdict; ensure scheme-notion deferral sets admit/underbaked status; add L2 regression test for any Inconclusive hop and remove L3-only deferral escape.

---

### `EXT-GW5-158` — High — ECDSA/Schnorr nonce-reuse verifier accepts invalid samples on unknown curve as verified KeyRecovery

- **Category:** 3 (False BURNT/fabricated verified witness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:1037-1118` (`verify_ecdsa_nonce_reuse_candidate` returns `Some(false)` when unknown curve/no `public_key`), `:4857-4867` (`audit_hnp` still accepts if same-sign reuse relation holds despite `group_ok=false`)
- **Root cause:** For unknown `curve_order_q` and no `public_key`, `verify_ecdsa_nonce_reuse_candidate` can't verify `(kG).x mod q == r` or `dG==pk`, returning `Some(false)`. `audit_hnp` still accepts because `if group_ok || ds == mod_norm(a.s - b.s,q)` accepts same-sign repeated-r samples when `group_ok` false. Arbitrary repeated-r samples yield a fabricated scalar marked `reexecuted_verified=true`.
- **Repro (`ecdsa_big.json`):** prime `q = 0x7fff...ffed` (2^255-19), samples `{r:7,s:1,z:3}`, `{r:7,s:2,z:4}`, no `public_key`.
```sh
oven attack --target ecdsa_big.json --format json   # EXIT 5 Burnt KeyRecovery
```
- **Observed:** exit `5`, `concrete_audit.verdict:"Burnt"`, witness `BRK-ECDSA-HNP` `reexecuted_verified:true`, `recovered_secret:"sk=0x36db...d3"`, trace `verified algebraic nonce consistency across repeated-r samples (no public_key or known curve order supplied)`.
- **Ground truth:** Without public key/known curve, `r = (kG).x mod q` and public key relation are unverified; arbitrary `r=7` samples with arbitrary `s,z` do not correspond to a real ECDSA key/signature and prove no KeyRecovery. Should be rejected/inconclusive, not verified attack.
- **Expected:** Require known curve/group check `(kG).x mod q == r` and/or valid public key, or fail closed; do not emit `reexecuted_verified` KeyRecovery from unconstrained same-sign algebra alone.
- **Fix:** In `audit_hnp`, require `group_ok == true` (known curve with verified nonce relation) and/or verified `dG == pk`; reject unknown-curve/no-pk samples when group check fails; validate r/s ranges and curve membership; add negative tests with invalid samples.

---

### `EXT-GW5-159` — High — Statistical `Pr[...]` equality compares point estimate only, ignoring confidence interval/insufficient samples

- **Category:** 4 (Hidden uncertainty / statistical semantics) · **Phase:** `glass-box`
- **Files:** `proofoven-eval/src/eval.rs:9587-9656` (`compare_stat_to_number`; `Eq`/`Ne` at `:9655` returns `(est-rhs).abs()<=1e-12`), `:9657-9685` (`eval_bin_cmp`), `:4080-4115` (`eval_expr_prob`); `sufficient = hits > 0`
- **Root cause:** Equality/inequality on `StatisticalEstimate` ignores Wilson confidence interval and sample sufficiency. A zero-hit rare event reports `Pr[...] == 0` as `true`; a true 0.5 event with estimate 0.483 and CI containing 0.5 reports `== 0.5` as `false` instead of `Inconclusive`. `hits>0` marks any nonzero hit count sufficient.
- **Repro (`stat_eq.oven`):**
```oven
level L1
test "rare event claimed zero":
  p = Pr[(<-$ uniform(1..1000000)) == 1]
  assert(p == 0, "rare event p=1e-6 should not be forced zero")
```
```sh
oven test stat_eq.oven --format json          # EXIT 0 passed:1
oven eval stat_eq.oven 'Pr[(<-$ uniform(1..1000000)) == 1] == 0' --format json # value "true"
```
- **Observed:** test exit `0`, `ok:true`, `passed:1`; eval JSON `"value":"true"`, exit `0`. Ground truth event probability `p=1e-6`, not proven 0 by finite samples; equality should be inconclusive/CI-based, not true.
- **Expected:** Statistical comparisons must use confidence interval: equality true only if CI implies equality, false only if CI excludes, otherwise Inconclusive; sufficient requires adequate sample size/interval width; inline assert should not falsely pass.
- **Fix:** Implement CI-aware comparison semantics for Eq/Ne/ordering; evaluate statistical estimates to an interval/tri-state, propagate Inconclusive through `assert`/tests; set `sufficient` based on sample count/width, not hits>0; add rare-event and 0.5 boundary tests.

---

### `EXT-GW5-160` — High — ZK dual-witness verifier treats opaque `Expr::Call` constraints as satisfied without evaluating truth

- **Category:** 3 (False BURNT/fabricated verified witnesses) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:1106-1164` (`verify_dual_witnesses`; `:1146-1157` accepts any `Expr::Call` if referenced vars disjoint from differing vars, never evaluates predicate), `:2530-2610` (`collect_fn_constrained_indices`)
- **Root cause:** For call constraints where `eval_fp_constraint` returns `None`, `verify_dual_witnesses` treats them as satisfied merely because their referenced variables don't differ between two witnesses. A helper `fn nope(x)=false and x==1` is syntactically retained as call constraint; verifier marks both witnesses as satisfying all constraints though runtime predicate is false for every witness, fabricating `reexecuted_verified` dual witnesses for an unsatisfiable circuit.
- **Repro (`zk_opaque2.oven`):**
```oven
level L1
fn nope(x: Field) -> Bool:
  return false and x == 1
zk_tx OpaqueFalse2(pub_x: Field)
  private: (w: Field, u: Field)
  require:
    nope(w)
    w == 1
```
```sh
oven attack --pillar zk --format json zk_opaque2.oven   # EXIT 5
oven eval zk_opaque2.oven 'nope(1)' --format plain      # EXIT 0 -> false
```
- **Observed:** attack exit `5`, `E_ZK_UNDERDETERMINED_SYSTEM` and `E_ZK_UNCONSTRAINED_WITNESS`, `reexecuted_verified:true`, witness text `w1=(u=0,w=1) != w2=(u=1,w=1); both satisfy all 2 constraint(s) mod 65537`. Runtime `nope(1)` returns `false`.
- **Ground truth:** Both `require` constraints include `nope(w)` which is false for w=1; circuit `{nope(w), w==1}` is unsatisfiable, so no witness exists; reported verified witnesses are invalid.
- **Expected:** Evaluate user function calls/constraints or fail closed/inconclusive when call truth unknown; never treat uninterpreted call as satisfied. No verified witnesses for unsatisfiable circuit.
- **Fix:** Expand/inline pure user functions in constraint evaluation when supported; otherwise mark constraint unknown and return `Unsupported/Inconclusive` instead of accepting it as satisfied. Only emit dual-witness findings if every constraint evaluated true for both witnesses; add opaque-false predicate tests.

---

### `EXT-GW5-161` — Medium — Freshness checker ignores constant/dead control flow and zero-iteration loops, emitting false nonce-reuse Burnt

- **Category:** 4 (False positive / control-flow reachability) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:720-765` (`Stmt::If`/`For`/`While`/`Loop` unconditionally check branches with incremented loop_depth), `:1460-1495` (`Expr::IfExpr`), `:980-1000` (loop-depth message)
- **Root cause:** Freshness analysis visits every branch/loop body unconditionally without evaluating constant conditions or zero-iteration trip counts. Consumers in `0..0` loop or `if false` are treated as executed, producing false `E_TYPE_NONCE_REUSE`/Burnt on programs where the second mask use is unreachable.
- **Repro (`zero_loop.oven` / `false_branch.oven`):**
```oven
fn f(r: Bits(128), m1: Bits(128), m2: Bits(128)) -> Bits(128):
  pad <-$ Bits(128)
  c1 = pad xor m1
  for i in 0..0:
    c2 = pad xor m2
  return c1
// false_branch: same with `if false: c2 = pad xor m2`
```
```sh
oven check zero_loop.oven --format json    # EXIT 5 Burnt E_TYPE_NONCE_REUSE
oven check false_branch.oven --format json # EXIT 5 Burnt E_TYPE_NONCE_REUSE
```
- **Observed:** both exit `5`, `verdict:"Burnt"`, `E_TYPE_NONCE_REUSE`: zero-loop reports `one-time pad sampled outside a loop is reused in 'xor' inside the loop`; false-branch reports `masks two distinct values ('m1' and 'm2') in 'xor'`.
- **Ground truth:** `for i in 0..0` executes zero times and `if false` branch never executes; only `c1=pad xor m1` runs, no reuse. Both programs sound; check should exit0.
- **Expected:** Evaluate constant branch conditions/trip counts (or prove reachability); skip unreachable consumers; avoid false E_TYPE_NONCE_REUSE/Burnt.
- **Fix:** Constant-fold If/while/for conditions and ranges; skip zero-iteration/constant-false bodies (or run path-sensitive analysis); only flag reuse along feasible paths; add dead-branch/zero-loop controls.

---

### `EXT-GW5-162` — Medium — Protocol runtime evaluator shares one mutable scope across parties; same-named party inputs overwrite and local state leaks across parties

- **Category:** 6 (Evaluator semantics/language isolation) · **Phase:** `glass-box`
- **Files:** `proofoven-eval/src/eval.rs:5390-5540` (`exec_protocol`; dotted inputs bind bare `var` at `:5510`), `:5695-5735` (`exec_proto_stmts PartyBlock`, no per-party scope push/pop)
- **Root cause:** Party inputs `A.k`/`B.k` are both bound into same protocol frame via bare name `k`, so later party overwrites earlier. Party bodies also execute in same scope, so variables assigned by one party are visible directly to another without messaging.
- **Repro (`party_iso.oven`):**
```oven
level L1
protocol P
  parties: A, B
:
  round 1:
    A:
      a = k
      output a
    B:
      b = k
      output b
test "party input isolation":
  r = P(A.k = 1, B.k = 2)
  print(r.A.output); print(r.B.output)
  assert(r.A.output == 1, "A got own input")
  assert(r.B.output == 2, "B got own input")
```
```sh
oven test party_iso.oven --format json # EXIT 1
```
- **Observed:** exit `1`, `ok:false`, prints `["2","2"]`, error `assertion failed: A got own input (left: 2 == right: 1)`.
- **Ground truth:** `A.k=1`, `B.k=2` must bind A's/k and B's/k separately; A should output1, B output2. Party-local variables must not leak cross-party absent message.
- **Expected:** Execute each party block with isolated per-party scope/input env; A output1/B output2; reject duplicate party-local names or namespace them structurally.
- **Fix:** Create per-party scope frames keyed by party (push/pop around PartyBlock and bind `A.k`/`B.k` under party-qualified bindings); enforce message-only cross-party visibility; add isolation tests for same input names and local state.

---

### `EXT-GW5-163` — Medium — `proto_falsify` nonce algebra truncates `u128` modulus to `u64`, panicking in `mod_inv`

- **Category:** 4 (Robustness/panic on valid input) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:1897` (`mod_inv(denom as u64, modulus as u64)`), `:9049-9070` (`mod_inv` `a % modulus`), `:1778-1791` (`expr_modulus` returns u128 from `Expr::Int`)
- **Root cause:** `expr_modulus` supports u128 moduli, but `nonce_algebra_key_recovery` casts denominator and modulus to u64. Modulus `2^64` truncates to 0, causing remainder-by-zero panic in `mod_inv`; larger non-2^64 moduli silently compute truncated/wrong inverses.
- **Repro (`modpanic.oven`):**
```oven
level L1
fn resp(sk: Int, r: Int) -> (Int, Int):
  r = 7
  a = (sk + r) % 18446744073709551616
  b = (2 * sk + r) % 18446744073709551616
  return (a, b)
```
```sh
oven attack --pillar protocol --format json modpanic.oven # EXIT 101 panic
```
- **Observed:** exit `101`, panic `thread 'main' panicked at crates/proofoven-cryptanalysis/src/proto_falsify.rs:9053:21: attempt to calculate the remainder with a divisor of zero`.
- **Expected:** Use checked u128 modular arithmetic/inverse or reject moduli > u64::MAX with clean diagnostic; never panic; no silent truncation.
- **Fix:** Keep modulus/denominator in u128 (implement extended Euclid/inverse in u128/BigInt) or fail closed if exceeds supported width; validate modulus != 0 before inversion; test `2^64-1`, `2^64`, `2^64+1`.

---

### `EXT-GW5-164` — Medium — Parser has unbounded expression recursion; deeply nested parentheses abort with stack overflow

- **Category:** 4 (Robustness/parser DoS) · **Phase:** `glass-box`
- **Files:** `proofoven-syntax/src/parser.rs:7562-7572` (`parse_prefix` `TokenKind::LParen` recursively calls `parse_expr`)
- **Root cause:** No expression-nesting depth guard in parser; each nested `(` recurses `parse_prefix`/`parse_expr_bp` until OS stack exhausted. Crafted 50k nested parentheses abort process with stack overflow.
- **Repro (`deep_paren.oven`):** `level L1\nfn f() -> Int:\n  return ` + 50,000 `(` + `1` + 50,000 `)`.
```sh
oven check deep_paren.oven --format json # EXIT 134
```
- **Observed:** exit `134`, `thread 'main' has overflowed its stack`, `fatal runtime error: stack overflow, aborting` (core dumped).
- **Expected:** Enforce parser nesting-depth limit (increment/decrement recursion counter, error at threshold) and emit `E_SYN_*` diagnostic; malformed/adversarial input must not abort CLI.
- **Fix:** Add explicit parser recursion-depth budget (e.g., `MAX_PARSE_DEPTH`), return syntax error when exceeded; also guard nested unary/binary/group/block recursion; add fuzz regression with deep parens/lists/maps.

---

### `EXT-GW5-165` — Critical — Auto-discovered `target.json` hijacks explicit `attack --pillar` / `--engine`, returning false `ok:true` NO ATTACK

- **Category:** 1 (False safe/NO ATTACK; CLI mode precedence) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs:7968-7985` (`auto_target_json`), `:8001-8114` (`resolve_concrete_request`), `:9460-9473` (`cmd_attack` early return to `emit_concrete_attack`), `:8210-8283`
- **Root cause:** `cmd_attack` calls `resolve_concrete_request` unconditionally before pillar/engine dispatch. If `target.json` exists next to `.oven` or in cwd, resolver returns `Some(ConcreteRequest)` and `cmd_attack` immediately emits concrete audit, discarding explicit `--pillar equiv|proto|sym|zk|...`, `--engine both|tamarin|proverif|native`, `--plugin`, `--sym-mode`. No conflict error is raised.
- **Repro:** `equiv_leak.oven` (`protocol EqLeak` with `k <-$ Z_q; for i in [0,1]: output diff(k,i)`) alongside a valid `target.json` (`rsa_key` strong_dummy).
```sh
oven attack equiv_leak.oven --pillar equiv --format json          # with target.json: EXIT 0
# copy to directory without target.json:
oven attack equiv_leak.oven --pillar equiv --format json          # EXIT 5 distinguished
# C11_nspk_no_lowe.oven with target.json:
oven attack C11_nspk_no_lowe.oven --engine both --format json     # EXIT 0
# same without target.json: EXIT 5 BURNT NSPK_1978_NoLowe
```
- **Observed:** with target.json, equiv exit `0`, `ok:true`, `pillar:"equiv"`, `target_source_kind:"target_json"`, `trace_equiv:null`, `symbolic_engines:null`, `concrete_audit.verdict:"Baked"`. Control without target exits `5`, `ok:false`, `trace_equiv[0].status:"distinguished"`. C11 + `--engine both` with target exit `0` `ok:true`, `symbolic_engines:null`, concrete `Baked`; control without target exits `5`, symbolic result `BURNT`.
- **Ground truth:** Explicit `--pillar equiv` / `--engine both` must run requested analysis; a nearby target.json must not suppress it and return no attack on a known attack.
- **Expected:** Explicit pillar/engine/plugin/sym-mode flags must take precedence or reject auto-target conflict; auto-discover target only when no explicit non-concrete mode, or error clearly.
- **Fix:** Move auto-target discovery after explicit-mode checks; if explicit non-concrete pillar/engine/plugin/sym-mode present and `--target`/`--from-trace` absent, skip auto-discovery (or error); add tests for target.json coexisting with explicit flags.

---

### `EXT-GW5-166` — High — `cook --to bin` native-rust fast path emits silent no-op binary lacking CLI/eval harness

- **Category:** 6 (Codegen/toolchain contract mismatch) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/cook.rs:266-358` (`compile_to_native_bin`, fast path `try_transpile_to_safe_rust` at `:305` when `entry.is_none()`)
- **Root cause:** For files without an `entry`, `compile_to_native_bin` compiles transpiled Rust directly with rustc when safe transpile succeeds. Generated program only has bare `fn main()` executing top-level statements, with no `--eval`, `--entry`, `--input`, `--stdin`, `--seed`, or `--format` harness. Function-only file transpiles to empty main; `--eval` arguments are ignored. Embedded-VM fallback (`--entry` path) implements documented CLI harness.
- **Repro (`a.oven`: `level L1; fn foo() -> Int: return 111`):**
```sh
oven cook --to bin --out outa a.oven --format json   # EXIT 0 backend native-rust
./outa --eval 'foo()'                                  # prints nothing, EXIT 0
oven cook --to bin --entry foo --out outa_vm a.oven --format json # backend embedded-vm
./outa_vm --eval 'foo()'                               # prints 111, EXIT 0
```
- **Observed:** fast path JSON `{"ok":true,"backend":"native-rust","size_bytes":4599584}`; binary `--eval 'foo()'` outputs empty and exits0. VM control JSON `backend:"embedded-vm"`, `size_bytes:106194136`; binary prints `111` exit0.
- **Ground truth:** `cook --to bin` is documented to produce executable with CLI runtime contract; function-only input must evaluate via `--eval`/entry or use VM harness, not silently ignore arguments. Also `fn main() -> Int` causes duplicate-main compile error rather than fallback.
- **Expected:** Fast path must emit full CLI harness or only be used for complete top-level executable programs; otherwise fall back to embedded-VM harness. Add parity tests invoking `--eval`/`--entry`/stdin.
- **Fix:** Restrict native-rust fast path to programs with top-level executable statements and no runtime CLI expectations; transpile argument parser/harness or route function-only/`--eval` cases to embedded-VM path; handle user `main` collision by fallback/rename.

---

### `EXT-GW5-167` — Medium — `resolve` behavioral-law harness ignores user functions/constants/module scope (false `E_RESOLVE_NO_MATCH`)

- **Category:** 4 (Toolchain/semantics scope omission) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/resolve.rs:317-408` (`check_candidate_laws`; `build_law_preamble` `:234-315`; `session.load_file(&preamble_ast)` at `:380`); duplicated in `proofoven-wasm/src/lib.rs`
- **Root cause:** Law checker builds only a synthetic preamble importing candidate primitive and loads that isolated AST into `EvalSession`; it never loads original `.oven` program (user helper functions, constants, imports, using). Any law calling valid user helper raises undefined identifier in isolated session, recorded as `LawRejection`, yielding `E_RESOLVE_NO_MATCH` when all candidates fail.
- **Repro (`law_helper.oven`):** `fn ident(x: Bits(*)) -> Bits(*): return x` + `stub SessionCipher : AEAD` with `law roundtrip(k,n,m,ad): dec(k,n,ident(enc(k,n,m,ad)),ad) == ident(m)`. Control `law_control.oven` same law without `ident`.
```sh
oven check law_helper.oven --format json    # EXIT 0
oven resolve law_helper.oven --format json  # EXIT 1 E_RESOLVE_NO_MATCH
oven resolve law_control.oven --format json # EXIT 0 candidate ChaCha20_Poly1305
```
- **Observed:** helper resolves `law_rejections[0].reason: "law 'roundtrip' raised runtime error: undefined identifier: ident"`, outcome `no_match` `E_RESOLVE_NO_MATCH`; both files pass `check`; control resolves candidate `ChaCha20_Poly1305` with `law_rejections: []`.
- **Ground truth:** `ident` is a valid user function in same source; the law should evaluate with it available (identity around enc/dec) and candidate ChaCha20_Poly1305 succeeds, not be rejected due harness scope loss.
- **Expected:** Evaluate laws in session containing original program AST/definitions plus candidate preamble; or report unsupported law scope clearly instead of false `E_RESOLVE_NO_MATCH`. Preserve lexical/module/constants/imports.
- **Fix:** Load original program AST (or needed definitions/module env) into law EvalSession together with candidate import preamble; distinguish harness/scope errors from genuine candidate law violations; mirror in WASM; add tests with user helpers/constants/imports.

---

### `EXT-GW5-168` — Medium — Manifest `[cook.lean]`/`[cook.bin]`/`[solvers]`/`[lint]`/`[exec.threads]` fields validated but many never wired

- **Category:** 4 (Config contract silently ignored) · **Phase:** `glass-box`
- **Files:** `proofoven-cli/src/kitchen.rs:69-154` (parses `CookBinSection`/`CookLeanSection`/`LintSection`/`SolversSection`), `proofoven-cli/src/lib.rs:700-720` (only `cook.latex.out_dir`/`cook.bin.out_dir` wired), `proofoven-cli/src/cook.rs:1340-1390` (Lean output only uses CLI `out_dir`)
- **Root cause:** Manifest schema and ResolvedConfig expose `[cook.lean].out_dir/kernel_version`, `[cook.bin].opt_level/target/constant_time`, `[solvers].timeout_secs/max_memory_mib/cache/tier2_packs`, `[lint].ascii_only/require_domain_sep/warn_bigo_mismatch`, `[exec].threads`, but consumers don't read them. `[cook.lean].out_dir` is dropped entirely: `cook --to lean` prints Lean source inline and writes no file. Only `[cook.bin].out_dir` works.
- **Repro:** `ProofOven.kitchen` with `[cook.lean] out_dir="target/leanout"`, `[cook.bin] out_dir="target/binout"`.
```sh
oven cook --to lean --format json src/main.oven  # EXIT 0, no written, target/leanout absent
oven cook --to bin --format json src/main.oven   # EXIT 0 writes target/binout/main
```
- **Observed:** lean cook JSON `ok:true`, `written` absent, `lean` inline string length 1027, `target/` directory not created. Bin cook writes `target/binout/main` as expected. Other fields accepted without effect.
- **Ground truth:** Manifest fields are documented configuration; accepted fields must be honored or rejected as unsupported; `[cook.lean].out_dir` must write Lean output under configured dir consistently with `[cook.bin].out_dir`.
- **Expected:** Wire `[cook.lean].out_dir/kernel_version` and other parsed fields into consumers (or remove/reject unsupported fields); resolve paths relative manifest dir; parity tests per manifest key.
- **Fix:** Add resolved `lean_out_dir`/profile fields and pass into `cmd_cook`; wire solver/lint/thread options into respective code paths or explicitly reject unsupported configs; test each manifest field has observable effect.

---

### `EXT-GW5-169` — Medium — `oven bake --auto-resolve` computes bindings but never applies them to stage execution; constrained-stub file fails

- **Category:** 4 (Feature integration failure) · **Phase:** `glass-box`
- **Files:** `proofoven-cli/src/bake.rs:5797-5840` (`run_auto_resolve` stores `auto_wiring`), `:6060-6100,6085` (`run_inline_tests_for_bake` options), `:6338,7072` (banner/JSON only); compare `roast.rs:155-181` feeding `wiring.using_args` into `effective_using`
- **Root cause:** `cmd_bake` calls `run_auto_resolve` and stores `AutoResolveWiring{using_args,bindings}` for banner/JSON, but never forwards `using_args`/bindings into `EvalOptions.using_overrides`, `check_infoflow`, symbolic lowering, `prove_ir`, or inline test execution. Later stages still see unresolved `stub`; a test calling resolved API fails despite resolution result.
- **Repro (`stub_test2.oven`):** constrained `stub SessionCipher : AEAD` with law and inline test calling `SessionCipher.encrypt/decrypt`. Materialized `resolve --write` equivalent `mat2.oven` passes test and bake.
```sh
oven test mat2.oven --format json                    # EXIT 0 passed:1
oven bake --no-lean --format json mat2.oven          # EXIT 0 ok:true
oven bake --no-lean --auto-resolve --format json stub_test2.oven # EXIT 1 Raw
```
- **Observed:** materialized file test passed1 exit0, bake `ok:true` exit0. Direct `bake --auto-resolve` exit `1`, `ok:false`, `verdict:"Raw"`, `E_POLICY_TEST_FAILED`: `Inline test/property 'stub roundtrip' failed during oven bake: field access '.encrypt' unsupported on Fn`. Binding computed by resolver never reaches evaluator/prover stages.
- **Ground truth:** `--auto-resolve` is intended to resolve stubs in-place for execution; rank-1 binding `SessionCipher -> ChaCha20_Poly1305` must be applied before tests/infoflow/prover, matching materialized `resolve --write` and `roast --auto-resolve`.
- **Expected:** Bake should pass materialized-equivalent test and complete (NoClaims/exit0) when `--auto-resolve` finds rank-1 bindings, or fail clearly if feature unsupported; never report resolution while executing original unresolved stub.
- **Fix:** Merge `auto_wiring.using_args` into `using_overrides` for all bake stages (inline tests/EvalOptions, infoflow, symbolic lowering, prover) or materialize effective AST/IR before Stage 2; add parity test for auto-resolve vs materialized file.

---

### `EXT-GW5-170` — Critical — Interprocedural flow-summary fixpoint silently caps at 64 iterations; long helper chain bypasses nonce-reuse gate and yields `Proofed`

- **Category:** 1 (False safe / missed nonce reuse) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/flow.rs:410-465` (`solve_fixpoint` `for _ in 0..64` snapshot iteration, no convergence check/failure), consumed by `freshness.rs` and `schemes.rs`
- **Root cause:** Monotone interprocedural flow summaries (`used_in_mask`, `used_as_nonce`, `flows_to_output`) propagate one call-graph edge per iteration from previous snapshot and stop silently after 64 iterations. A helper chain >~64 edges loses mask/nonce summary at loop tail, so `FreshnessChecker` sees parameter as `Reusable` and misses one-time-mask reuse through deep helpers.
- **Repro (`mask_chain_62.oven` vs `mask_chain_63.oven`):** base `g(x,m)=x xor m`, chain `h0..h58` forwarding `(x,m)`, `top` calls tail; protocol/function samples `pad <-$ Bits(128)` and uses `top(pad,m1)`, `top(pad,m2)`.
```sh
oven check --format json mask_chain_62.oven    # EXIT 5 E_TYPE_NONCE_REUSE
oven check --format json mask_chain_63.oven    # EXIT 0 Ok default probing
oven bake --no-lean --format json mask_chain_bake_short.oven # EXIT 5 Burnt
oven bake --no-lean --format json mask_chain_bake_long.oven  # EXIT 0 Proofed
```
- **Observed:** 62-edge chain `check` exit `5`, `status:"Failed"`, `E_TYPE_NONCE_REUSE`; 63-edge chain `check` exit `0`, `status:"Ok"`, diagnostics `[]`. Bake short exit `5`, `Burnt`, `E_TYPE_NONCE_REUSE`; bake long exit `0`, `ok:true`, `verdict:"Proofed"` (only unclaimed-attack warnings).
- **Ground truth:** Both chains apply same pad to two distinct messages through identity forwarding; reuse exists semantically at any depth. `pad` must be summarized as used in mask at top, so both fail with nonce reuse; `Proofed` on deep chain is unsound.
- **Expected:** Propagate flow summaries to actual fixed point (worklist/queue or full iteration until stable) and fail closed with unsupported/limit error if cap reached; certificate/policy findings must not disappear due depth.
- **Fix:** Replace 64-iteration cap with worklist/unbounded monotone fixpoint (lattice finite per function/param combination); if resource cap needed, emit explicit analysis-limit error and fail closed, never drop `used_in_mask`/`used_as_nonce`; add deep-chain depth tests.

---

### `EXT-GW5-171` — Critical — `oven cook` ignores Stage-1 typecheck/adequacy diagnostics; ill-typed source gets `ok:true` and Lean-verified certificate

- **Category:** 1 (False `ok:true` / false verification) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/cook.rs:1028-1051` (`cmd_cook` gets `loaded` from `parse_and_lower_file` and never inspects `loaded.diagnostics`), `:1272-1300` (Lean path checks only `prover_report`)
- **Root cause:** `parse_and_lower_file` computes Stage-1 diagnostics (`lower_and_check`), but `cmd_cook` discards them. For `--to lean`, only prover_report is checked; `loaded.diagnostics` `E_TYPE_MISMATCH` ignored, yet `emit_lean_certificate` + live Lean verification succeed on resulting certificate. Similar export targets don't enforce Stage-1 errors.
- **Repro (`cook_typeerr_thm.oven`):**
```oven
level L2
fn bad() -> Int:
  return "oops"
game G:
  return 0
theorem t
  claim: G ~=_s G
  bound: 0
proof:
```
plus `cook_typeerr.oven` same `fn bad() -> Int: return "oops"` with a test.
```sh
oven check --format json cook_typeerr.oven      # EXIT 1 status Failed E_TYPE_MISMATCH
oven cook --to lean --verify --format json cook_typeerr_thm.oven # EXIT 0 ok:true verified:true
oven cook --to lean --format json cook_typeerr.oven              # EXIT 0 ok:true
```
- **Observed:** `check` exit `1`, `ok:false`, `E_TYPE_MISMATCH` (`return "oops"` from Int); `cook --to lean --verify` exit `0`, `ok:true`, `"to":"lean"`, `"verified":true`; simple cook exit `0`, `ok:true`, emits Lean module. No diagnostics in cook output.
- **Ground truth:** Source has a type error and fails Stage-1; cook must fail closed for all targets (`lean`, `rust`, `bin`, etc.) with Raw/nonzero and diagnostics, not emit verified Lean certificate from ill-typed program.
- **Expected:** Inspect Stage-1 `loaded.diagnostics`/worst verdict before export/certification; if any Severity::Error/Underbaked/Raw, print/fold diagnostics and exit nonzero without writing/verifying certificate.
- **Additional round-14 manifestation (same root cause in non-type error):** `ttp_thm.oven` with nonce-reuse padding and valid theorem: `oven check` exit `5` `Burnt` `E_TYPE_NONCE_REUSE`; `oven cook --to lean --verify --format json` exit `0`, `ok:true`, `verified:true`; `oven cook --to latex --format json` exit `0`, `ok:true`. All cook targets ignore Stage-1 diagnostics, including Burnt nonce reuse.
- **Fix:** In `cmd_cook`, check `loaded.diagnostics` + level/verdict immediately after `parse_and_lower_file` (matching check/bake gate); propagate errors for all outputs; add tests with type/name/adequacy/nonce errors.

---

### `EXT-GW5-172` — Critical — Gate-1 stateful-collapse check bypassed by any proof `case ... using ...` item

- **Category:** 1 (False PROOFED / adequacy gate bypass) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/adequacy.rs:109-161` (`gate1_stateful_collapse`), `:163-170` (`proof_has_reactive_simulator` returns true for any `ProofItem::Case { using: Some(_), .. }`)
- **Root cause:** `proof_has_reactive_simulator` treats mere presence of any proof `case ... using <sim>`—even an unrelated/nested/stateless claim with fake simulator—as evidence of reactive UC simulation. Gate 1 then skips `E_ADEQ_STATEFUL_COLLAPSE` for stateful multi-round protocols mentioned in otherwise stateless game claim.
- **Repro (`stateful_bypass.oven`):** stateful multi-round `protocol P`, functionality `F` with `state: s = 0`, simulator `SimFake for P realizing F`, theorem `claim: Real(P) === Real(P)`, proof `case corrupt(A) using SimFake: admit`.
```sh
oven check --format json stateful_bypass.oven   # EXIT 0 Ok
oven bake --no-lean --format json stateful_bypass.oven # EXIT 0 Proofed
oven check --format json stateful_control.oven  # same without case: EXIT 3 E_ADEQ_STATEFUL_COLLAPSE
```
- **Observed:** bypass check exit `0`, `ok:true`, no diagnostics; bake exit `0`, `ok:true`, `verdict:"Proofed"`, no error diagnostics; control exits `3`, `E_ADEQ_STATEFUL_COLLAPSE` (`claims a single-round stateless game on stateful multi-round protocol 'P'`).
- **Ground truth:** A proof case using a simulator does not make a single-round stateless game claim valid for stateful multi-round protocol; Gate 1 needs a real matching reactive simulation obligation (`realizes`/`indiff` with matching protocol/functionality/simulator/proof structure), not arbitrary `using`.
- **Expected:** Require genuine reactive simulation claim/obligation and matching simulator/protocol/functionality; unrelated `case ... using` must not disable Gate 1; stateful bypass must fail with E_ADEQ_STATEFUL_COLLAPSE.
- **Fix:** In `proof_has_reactive_simulator`, verify claim kind (`realizes`/indiff/etc.) and that each case/simulator target matches claimed protocol/functionality and has valid proof structure; do not accept any `ProofItem::Case` with `using`; treat unsupported/irrelevant cases as no reactive evidence; add negative tests for fake/nested cases.

---

### `EXT-GW5-173` — Critical — Adequacy weak-primitive gate is case-sensitive on `Soundness`; lowercase `requires ZKP.soundness` bypasses and `Proofed`

- **Category:** 1 (False PROOFED / adequacy policy bypass) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/adequacy.rs:645-657` (`has_only_plain_soundness` checks exact `r == "Soundness" || r.ends_with(".Soundness")` case-sensitively), while `assumptions.rs:643-671` lowercases capability resolution
- **Root cause:** Capability names resolve case-insensitively in typecheck/capability matching (lowercases), but Gate 3 plain-soundness detector compares exact-case suffix. `requires ZKP.soundness` resolves to ZKP Soundness capability yet `has_only_plain_soundness` returns false, so proof using `ZKP.extract` under only plain Soundness isn't rejected for missing KnowledgeSoundness.
- **Repro (`zkp_soundness3.oven`):**
```oven
level L2
import std.crypto.ZKP
game G: return 0
theorem t
  requires ZKP.soundness
  claim: G ~=_c G
  bound: 0
proof:
  x = ZKP.extract(p)
```
```sh
oven check --format json zkp_soundness3.oven     # EXIT 0 Ok
oven bake --no-lean --format json zkp_soundness3.oven # EXIT 0 Proofed
oven check --format json zkp_soundness3_ctl.oven # ZKP.Soundness: EXIT 3 E_ADEQ_WEAK_PRIMITIVE
```
- **Observed:** lowercase `ZKP.soundness` check exit `0`, `ok:true`, diagnostics `[]`; bake exit `0`, `ok:true`, `verdict:"Proofed"` with only unlinked-games warning. Uppercase control exits `3`, `ok:false`, `E_ADEQ_WEAK_PRIMITIVE`.
- **Ground truth:** Capability names are case-insensitive; `ZKP.soundness` is same plain Soundness assumption as `ZKP.Soundness`, which is insufficient for `ZKP.extract` (requires KnowledgeSoundness). Gate must reject.
- **Expected:** Normalize capability names consistently before plain-vs-knowledge Soundness and other adequacy checks; lowercase/mixed-case must trigger `E_ADEQ_WEAK_PRIMITIVE`, not `Proofed`.
- **Fix:** Canonicalize capability strings case/format once (e.g., lowercase) and use canonical forms in `has_only_plain_soundness` and all adequacy gates; add case-variant tests for Soundness/KnowledgeSoundness and other capabilities.

---

### `EXT-GW5-174` — Medium — `cook --to latex --check` checks stale adjacent `.tex` instead of manifest-configured output dir

- **Category:** 4 (Config/path precedence) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/cook.rs:1069-1082` (`--check` resolves CLI out > existing adjacent `<stem>.tex` > kitchen out_dir), `kitchen.rs:294-307`
- **Root cause:** `--check` checks for an existing colocated `<stem>.tex` before using manifest `[cook.latex].out_dir`. A stale file next to source shadows the configured out dir, so drift is evaluated against wrong artifact even though cook normally writes to configured dir.
- **Repro:** Manifest `[cook.latex] out_dir="texout"`; generate `texout/a.tex` from v2 while stale `src/a.tex` remains from v1.
```sh
oven --manifest ProofOven.kitchen cook --to latex --check --format json src/a.oven
# EXIT 1 drift:true tex:"src/a.tex"
oven --manifest ProofOven.kitchen cook --to latex --check --out texout --format json src/a.oven
# EXIT 0 drift:false tex:"texout/a.tex"
```
- **Observed:** no `--out` exit `1`, `{"ok":false,"drift":true,"tex":"src/a.tex"}`; with `--out texout` exit `0`, `drift:false`, `tex:"texout/a.tex"`.
- **Ground truth:** Configured output dir is where cook writes; check should resolve there (after explicit CLI `--out`) and not prefer stale adjacent file; output is up to date -> exit0.
- **Expected:** Precedence CLI `--out` > manifest configured out_dir > adjacent fallback; `--check` should report no drift for configured current artifact.
- **Fix:** Change resolution order so manifest `kitchen_out_dir` (or resolved config) precedes existence check for adjacent file; add tests with stale adjacent and configured dir.

---

### `EXT-GW5-175` — Medium — `pantry vendor` snapshots unverified/stale path dependencies and still claims `airgapped_ready:true`

- **Category:** 4 (Supply-chain integrity) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/pantry.rs:919-956` (`sync_lockfile_from_manifest` reuses prior hash for unchanged req/path without rehashing), `:2617-2691`, `:2715-2724`
- **Root cause:** Vendor trusts cached lock digest, copies live dependency files without verifying, and sets `airgapped_ready:true` unconditionally (also includes catalog/no-file dest entries). Modified path dependency gets vendored with stale lock hash; audit then fails mismatch while vendor reported ready.
- **Repro:** Project with path dependency `local-aead`; `oven pantry install local-aead --path ./local_pkg` records lock blake3 `ffa5d590...`; modify `local_pkg/a.oven` (return 111→999); `oven pantry vendor --out ../vout --format json` exit0 writes vendor-manifest `airgapped_ready:true`, stale `blake3:"ffa5d590..."`; `oven pantry audit --format json` in project exits1 `path dependency BLAKE3 mismatch (locked ffa5d590..., actual 3e18db79...)`.
- **Observed:** vendor exit `0`; manifest claims airgapped ready with stale digest; audit exit `1` `ok:false` digest mismatch `local-aead`.
- **Ground truth:** Vendored package bytes do not match lock digest; cannot be airgapped-ready/verified. Should rehash/verify every vendored file against expected digest and fail on mismatch (or update lock explicitly).
- **Expected:** Recompute/validate hashes before copying; abort on mismatch; `airgapped_ready` only if every package/pack verified with content; include backend pack requirements truthfully.
- **Fix:** Rehash dependencies in vendor path (do not reuse cached lock hash without checking), compare to lock/package metadata, fail closed on mismatch; set airgapped_ready based on complete verified vendored content; add tests modifying path dependency before vendor.

---

### `EXT-GW5-176` — Medium — `pantry audit` never checks workspace completeness or `workspace_blake3`; unlisted files/tampered hash pass

- **Category:** 4 (Lockfile integrity audit gap) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/pantry.rs:2396-2527` (`audit` checks entries in `lock.files`/packages/packs only; never recomputes expected workspace file set/workspace_blake3 or verifies manifest packs present in lock)
- **Root cause:** Audit only verifies hashes of files already listed in lockfile; it does not recompute expected file set or `workspace_blake3`, and doesn't require manifest `[pantry.packs]` to appear in lock. Adding new `.oven` files or zeroing workspace hash still audits clean.
- **Repro:** Fresh project `ProofOven.kitchen` with `src_dirs=["src"]`, `src/a.oven`. Run `oven lock` then:
```sh
oven pantry audit --format json   # EXIT 0 verified_digests:2
printf 'level L1\n' > src/evil.oven
oven pantry audit --format json   # EXIT 0 ok:true verified_digests:2
sed -i 's/^workspace_blake3 = .*/workspace_blake3 = "000...0"/' proofoven.lock
oven pantry audit --format json   # EXIT 0 ok:true verified_digests:2
```
- **Observed:** all three audits exit `0`, `ok:true`, `error_count:0`, `verified_digests:2`, findings `[]`.
- **Ground truth:** Added workspace `.oven` file changes expected workspace set/hash; tampered `workspace_blake3` disagrees with actual; audit must report unlisted file/workspace digest mismatch (and missing pack locks).
- **Expected:** Recompute workspace file set + workspace_blake3, compare against lock; report unlisted/missing files and hash mismatch; verify manifest packs locked.
- **Fix:** In `pantry audit`, enumerate workspace according to manifest (same rules as lock), compare file set and workspace_blake3, verify manifest packs/packages entries; emit errors; add negative tests for added/removed files, tampered workspace hash, missing pack locks.

---

### `EXT-GW5-177` — Medium — Manifest project/dependency names escape output paths in `pantry publish`/`vendor`

- **Category:** 4 (Path traversal / output containment) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/pantry.rs:2788-2827`, `:2881-2893`, `:2653`; `kitchen.rs` manifest parser accepts arbitrary names
- **Root cause:** `project.name` and `[dependencies]` keys are interpolated into filesystem path joins without `validate_package_name`/containment checks. Absolute names and `..` escape `.proofoven/releases` and vendor `out/packages`.
- **Repro:**
```toml
# trav_pub/ProofOven.kitchen
[project]
name = "/tmp/po-ext-gw5n/eng/ABS_RECEIPT"
version = "1.0.0"
license = "MIT"
```
```sh
cd trav_pub && oven pantry publish --format json
# EXIT 0, name "/tmp/po-ext-gw5n/eng/ABS_RECEIPT",
# writes /tmp/po-ext-gw5n/eng/ABS_RECEIPT-1.0.0.receipt.json outside project
```
`trav_vend/ProofOven.kitchen` dependency key `"/tmp/po-ext-gw5n/eng/ABS_VEND"`:
```sh
cd trav_vend && oven pantry vendor --out out --format json
# EXIT 0, dest "/tmp/po-ext-gw5n/eng/ABS_VEND", writes /tmp/.../ABS_VEND/p.oven
```
- **Observed:** both exit `0`, `ok:true`; files created at `/tmp/po-ext-gw5n/eng/ABS_RECEIPT-1.0.0.receipt.json` and `/tmp/po-ext-gw5n/eng/ABS_VEND/p.oven` despite output dirs/out intended.
- **Ground truth:** Package/project/dependency names are identifiers and must be confined under chosen output/package roots; absolute/`..` names are path traversal and should be rejected.
- **Expected:** Reject invalid/absolute/traversal names before path joins; keep outputs under `.proofoven/releases`/out packages.
- **Fix:** Validate names with `validate_package_name` (ASCII alnum/_/- etc, non-empty, no path separators) at manifest parse/use; canonicalize/containment-check final paths under intended root before writing; test absolute/`..`/nested names for publish/vendor.

---

### `EXT-GW5-178` — Medium — Pantry-installed `@pack/verify-rust` invisible to `cook --verify-aeneas` and `workers` (wrong search root)

- **Category:** 4 (Toolchain discovery/config) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/pantry.rs:1387` (installs under `<manifest>/.proofoven/pantry/packs/...`), `cook.rs:802-848` (`verify_rust_pack_dirs` searches PATH, `$HOME/.proofoven`, env only), `workers.rs:58-79,136-180`
- **Root cause:** `pantry install` places packs in project-local `<manifest_dir>/.proofoven/pantry/packs`, but `cook` pack discovery and `workers status` only search PATH, global `$HOME/.proofoven/pantry`, `$PROOFOVEN_PANTRY_DIR`, never active manifest's project-local pack dir.
- **Repro (`packproj` with `@pack/verify-rust` installed under `.proofoven/pantry/packs/verify-rust/bin/{charon,aeneas}`):**
```sh
cd packproj && oven cook --to rust --verify-aeneas --format json a.oven
# EXIT 1, E_PACK_VERIFY_RUST_MISSING, searched_locations [PATH, /home/.../.proofoven/...]
HOME=/tmp/po-ext-gw5n/eng/emptyhome oven workers status --format json
# EXIT 0; @pack/verify-rust available:false, detected_binaries:[]
```
- **Observed:** cook exit `1` `missing_binaries:["charon","aeneas"]` with `searched_locations` omitting `.proofoven/pantry`; workers status exit `0` and `@pack/verify-rust` entry `available:false`, `detected_binaries:[]` despite installed local pack.
- **Ground truth:** Active project manifest has installed pack binaries locally; toolchain discovery should use loaded kitchen/manifest `.proofoven/pantry` layout (and workers should consult active project manifest).
- **Expected:** Include `<manifest_dir>/.proofoven/pantry/packs/...` in pack/binary search paths for cook/workers; report pack available if local binaries present/executable.
- **Fix:** Thread resolved `LoadedKitchen`/manifest dir into pack discovery; search project-local pantry before/alongside global; update workers status to inspect active manifest packs; add install→cook workers parity test.

---

### `EXT-GW5-179` — Medium — `pantry install --mirror` loses executable bits on tar-extracted pack binaries

- **Category:** 4 (Installation correctness/permissions) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/pantry.rs:1203-1256` (`try_extract_tar` writes regular files with `fs::write` ignoring tar `mode`)
- **Root cause:** Tar extraction creates files via `fs::write`, using default `0664` permissions instead of tar header `0755`, so installed binaries (`charon`, `aeneas`) are non-executable.
- **Repro:** Install `@pack/verify-rust` from tar payload whose `bin/charon`, `bin/aeneas` entries have mode 0755. Observed:
```text
664 packproj/.proofoven/pantry/packs/verify-rust/bin/aeneas
664 packproj/.proofoven/pantry/packs/verify-rust/bin/charon
```
`test -x .../bin/charon` exits `1`; invoking via pack path leads cook failure `failed to invoke 'charon': Permission denied (os error 13)`.
- **Observed:** installed executable binaries have mode 664; not executable; canonical pack cannot run.
- **Ground truth:** Archive permission 0755 is required for binaries; loss of exec bit makes package install unusable and reports success falsely.
- **Expected:** Preserve safe tar permissions (apply mode for regular files, chmod installed binaries) or explicit chmod after extraction; reject unsafe permissions; test exec bit post-install.
- **Fix:** In tar extraction, honor tar entry mode (masking to safe permission bits, e.g., mode & 0o755 for files), set permissions via `fs::set_permissions`; ensure bin/ packs executable; add install audit/test.

---

### `EXT-GW5-180` — Medium — `bake --target-bits` skips validation; negative value yields `Proofed`/target -1, NaN serializes null

- **Category:** 4 (CLI input validation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/lib.rs:921`, `bake.rs:7045-7060` (no finite/nonnegative check in bake), contrast `estimate.rs:718,906` validates `target_bits.is_finite() && >=0`
- **Root cause:** `estimate --target-bits` validates finite nonnegative, but `bake --target-bits` bypasses validation. Negative target makes any bound meet target and bake `Proofed` with target_bits -1; NaN/Inf leak into serde_json as null.
- **Repro (`e12_norefine.oven` L3 DDH proof, no source refine target):**
```sh
oven estimate e12_norefine.oven --target-bits=-1 --format json  # EXIT 1 invalid --target-bits
oven bake --no-lean --target-bits=-1 --format json e12_norefine.oven # EXIT 0 Proofed target_bits -1
oven bake --no-lean --target-bits nan --format json e12_norefine.oven # EXIT 4 BurntWeak target_bits null
```
- **Observed:** estimate exit `1`, error `invalid --target-bits '-1': must be finite and non-negative`; bake `-1` exit `0`, `ok:true`, `verdict:"Proofed"`, `target_bits:-1.0`; bake `nan` exit `4`, `verdict:"BurntWeak"`, JSON `target_bits:null` (non-finite serialization).
- **Ground truth:** Non-finite/negative bit targets are invalid and must be rejected before lowering/proof, matching `estimate`; negative target cannot be accepted as `Proofed`.
- **Expected:** Validate target_bits finite and >=0 in bake/manifest/profile resolution; emit exit1/Raw diagnostic, never `Proofed` on negative or null JSON.
- **Fix:** Centralize target_bits validation for bake and estimate (is_finite && >=0; upper bound optional); reject before execution with clear error; map non-finite to error not serde null; add tests -1/nan/inf/0.

---

### `EXT-GW5-181` — Medium — Global `--format sarif` silently ignored by many commands (rich/plain/JSON emitted)

- **Category:** 4 (CLI output contract parity) · **Phase:** `glass-box`
- **Files:** `proofoven-cli/src/{cook,diff,resolve,pantry,kitchen,workers,artifact}.rs` (branch only on `cfg.is_json()`, not `cfg.is_sarif()`); compare `audit.rs`/`bake.rs`/`estimate.rs`
- **Root cause:** Global `--format sarif` accepted but many commands ignore it, emitting rich cards/raw Lean/plain instead of SARIF; no rejection. Automation consuming SARIF receives invalid non-SARIF output though exit0.
- **Repro:**
```sh
oven diff simple.oven simple.oven --format sarif   # EXIT 0, starts rich "╭─ ProofOven Semantic Diff ─ ... IDENTICAL"
oven workers status --format sarif                 # EXIT 0, rich table/card
oven resolve simple.oven --format sarif            # EXIT 0, rich card
oven lock --format sarif                           # EXIT 0, rich card
oven pantry list --format sarif                    # EXIT 0, rich card
oven verify-artifact thm_simple.oven --no-lean --format sarif # EXIT 0, rich card
```
- **Observed:** all exit `0`; diff/workers rich output begins `╭─ ProofOven ... ─╮` rather than JSON SARIF; cook `--to lean --format sarif` emits raw Lean, `--to ir --format sarif` JSON.
- **Ground truth:** Global --format contract advertises sarif for CLI; silent fallback to different format is deceptive for CI/security tooling; should either emit valid SARIF or error unsupported.
- **Expected:** All commands implement SARIF for error/findings (at least valid minimal SARIF) or reject `--format sarif` with clear error; never silently emit rich/plain/raw. Ensure JSON/plain/SARIF consistency.
- **Fix:** Add centralized `cfg.is_sarif()` branch/output wrapper and implement/emit valid SARIF in each command (or return explicit unsupported-format error); add output-format parity smoke tests across commands.

---

### `EXT-GW5-182` — Medium — `workers status` reports Tier-2 packs available for directories/non-executable PATH entries

- **Category:** 4 (Toolchain discovery false availability) · **Phase:** `glass-box`
- **Files:** `proofoven-cli/src/workers.rs:58-79` (`which_exists` checks `Path::exists()` only, not regular/executable/probe)
- **Root cause:** Pack detection uses `Path::exists()` on each PATH/HOME location; directories or non-executable files named `z3`/`lean` are treated as available binaries. Reports `available:true` with `detected_binaries` that cannot execute.
- **Repro:** Create directories `fakebin/z3`, `fakebin/lean`; run with `PATH="$fakebin:/usr/bin:/bin"` and empty HOME.
```sh
oven workers status --format json   # EXIT 0
```
- **Observed:** JSON reports `{"name":"@pack/smt","available":true,"detected_binaries":["z3"],...}` and `{"name":"@pack/lean","available":true,"detected_binaries":["lean"],...}` for directory entries.
- **Ground truth:** Tier-2 tools must be executable regular files (and ideally respond to version probe); directories/non-executable files are not usable tools.
- **Expected:** Reuse EngineRegistry-style probe (`is_file`, executable bit, run version/help) before available:true; never mark pack available for directories/non-executables.
- **Fix:** Replace `Path::exists` check with canonical executable lookup (`is_file` + permissions + probe command); list failed probe details; add tests with directory/non-executable/exit-error fakes.

---

### `EXT-GW5-183` — Critical — Linear/quantum no-cloning checker skips Map/comprehension/Slice/Print/Log/Leak/Recv, accepting qubit cloning

- **Category:** 1 (False `ok:true` / linearity/no-cloning safety bypass) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs` (`check_linear_expr` has `_ => {}`, never visits `Expr::Map`, `ListComp`, `SetComp`, `Slice`, `Range`, `Realizes`, `Indiff`; `check_linear_stmt` also `_ => {}` omitting `Stmt::Print`, `Log`, `Leak`, `Recv`, etc.)
- **Root cause:** Linear/quantum resource checker has incomplete manual visitor with catch-all no-op; linear values nested in maps/comprehensions/slice/range/wrappers or consumed in print/log/leak/recv statements are never checked for duplicate use/cloning or linear consumption. Qubits from `qalloc` can be cloned/used twice in those constructs without error.
- **Repro (`lin_ctrl.oven` / `lin_map.oven` / `lin_listcomp.oven` / `lin_print.oven`):**
```oven
fn bad_clone_map():
  q = qalloc(1)
  m = { "a": q, "b": q }
  return m
fn bad_clone_listcomp():
  q = qalloc(1)
  xs = [q | i in 0..2]
  return xs
fn bad_double_print():
  q = qalloc(1)
  print(q)
  print(q)
  return 0
```
```sh
oven check --format json lin_ctrl.oven      # EXIT 1 E_TYPE_LINEAR_USE_AFTER_MOVE (control tuple)
oven check --format json lin_map.oven       # EXIT 0 Ok
oven check --format json lin_listcomp.oven  # EXIT 0 Ok
oven check --format json lin_print.oven     # EXIT 0 Ok
```
- **Observed:** tuple control exits `1` `E_TYPE_LINEAR_USE_AFTER_MOVE` (`'q' cannot be reused or cloned`); map, list-comprehension, and double-print variants exit `0`, `ok:true`, `status:"Ok"`, no diagnostics.
- **Ground truth:** `qalloc(1)` creates one linear qubit whose no-cloning/no-duplication invariant forbids repeating `q` in a map value pair, comprehension duplication, or double print/consumption; expected `E_TYPE_LINEAR_USE_AFTER_MOVE`/Raw all cases.
- **Expected:** Exhaustive traversal of every Expr/Stmt variant for linearity; reject duplicate/clone and missing consumption; unknown variants fail closed, not skipped.
- **Fix:** Replace `_ => {}` catch-alls with exhaustive matches/recursive visitor over map keys/values, list/set comprehensions, slices/ranges, Realizes/Indiff, Print/Log/Leak/Recv; fail closed on unsupported variants; add linearity tests for all constructs.

---

### `EXT-GW5-184` — Critical — Termination checker ignores mutual recursion; L3 accepts non-terminating mutually recursive functions

- **Category:** 1 (False termination/well-foundedness acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:6382-6460` (`check_decreases_measures` collects only calls whose callee equals current function name; mutual recursion never collected, so `calls.is_empty()` skips check)
- **Root cause:** Termination checker only scans direct self-calls, not whole call graph/SCC. Mutually recursive `even`/`odd` functions (with no measure or with non-decreasing mutual calls `odd(n+1)`/`even(n+1)`) are never recognized as recursive, so L3 accepts them as well-founded despite nontermination.
- **Repro (`mutual.oven`, `mutual_dec.oven`):**
```oven
level L3
fn even(n: Int) -> Bool:
  if n == 0:
    return true
  return odd(n + 1)
fn odd(n: Int) -> Bool:
  if n == 0:
    return false
  return even(n + 1)
// mutual_dec adds `decreases n` to both functions, calls still n+1
```
```sh
oven check --format json mutual.oven      # EXIT 0 Ok
oven check --format json mutual_dec.oven  # EXIT 0 Ok
oven eval mutual.oven 'even(1)' --format plain # EXIT 1 call stack overflow
oven check --format json self_inc.oven    # direct recursion control: EXIT 3 E_LEAN_TERMINATION_UNPROVED
```
- **Observed:** both mutual files exit `0`, `ok:true`, diagnostics `[]`; runtime `even(1)` exits `1` `error: call stack overflow`. Direct recursive `f(n+1)` control exits `3` `E_LEAN_TERMINATION_UNPROVED` (`recursive call to 'f' does not strictly decrease declared measure`).
- **Ground truth:** `even(1)->odd(2)->even(3)->...` never terminates; `decreases n` with call `n+1` violates decrease. L3 must reject both.
- **Expected:** Build mutual call graph/SCC and require/validate `decreases` measure for every cycle edge; reject non-terminating or non-decreasing mutual recursion (`E_LEAN_TERMINATION_UNPROVED`).
- **Fix:** Compute strongly connected components over function call graph; for every SCC with cycle require declared measures and check each call edge strictly decreases callee measure (including mutual/indirect recursion); fail closed when missing; add mutual-recursion tests with/without measures.

---

### `EXT-GW5-185` — Critical — Schnorr/FROST/AdaptorSig/ZKP verifiers accept identity public key; arbitrary signatures/proofs forged

- **Category:** 1 (False verification / universal forgery) · **Phase:** `glass-box`
- **Previously documented internally:** DEEP-EVAL-06/R2-STD-08 (FROST/AdaptorSig identity PK) and DEEP-EVAL-02 family; identity-key forge across Schnorr/ZKP mirrors still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `proofoven-eval/stdlib/frontier_advanced.oven:242` (`FROST.verify`), `stdlib/frontier_modes.oven:238,263` (`AdaptorSig.verify`/`pre_verify`), `stdlib/zk_and_helpers.oven:102` (`SigmaBullets.verify`/`ZKP.verify`), Rust mirrors `stdlib/frontier.rs:2555,2638,2673`, `stdlib/crypto.rs` (`verify_zkp_proof`), `verify_dleq_proof`; identity group element not rejected
- **Root cause:** Ristretto/Schnorr-family verifiers check point-on-curve but never reject identity (zero/degenerate) public key. For `Y=identity`, every `c*Y` is identity, so `z*G == R + c*Y` accepts arbitrary `R=z*G`, `z`, message. For ZKP/SigmaBullets, attacker sets `public_key=identity_bytes`, `R=G`, `z=1`, recomputes Fiat–Shamir challenge normally, and proof verifies for any statement without witness. BLS verifier rejects zero keys; these do not.
- **Repro (`idforge.oven` / `zkp_idforge.oven`):**
```oven
fn forge_frost() -> Bool:
  id = Ristretto255.identity()
  return FROST.verify(id, 0:128, (id, 0))
fn forge_adaptor() -> Bool:
  id = Ristretto255.identity()
  return AdaptorSig.verify(id, 0:128, (id, 0))
```
`zkp_idforge.oven` crafts `proof` with `public_key=identity`, `commit=generator`, `response=1`, `challenge=hash_scalar(...)`, verifies via `SigmaBullets.verify(tag, stmt, proof)`.
```sh
oven check --format json idforge.oven       # EXIT 0
oven eval idforge.oven 'forge_frost()' --format plain   # true
oven eval idforge.oven 'forge_adaptor()' --format plain # true
oven check --format json zkp_idforge.oven   # EXIT 0
oven eval zkp_idforge.oven 'forge_zkp()' --format plain  # true
```
- **Observed:** checks exit `0`; `forge_frost()`, `forge_adaptor()`, and `forge_zkp()` all print `true`, exit `0`.
- **Ground truth:** Identity is not a valid signature/proof public key; Schnorr verification with zero key degenerates to knowledge of any `R,z` and accepts arbitrary message/statement; BLS correctly rejects zero public keys. Must return `false`/error.
- **Expected:** Reject identity/zero/small-order public keys and commitments in FROST/AdaptorSig/SigmaBullets/ZKP and mirrors; verify key provenance/generation and subgroup membership; forged verifications return false.
- **Fix:** Add point != identity and prime-order subgroup checks (non-zero/non-small-order) for all public keys, commitments, proof points in FROST/AdaptorSig/ZKP/Schnorr/DLEQ verifiers (Rust and self-hosted .oven); reject identity explicitly; add identity-key forgery tests.

---

### `EXT-GW5-186` — High — ProVerif translator omits constant declarations nested in `Sign`/decrypt/DH/XOR/Eq/FuncApp subterms → `MODEL-ILLFORMED`, masking Tamarin `BURNT`

- **Category:** 6 (Engine-layer translation failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engine/src/proverif.rs` (path `proofoven-engines/src/proverif.rs`) `collect_term_consts`, `collect_step_consts`, `render_pv_term`
- **Root cause:** `collect_term_consts` recurses only through `Const`, `Tuple`, `Aenc`, `Senc`, `Hash`, `Hmac`, `Diff`; it omits `Sign`, `Adec`, `Sdec`, `DhExp`, `Xor`, `Eq`, `FuncApp`, etc. A literal nested in e.g. `sign(sk_Alice,"tag")` is not emitted as `const c_tag`, but `render_pv_term` emits `sign(c_tag,sk_self)`, so ProVerif reports `c_tag not declared`.
- **Repro (`signconst.oven`):**
```oven
level L1
protocol SignConst
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      sig = sign(sk_Alice, "tag")
    Alice -> Bob: sig
```
```sh
oven attack signconst.oven --engine proverif --format json # EXIT 1 MODEL-ILLFORMED
oven bake signleak.oven --engine tamarin --no-lean --format json # EXIT 5 Burnt
oven bake signleak.oven --engine both --no-lean --format json # EXIT 1 Raw MODEL-ILLFORMED
```
- **Observed:** `--engine proverif` exit `1`, `symbolic_engines.model_illformed:true`, notes `proverif reported MODEL-ILLFORMED: Error: Variable, function, name, or predicate c_tag not declared.` `signleak` (nonce leak + `sign(sk_Alice,"tag")`) Tamarin exit `5` `Burnt` (verified replay), `--engine both` exit `1` `verdict:"Raw"`, symbolic model-illformed `c_tag not declared`.
- **Ground truth:** ProVerif translation of sign/dh/xor/eq/funcapp with literal constant must declare that constant like other terms; ProVerif syntax error is translation bug and masks Tamarin's verified attack in `both`.
- **Expected:** Collect constants recursively over every term constructor and declare all referenced constants; `--engine proverif` should produce valid model (and `both` retain Tamarin Burnt), not MODEL-ILLFORMED.
- **Fix:** Make `collect_term_consts`/`collect_step_consts` exhaustive over all `SymTerm`/step variants (or generic visitor), declare every `Const`; add regression tests for literals inside Sign/Adec/Sdec/DhExp/Xor/Eq/FuncApp and `both` combine path preserving definite Burnt.

---

### `EXT-GW5-187` — Critical — `bake` hardcodes property trial counts and ignores kitchen/profile `exec.property_trials`, letting failing scheme auto-property pass `ok:true`

- **Category:** 1 (False `ok:true`/false acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs` (`run_inline_tests_for_bake` sets `default_property_trials=Some(32)`; scheme auto-properties `None` → fallback256), `proofoven-cli/src/lib.rs` (`BakeOptions` carries no `property_trials`)
- **Root cause:** `oven test` honors manifest/profile `[exec].property_trials` via `resolve_kitchen_property_trials`; `oven bake` constructs separate EvalOptions with hardcoded 32 for `Pr[...]` and 256 for scheme auto-properties, ignoring resolved property_trials. A rare failing scheme round-trip property that `test` catches with configured 1000 trials is missed by `bake`'s 256, yielding `ok:true`.
- **Repro (`proj/ProofOven.kitchen` `[exec] property_trials=1000`, `s.oven` `RareBad` SymEnc decrypt fails when `ct xor k == 1`):**
```sh
cd proj && oven test s.oven --seed 0 --format json   # EXIT 1 failed RareBad property
cd proj && oven bake s.oven --seed 0 --no-lean --format json # EXIT 0 ok:true NoClaims
```
- **Observed:** `test` exit `1`, `ok:false`, `failed:1`, error `E_SCHEME_ROUNDTRIP_FAILED: RareBad round-trip check failed on trial 331 (--seed 0x...): decrypt(encrypt(m)) != m`. `bake` exit `0`, `ok:true`, `verdict:"NoClaims"`, no failed tests.
- **Ground truth:** Same deterministic seed/property and configured 1000 trials; `bake` must honor same trial budget as `test`, observe failure, and reject (`ok:false`/nonzero), not report `NoClaims`/`ok:true`.
- **Expected:** Pass resolved `property_trials` (kitchen/profile/CLI) into bake inline/scheme EvalOptions; no hardcoded 32/256; `bake` and `test` agree on property failures.
- **Fix:** Add `property_trials` to BakeOptions/ResolvedConfig and thread into `run_inline_tests_for_bake` and scheme auto-property EvalOptions; unify default with `test`/manifest; add parity test for failing property under configured trials.

---

### `EXT-GW5-188` — Medium — `resolve` law harness ignores declared parameter types (`Bits(8)` synthesized as 16-byte value), causing false `E_RESOLVE_NO_MATCH`

- **Category:** 4 (Harness/type semantics) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/resolve.rs` (`synth_param_value` only handles named Int/Bool/Str; `TypeExpr::Bits(N)`, `Word`, `Array`, `Tuple`, `Byte` fall through to name heuristic/default byte lengths `[16,0,1,32,47,64]`), duplicated in `proofoven-wasm/src/lib.rs`
- **Root cause:** Law parameter synthesis ignores declared width/type annotations. A law parameter `m: Bits(8)` receives a 16-byte value, so `len(m)==1` law evaluates false for all candidates and resolver returns `E_RESOLVE_NO_MATCH` although valid crypto hashes satisfy one-byte length behavior.
- **Repro (`lawbits.oven`):**
```oven
stub TinyHash : Hash:
  properties: [CRHF]
  view: [stateless, deterministic]
  law onebyte(m: Bits(8)): len(m) == 1
```
```sh
oven resolve lawbits.oven --format json # EXIT 1 E_RESOLVE_NO_MATCH
```
- **Observed:** exit `1`, `ok:false`, outcome `no_match`, law rejection `law onebyte evaluated to false [counterexample: m=0xf3796487132833296e3c44f5ed4689e1]` (16-byte value, not `Bits(8)`).
- **Ground truth:** Law parameter typed `Bits(8)` should synthesize 1-byte value; `len(m)==1` then true and candidate hash(es) should resolve, not be rejected due wrong input type.
- **Expected:** Type-directed synthesis for Bits(N)/Byte/Word/Array/Tuple etc honoring widths; only reject if law genuinely violated; fail closed on unsupported types without false law rejection.
- **Fix:** Extend `synth_param_value` to interpret `TypeExpr::Bits(n)`/Byte/Array/Tuple/FixedBytes and all numeric widths; shared with WASM; add type-width law tests.

---

### `EXT-GW5-189` — Medium — `oven diff` serializes unhandled header expressions via Rust `Debug` (includes source spans), reporting whitespace-only files as semantically changed

- **Category:** 4 (False diff/debug metadata leak) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/diff.rs` (`compact_expr` fallback `other => format!("{other:?}")`; used for assuming/requires/oracles; only handles Ident/Str/Int/Float/Bool/Field/Call/Tuple, misses `Expr::Binary`)
- **Root cause:** `compact_expr` falls back to Rust Debug for unhandled expression nodes; Debug output includes `Spanned` source `Span` offsets/lines/cols. Whitespace/comment shifts alter span coordinates even when lowered IR digest identical, so `protocol_diffs` shows requires_added/removed and `has_changes:true`.
- **Repro (`d1.oven`/`d2.oven` whitespace-only different, both `requires x > 1`):**
```sh
oven diff d1.oven d2.oven --format json
```
- **Observed:** exit `0`, `ok:true`, `has_changes:true`, `v1_digest == v2_digest` (`754fd9...acc1`); `protocol_diffs[0]` `requires_added`/`requires_removed` contain `Binary { op: Gt, lhs: Spanned { node: Ident("x"), span: Span { start: 88, end: 89, line: 6, col: 12 } }, ... }` vs span start87 line5 etc.
- **Ground truth:** Files differ only in whitespace/comments; semantics and IR digest equal, so `has_changes` must be false; diff must not expose non-canonical Debug spans or treat span changes as semantic changes.
- **Expected:** Canonical expression renderer/AST equality for all Expr variants ignoring spans; identical semantics => IDENTICAL, no Debug payload.
- **Fix:** Implement exhaustive canonical `compact_expr` (or compare structured expressions ignoring spans) covering Binary/Unary/If/Set/List/Map/Bits/etc; never fall back to Debug; add whitespace/span invariance tests and assert no `Spanned`/`Span` in JSON diff output.

---

### `EXT-GW5-190` — Medium — `pantry install --mirror` marks unvalidated pack available; `pantry update` drops mirror metadata and flips status

- **Category:** 4 (Pack integrity/status) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/pantry.rs` (`cmd_install` mirror branch sets `probed.status="available"` without checking payload structure/binaries; `cmd_update` re-probes only PATH binaries and overwrites lock metadata)
- **Root cause:** After SHA-256 verification mirror install does not validate archive is valid pack/contains expected binaries; unconditionally sets status available, writes manifest/lock, emits ok:true. `pantry update` later replaces lock metadata with `probe_pack` (missing-binary), discarding sha256/payload/install_dir and changing blake3.
- **Repro:** Mirror manifest points to `smt.tar` containing `not-a-tar-payload` (17 bytes).
```sh
cd projpack && HOME=emptyhome PATH=/nonexistent oven pantry install @pack/smt --mirror mir --format json # EXIT 0
cd projpack && HOME=emptyhome PATH=/nonexistent oven pantry update --format json # EXIT 0 changed1
```
- **Observed:** install exit `0`, `ok:true`, pack status `"available"`, detected only `{install_dir,payload,sha256}`, no z3/cvc5/bitwuzla; manifest writes status available; lock `[packs."@pack/smt"] status="available"`. Update exit `0`, `changed_count:1`, lock status becomes `"missing-binary"`, detected metadata emptied, blake3 changes.
- **Ground truth:** Invalid non-tar payload contains no pack/binaries, cannot be `available`; install should fail validation or mark extracted-unverified; update should preserve mirror provenance/metadata if re-probing or report missing binaries consistently.
- **Expected:** Validate pack archive layout/expected binaries before success; status reflects actual availability; update handles mirror-installed packs without silently dropping metadata; manifest/lock consistent.
- **Fix:** Parse/validate pack manifest and expected binaries in mirror payload; fail on invalid archive or mark unverified/missing-binary; preserve and merge mirror metadata in update/probe instead of overwriting; add invalid-archive and install→update status tests.

---

### `EXT-GW5-191` — Medium — `verify-artifact` directory walker follows symlink dirs without containment/cycle checks, hashing external files and inflating counts

- **Category:** 4 (Path containment/cycle bug) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/artifact.rs` (`collect_oven_files_recursive`: `path.is_dir()` follows symlink dirs; no canonical-root containment or visited-inode set)
- **Root cause:** Directory walker follows symlinked directories recursively with no canonical-root containment or visited-set cycle detection. External files reached via symlink are included in artifact digest/verification under internal paths; recursive symlink cycles duplicate same physical file until OS ELOOP (~41 copies).
- **Repro:**
```sh
# loop/sub/a.oven plus symlink loop/sub/up -> ..
oven verify-artifact loop --no-lean --format json
# EXIT 0 ok:true files_checked:41; hashed_files ["sub/a.oven","sub/up/sub/a.oven",...]
# symtgt/link -> /tmp/.../symout containing ext.oven outside target
oven verify-artifact symtgt --no-lean --format json
# EXIT 0; hashed_files ["link/ext.oven"] external file included
```
- **Observed:** loop artifact exit `0`, `ok:true`, `files_checked:41`, 41 duplicated hashed paths; symlink target exit `0`, `files_checked:1`, hashed file `link/ext.oven` outside root.
- **Ground truth:** Artifact verification must hash only files physically contained in target tree and terminate deterministically; symlink cycles/external symlinks must be rejected or ignored, not inflate files/theorems or include external contents.
- **Expected:** Walk without following symlink dirs (or canonicalize+contain under target root), track visited directory IDs to avoid cycles; reject unsafe symlinks with diagnostic; deterministic file count.
- **Fix:** In `collect_oven_files_recursive`, use `symlink_metadata`/`file_type().is_symlink()` skip/reject symlink dirs, canonicalize root and ensure child starts_with root, track visited inode/dev set; add cycle/external symlink regression tests.

---

### `EXT-GW5-192` — Medium — `oven bake` panics on non-UTF-8 CLI arguments due `std::env::args()` UTF-8 unwrap in budget discovery

- **Category:** 4 (Robustness/Unicode argv panic) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs` (`discover_bake_budgets`: `let args: Vec<String> = std::env::args().collect();`); `execute_cli` already accepts OsString/clap PathBuf
- **Root cause:** Clap accepts `OsString`/`PathBuf`, but `cmd_bake` re-reads process args via `std::env::args()` (UTF-8 only) to recover `--manifest`/`--profile`. Any non-UTF-8 argument (valid Unix path) panics in `env::args` unwrap before budget resolution.
- **Repro:** valid file path `.../bad_\xff.oven`; invoke `oven bake --no-lean --format plain <path>` via `subprocess` bytes argv.
```text
EXIT 101
thread 'main' panicked at library/std/src/env.rs:937:51:
called `Result::unwrap()` on an `Err` value: "/tmp/.../bad_\xFF.oven"
```
- **Observed:** exit `101`, panic on invalid Unicode path; no file processing.
- **Ground truth/expected:** Valid Unix paths may contain non-UTF-8 bytes; CLI must accept them via OsString/PathBuf and fail with normal diagnostic if unsupported, never panic. Do not reparse process args as UTF-8 strings.
- **Fix:** Use `std::env::args_os()`/clap-parsed options/context (propagate manifest/profile from CLI args instead of rescanning env); avoid UTF-8 `String` for paths; test non-UTF-8 filename on bake/other commands.

---

### `EXT-GW5-193` — Medium — `estimate --scheme` emits unrelated MLWE plot/export for unsupported scheme families (e.g., `md5`/Broken)

- **Category:** 4 (Artifact misleading/label mismatch) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cli/src/estimate.rs` (`cmd_estimate_scheme` `build_plot_bundle(&est.family, Some(scheme), ..., true)`), `build_plot_bundle` unconditional MLWE fallback
- **Root cause:** For schemes whose family has no plot curve (broken/classic schemes), `build_plot_bundle` with `allow_mlwe_fallback=true` substitutes MLWE curve/key `"MLWE"`. `--plot`/`--export-svg`/`--export-pgfplots` render unrelated MLWE artifacts labelled as requested scheme.
- **Repro:**
```sh
oven estimate --scheme md5 --plot --format json # EXIT 4 BelowTarget, family Broken
```
- **Observed:** exit `4`, `ok:false`, `status:"BelowTarget"`, `estimate.family:"Broken"`; JSON `plot` starts `MLWE Classical Bit-Security Curve` (same fallback for SVG/pgfplots).
- **Ground truth:** An MD5/Broken scheme has no MLWE security curve; emitting an MLWE plot for it misrepresents result/artifact.
- **Expected:** Only use MLWE fallback when family is actually MLWE/lattice; otherwise return descriptive error or omit plot/export with clear diagnostic; never label unrelated MLWE curve as scheme's estimate.
- **Fix:** Gate MLWE fallback on family == MLWE/lattice; for unsupported plot families return error/empty plot; validate scheme-family/plot compatibility; add tests md5/Broken/AES ensure no MLWE plot.

---

### `EXT-GW5-194` — Critical — `claim: S is N` endpoints never bound to proof hops; arbitrary unrelated game equivalence proves scheme security

- **Category:** 1 (False PROOFED / invalid scheme-notion proof) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:1508-1560,2148-2160,8181-8210,8620-8630` (`scheme_notion_ctx` recognizes `BinOp::IsNotion`, but `extract_claim_game_endpoints` only handles `Indist*`, `unchecked_claim_label` only `Realizes`/`Indiff`, verdict never requires `scheme_notion_claim`/reduction)
- **Root cause:** `claim: Scheme is Notion` endpoints are not bound to proof hops and theorem verdict does not require a scheme-notion reduction/claim. An unrelated zero-loss game equivalence `G0 ~> G1 by egg` satisfies theorem for any scheme notion, even without reduction proving scheme security. At L3 a rust certificate is emitted/verified for this bogus proof.
- **Repro (`notion_bypass.oven`):**
```oven
level L2
import std.notions.IND_CPA
import std.assump.DDH
module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1
  game G0: return 0:128
  game G1: return 0:128
  theorem elgamal_cpa
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
```
```sh
oven bake --no-lean --format json notion_bypass.oven    # EXIT 0 Proofed
oven bake --no-lean --format json notion_bypass_l3.oven # EXIT 0 Proofed
```
- **Observed:** both exit `0`, `ok:true`, `verdict:"Proofed"`, diagnostics `[]`; L2 reports Perfect-IT 0 bound, no reduction; L3 Rust certificate verified. Proof contains only unrelated `G0 ~> G1`; no scheme reduction/correctness proof.
- **Ground truth:** `MyElGamal` IND_CPA requires a valid DDH reduction/proof targeting the scheme; unrelated game equivalence of `return 0` games proves nothing about ElGamal. Must be rejected/unchecked, not `Proofed`.
- **Expected:** Scheme-notion claims must bind to a verified reduction or scheme proof; unrelated hops cannot discharge them; fail closed if no scheme_notion_claim/reduction evidence.
- **Fix:** Include `IsNotion` in claim endpoint/topic extraction; require scheme-notion theorem to have matching verified reduction/scheme proof and non-empty `scheme_notion_claim`; reject unrelated hops at L2/L3; add negative test with unrelated games.

---

### `EXT-GW5-195` — Critical — Game lowering silently drops `using` call overrides, equating semantically different games

- **Category:** 1 (False PROOFED / translation drops semantics) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:1100-1112` (`Expr::Call { callee, args, .. }` ignores `using`; `CanonExpr::Call` has no using field; purity/scanners similarly)
- **Root cause:** `lower_syntax_expr` discards `Expr::Call.using`, so games differing only in call-site using override lower to same `CanonExpr`. `map(using SHA256 = fake)` and plain `map` canonicalize identically, proving false zero-loss equivalence.
- **Repro (`game_using_bypass2.oven`):**
```oven
level L2
fn fake(x: Bits(256)) -> Bits(256):
  return 0:256
game G0:
  xs = [1:256]
  ys = map(using SHA256 = fake)(xs, (x) => SHA256(x))
  return ys[0]
game G1:
  xs = [1:256]
  ys = map(xs, (x) => SHA256(x))
  return ys[0]
theorem t_using_bypass
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by canonicalize
```
```sh
oven bake --no-lean --format json game_using_bypass2.oven # EXIT 0 Proofed
oven test --format json using_runtime_check2.oven           # runtime confirms override changes result: passed1
```
- **Observed:** bake exit `0`, `ok:true`, `verdict:"Proofed"`, `✓ verified G0 ~> G1 by canonicalize | loss: 0`; runtime check passes showing `using SHA256=fake` changes evaluation.
- **Ground truth:** In `G0`, `map` callback `SHA256(x)` uses overridden `fake`, returning `0:256`; in `G1`, `SHA256([1])` nonzero hash. Games are distinguishable (`G0[0]=0` vs hash), not equal/infinite Perfect-IT.
- **Expected:** Preserve call-site using bindings in canonical lowering or fail closed/unsupported; games with different using overrides cannot canonicalize equal; `bake` must not Proof.
- **Fix:** Add using override map to `CanonExpr::Call`/lowering and canonicalization, apply overrides during evaluation/rewrite; or reject using in game lowering fail-closed; add differential runtime/equivalence tests.

---

### `EXT-GW5-196` — Critical — Reduction oracle-call substitution misses Match/loops/Assert/index/map/lambda, leaving free oracle calls and false mechanically verified reductions

- **Category:** 1 (False PROOFED/invalid reduction verification) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:7161-7405` (`rewrite_oracle_calls_in_expr`/`_stmts` omit `Stmt::Match`, `For`/`While`/`Loop`, `Assert`, `Recv`, `Send` and `Expr::Field`/`Index`/`Slice`/`Map`/`ListComp`/`SetComp`/`Lambda`), `:7004` (`alpha_rename_assump_stmts`), `:6913` (`subst_syntax_stmts`)
- **Root cause:** Oracle-call rewriting/substitution skips many constructs; calls inside them remain as same uninterpreted `f(...)` in both Real and Ideal inlined reduction endpoints. `check_reduction_hop_with_file_context` then sees identical endpoints and marks reduction mechanically verified (`both real & ideal endpoints proved equivalent`) although oracle was never actually substituted/validated.
- **Repro (`red_match_bypass2_l3.oven`):**
```oven
level L3
import std.assump.PRF
fn f(i: Bits(128)) -> Bits(128):
  return i
game G0:
  match 0:128:
    _: return f(1)
game G1:
  match 0:128:
    _: return f(1)
reduction R(f) for PRF:
  f(0)
  match 0:128:
    _: return f(1)
theorem t_red_match
  assuming PRF
  claim: G0 ~= G1
  bound: Adv(PRF)
proof:
  G0 ~> G1 by reduce PRF using R
```
```sh
oven bake --no-lean --format json red_match_bypass2_l3.oven # EXIT 0 Proofed
```
- **Observed:** exit `0`, `ok:true`, `verdict:"Proofed"`, hop status `Verified`, detail `verified reduction 'R' to 'PRF' (both real & ideal endpoints proved equivalent)`, L3 Rust cert verified.
- **Ground truth:** Oracle call `f(1)` inside match arm must be substituted/validated against PRF real/ideal semantics (and reduction body actually simulated); leaving it free in both endpoints gives no reduction proof—`both endpoints equivalent` is vacuous. Marking mechanically verified is unsound; any arbitrary reduction using skipped constructs could falsely prove claims.
- **Expected:** Exhaustive oracle-call rewriting/alpha/substitution over all Expr/Stmt variants, or fail closed on unsupported constructs; residual free oracle calls/unsubstituted calls cannot count as verified reduction endpoints.
- **Fix:** Make rewrite/alpha/subst visitors exhaustive with fail-closed fallback; apply substitution inside Match/loops/Assert/index/map/comprehensions/lambdas; reject reduction verification if residual free oracle calls remain or unsupported nodes encountered; add negative reductions in each construct.

---

### `EXT-GW5-197` — High — Declared `reduction` methods ignored by concrete endpoint verification, rejecting valid reductions

- **Category:** 4 (False rejection / proof semantics omission) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:4424-4475` (`check_reduction_hop_with_file_context` receives only `rdecl.body`, never `rdecl.methods`)
- **Root cause:** Reductions written with `distinguish(...)`/method syntax have empty `rdecl.body`; endpoint verification skips/inlines nothing, leaving hop `Admitted`/L3 `Underbaked`. Equivalent body-style reduction `return A` is verified Proofed.
- **Repro (`red_method_decl.oven` vs `red_method_body.oven`):**
```oven
reduction R(A) for DDH(G):
  identify(X, Y, Z):
    return (X, Y, Z)
// body variant: reduction R(A) for DDH(G): return A
```
```sh
oven bake --no-lean --format json red_method_decl.oven # EXIT 3 Underbaked Admitted
oven bake --no-lean --format json red_method_body.oven # EXIT 0 Proofed Verified
```
- **Observed:** method-declaration reduction exit `3`, `ok:false`, `verdict:"Underbaked"`, diagnostics `E_PROVER_UNCHECKED_TACTIC`, hop Admitted; body variant exit `0`, `ok:true`, `verdict:"Proofed"`.
- **Ground truth:** `identify` method returning `(X,Y,Z)` is semantically identical to body returning `A`/adversary; both should verify. Ignoring declared methods wrongly rejects valid reductions.
- **Expected:** Include reduction methods (or normalize method bodies into reduction body) in endpoint inlining/verification; equivalent method/body reductions same result.
- **Fix:** Pass full reduction declaration/methods into `check_reduction_hop_with_file_context`; lower method bodies (`distinguish`/`identify` etc) into simulation expression; add parity tests method vs body forms.

---

### `EXT-GW5-198` — High — Freshness treats any lambda body as loop-nested, false `E_TYPE_NONCE_REUSE` on single-use captured pad

- **Category:** 4 (False positive / conservative rejection) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/freshness.rs:1416-1445` (`Expr::Lambda` always increments `loop_depth` by 1)
- **Root cause:** Any `<-$` pad captured/used inside a lambda is compared with `loop_depth+1 > sample.loop_depth`, falsely classified as "sampled outside a loop and reused inside loop" even when lambda defined/called once. Valid single-use OTP rejected.
- **Repro (`fresh_lambda_fp.oven`):**
```oven
level L2
fn f(m: Bits(128)) -> Bits(128):
  r <-$ Bits(128)
  g = (x) => x xor r
  return g(m)
```
```sh
oven check --format json fresh_lambda_fp.oven      # EXIT 5 E_TYPE_NONCE_REUSE
oven check --format json fresh_lambda_fp_ctrl.oven # inline `return m xor r`: EXIT 0 Ok
```
- **Observed:** lambda version exit `5`, `ok:false`, `E_TYPE_NONCE_REUSE`; inline control exit `0`, `ok:true`. Pad used once in both cases (lambda called once).
- **Ground truth:** Lambda definition/call once is not a loop/repeated consumer; single-use pad is sound OTP; should exit0.
- **Expected:** Track lambda invocation multiplicity/loop context rather than unconditionally incrementing loop_depth; do not emit reuse for single-use lambda capture.
- **Fix:** Distinguish lambdas/loops; increment depth only within actual loop bodies or when lambda invoked multiple times; analyze call-site multiplicity; add lambda capture one-use tests.

---

### `EXT-GW5-199` — Critical — Static typechecker never merges `match` arm environments, missing return/type mismatches

- **Category:** 1 (False `ok:true` / type-safety acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:11200-11213` (`check_stmt_types` checks each `Stmt::Match` arm in local `arm_env`, never merges/lifts arm env into `env`)
- **Root cause:** After `match`, outer type env retains pre-match variable types; assignments inside arms invisible to following statements/return checking. Assigning `Bits(1)` to variable declared `Bits(128)` inside both arms leaves outer env believing `Bits(128)`, so `return y` accepted.
- **Repro (`match_type_env.oven`):**
```oven
level L2
fn f(x: Bool) -> Bits(128):
  y: Bits(128) = 0:128
  match x:
    true:  y = 0:1
    false: y = 0:1
  return y
```
```sh
oven check --format json match_type_env.oven   # EXIT 0 Ok
oven check --format json match_type_control.oven # direct y=0:1: EXIT 1 E_TYPE_MISMATCH
```
- **Observed:** match version exit `0`, `ok:true`, diagnostics `[]`; direct control exits `1`, `E_TYPE_MISMATCH` (`return statement in fn f expects Bits(128), got Bits(1)`).
- **Ground truth:** Both arms assign `y: Bits(1)`, so `return y` returns Bits(1) where Bits(128) expected; must report `E_TYPE_MISMATCH`.
- **Expected:** Merge/join all arm environments into outer env after match (conservative types); reject type mismatch; fail closed for incompatible arm types.
- **Fix:** Implement environment merge/join after all `Match` arms (and branch constructs) updating `env`; propagate assigned variable types; add match/if type-flow tests.

---

### `EXT-GW5-200` — Critical — Static typechecker checks callee arity but not user-function argument types

- **Category:** 1 (False `ok:true` / type-safety acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:11498-11530` (`Expr::Call` only `check_call_arity`; no `check_value_against_expected` against `FnSig` param types), `:12005-12095` (`check_call_arity` only named args/arity)
- **Root cause:** Calls to user-declared `fn` infer argument expressions but never validate their types against parameter types. `g("not-bits")` passes `Str` where `Bits(128)` expected.
- **Repro (`fn_arg_type.oven`):**
```oven
level L2
fn g(x: Bits(128)) -> Bits(128):
  return x
fn h() -> Bits(128):
  return g("not-bits")
```
```sh
oven check --format json fn_arg_type.oven # EXIT 0 Ok diagnostics:[]
```
- **Observed:** exit `0`, `ok:true`, `status:"Ok"`, diagnostics `[]`; invalid `Str` argument accepted for `Bits(128)`.
- **Ground truth:** Argument type mismatch should yield `E_TYPE_MISMATCH` (just as return type mismatch does).
- **Expected:** For every user function call validate each positional/named/default argument against declared parameter type; emit E_TYPE_MISMATCH and fail check.
- **Fix:** After arity resolution, run `check_value_against_expected` for every argument using `FnSig` parameter types (including named/default/rest); add negative call-arg type tests.

---

### `EXT-GW5-201` — High — Targeted HNP verifier accepts underdetermined/wrong secret candidate as verified `KeyRecovery`

- **Category:** 3 (False BURNT / fabricated verified witness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:982-1026` (`verify_ecdsa_hnp_candidate` only checks candidate satisfies every sample equation/leak constraint), `:4985-5008` (`audit_hnp` solver callback/acceptance)
- **Root cause:** HNP candidate verifier does not require uniqueness of `d`, matching public key, or enough information to determine secret. With two samples and 1-bit leak many candidates satisfy all checks; lattice solver returns arbitrary one and target reported as `reexecuted_verified` `KeyRecovery` even though not true key.
- **Repro (`hnp_p256.json`):** P-256 order `q`, two samples generated from true secret `d=0xdb4da5f5ec87afa1`, `leaked_msb_bits:1`, no `public_key`.
```sh
oven attack hnp_p256.json --format json # EXIT 5 Burnt
```
- **Observed:** exit `5`, `concrete_audit.verdict:"Burnt"`, witness `BRK-ECDSA-HNP` `reexecuted_verified:true`, `recovered_secret:"sk=0x2492492492492470d5c66dbbd044800000000000000000000000000000000000"`; returned key differs from generating key but satisfies sample/leak checks (multiple candidates).
- **Ground truth:** Samples+1-bit leak underdetermine `d` (many keys satisfy), and returned candidate is not original secret; there is no sound key recovery, so cannot claim verified recovered secret.
- **Expected:** Reject/fail closed if samples/leak do not uniquely determine candidate or if no public key/known group verification; do not certify arbitrary consistent candidate as `KeyRecovery`.
- **Fix:** Require candidate uniqueness proof/enumeration check or public-key consistency; reject underdetermined HNP as inconclusive; verify recovered secret against public key when provided; add multi-solution HNP test.

---

### `EXT-GW5-202` — Critical — ROS session-domain check uses identifier-name heuristic; constant parameter named `tag` suppresses `E_PROTO_CONCURRENT_ROS`

- **Category:** 1 (False NO ATTACK / invariance violation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:4797-4832` (`expr_has_session_domain_binding` treats any identifier whose lowercased name equals/contains `sid`,`session`,`domain`,`transcript`,`ctx`,`tag`,`nonce_set` as session binding), called from `analyze_protocol_for_ros` `:4565-4585`
- **Root cause:** ROS session-domain check is identifier-name heuristic: static protocol parameter `tag` is treated as per-session domain binding even though shared across sessions. Renaming `tag` to `dom` flips verdict from NO ATTACK to E_PROTO_CONCURRENT_ROS.
- **Repro (`ros_tagparam.oven` vs `ros_domparam.oven`):** identical `@max_concurrency(64)` 3-move linear Schnorr protocols with `c = H(tag, R, pk, msg) + b` vs `H(dom, R, pk, msg) + b`; only parameter name differs; both omit any session id.
```sh
oven attack --pillar ros --format plain ros_tagparam.oven # EXIT 0 NO ATTACK
oven attack --pillar ros --format plain ros_domparam.oven # EXIT 5 E_PROTO_CONCURRENT_ROS
```
- **Observed:** `ros_tagparam` exit `0`, `ok:true`, `plugin_audit.findings:[]`; `ros_domparam` exit `5`, finding `E_PROTO_CONCURRENT_ROS` target `BlindSchnorrTagParam`.
- **Ground truth:** Static `tag` parameter is not unique per session; both protocols have same linear Schnorr response/ROS vulnerability; verdict must not depend on identifier spelling. Both should flag ROS.
- **Expected:** Determine session binding from actual per-session dataflow/semantic uniqueness (session ID/round/transcript value); not names. Same semantics => same verdict; both flag.
- **Fix:** Remove name-based heuristic; track whether hash argument is derived from unique per-session state (e.g., session counter/fresh party nonce bound per session) and distinguish constant/public params; add name-permutation invariance tests.

---

### `EXT-GW5-203` — Critical — `VDF.verify` omits modulus/generator validation; accepts forged proofs for prime moduli and zero generator

- **Category:** 1 (False verification / accepted forged proof) · **Phase:** `glass-box`
- **Previously documented internally:** DEEP-EVAL-03 (VDF `(0,0)`/invalid modulus forgery); still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2119-2135` (`vdf_verify` checks only N>=3/range/Wesolowski equation), dispatch `:3133-3149`
- **Root cause:** VDF verifier never validates N is odd composite RSA modulus (with unknown factorization) nor that g/y/pi are nonzero/coprime valid group elements. For prime N, group order N-1 known, so proof computable polynomially without sequential squaring; `g=0,y=0,pi=1` also verifies. Accepts forged proofs.
- **Repro (`vdf_prime.oven` / `vdf0.oven`):**
```oven
import std.adv.VDF
fn f() -> Bool:
  return VDF.verify(2, 81, 14, 1000, 101)
// vdf0: return VDF.verify(0, 0, 1, 1, 15)
```
```sh
oven check --format json vdf_prime.oven    # EXIT 0 Ok
oven eval vdf_prime.oven 'f()' --format plain # true
oven eval vdf0.oven 'f()' --format plain      # true
```
- **Observed:** check exit0; both evaluations print `true` exit0. Ground truth: N=101 prime -> group order 100 known; y=2^(2^1000 mod100)=81, l=H_prime(2,81,1000), pi=2^floor(2^1000/l)=14 computed polynomially, forged proof accepted. `g=0,y=0,pi=1` degenerate zero generator accepted.
- **Expected:** Reject invalid VDF modulus (prime/even/too small, unverified composite) and invalid group elements (zero/non-coprime/non-unit y/pi/g); valid VDF proof requires RSA modulus with hidden factorization and group membership checks.
- **Fix:** In `vdf_verify`, validate N odd composite with sufficient size/probable-prime/factorization unknown checks per VDF spec; require gcd(g,N)=gcd(y,N)=gcd(pi,N)=1, nonzero, and g in group; reject degenerate/prime moduli; add forged prime/zero-key tests.

---

### `EXT-GW5-204` — High — Unqualified nullary enum patterns become catch-all bindings in evaluator while checker treats them as variants

- **Category:** 6 (Evaluator semantics mismatch) / core language correctness · **Phase:** `glass-box`
- **Previously documented internally:** R2-CMP-01 (unqualified enum catch-all runtime pattern); still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs` (`match_pattern`/`Pattern::Ident`), `vm.rs` fallback; `compiler/crates/proofoven-ir/src/typecheck.rs` (`check_match_exhaustiveness` treats same `Pattern::Ident` as specific variant)
- **Root cause:** Static exhaustiveness checker treats `Pattern::Ident(name)` as enum variant when `name` is declared variant; runtime `match_pattern` only compares variant if a top-level variable of that name happens to hold one, otherwise binds `name` and matches every value. First arm `Ok` shadow-matches all enum values. Also affects exhaustiveness claim while earlier arms shadow later.
- **Repro (`enum_verify.oven`):**
```oven
level L1
enum Result:
  Ok
  Fail
fn accepts(r: Result) -> Bool:
  match r:
    Ok => true
    Fail => false
```
```sh
oven check --format json enum_verify.oven # EXIT 0 Ok
oven eval enum_verify.oven 'accepts(Result.Fail)' --format json # value "true"
```
- **Observed:** check exit `0` `ok:true`; eval exit `0`, `value:"true"`, `type:"Bool"`; expected `false`.
- **Ground truth:** `Result.Fail` must match `Fail` arm and return `false`; `Ok` arm must match only `Ok`. Returning true for Fail is wrong runtime semantics and can make verification predicates falsely true.
- **Expected:** Runtime/typechecker agree: enum variant identifier patterns match only corresponding variant; unbound identifiers as catch-all binding must be unambiguous (qualified variant/binding syntax); earlier arms must not swallow later variants.
- **Fix:** Resolve variant patterns via enum/type context in lowering/AST (e.g., mark Pattern::Variant), compare tagged enum variant at runtime in eval/VM, and align exhaustiveness/typechecker; add runtime tests for every enum variant/pattern order.

---

### `EXT-GW5-205` — High — Adequacy assumption matching ignores all assumption arguments (`DDH(G)` matches `DDH(H)`; `RSA(1024)` vs `RSA(3072)`)

- **Category:** 4 (Invalid adequacy guard acceptance) · **Phase:** `glass-box`
- **Previously documented internally:** AUD-IR-02 (Gate 4 `assump_matches` strips assumption args); still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `compiler/crates/proofoven-ir/src/adequacy.rs` (`assump_matches`, `assump_head` compare only base name before `(` or last dotted segment; no parameter/group comparison)
- **Root cause:** `assump_matches`/`assump_head` strip arguments and compare head names only. `assuming DDH(G)` satisfies adequacy for a proof reducing to `DDH(H)` (and similarly different RSA sizes/groups), suppressing `E_ADEQ_UNDECLARED_ASSUMPTION`/`W_UNUSED_ASSUMPTION`. Later `bake` catches via prover but `check` adequacy gate falsely accepts.
- **Repro (`assump.oven`):**
```oven
level L2
game Real: x <-$ Z_q; return x
game Ideal: y <-$ Z_q; return y
reduction R_H(ch) for DDH(H): return ch
theorem mismatch_args
  assuming DDH(G)
  claim: Real ~=_c Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(H) using R_H | loss: Adv(DDH(H))
```
```sh
oven check --format json assump.oven       # EXIT 0 Ok diagnostics []
oven check --format json assump_ctl.oven   # CDH(G) head mismatch: EXIT 3 E_ADEQ_UNDECLARED_ASSUMPTION
```
- **Observed:** `assump` exit `0`, `ok:true`, status Ok, no diagnostics; changing only head to CDH control exits `3` with `E_ADEQ_UNDECLARED_ASSUMPTION` + `W_UNUSED_ASSUMPTION`. `bake assump.oven` later exits5 Burnt (`E_PROVER_UNSAT_OBLIGATION`/`E_LEAN_BOUND_MISMATCH`).
- **Ground truth:** Assumption identity includes full parameter/group arguments: `DDH(G)` ≠ `DDH(H)`; `assuming` declaration does not cover reduction to other group argument. Adequacy gate must reject mismatch.
- **Expected:** Compare full normalized assumption expressions (head + arguments + module qualification); `check` should emit `E_ADEQ_UNDECLARED_ASSUMPTION` (and warn unused) when args differ.
- **Fix:** Canonicalize assumption AST terms (name + arg expressions/groups) and compare structurally; distinguish different parameter values/modules; add tests DDH(G)/DDH(H), RSA(bits) size mismatch, nested assumptions.

---

### `EXT-GW5-206` — High — Gate 7 reactive-state adequacy unsound: ordinary locals count as persistent state; else/loop taint dropped

- **Category:** 4 (Invalid adequacy guard acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/adequacy.rs` (`protocol_has_persistent_locals`, `stmts_have_persistent_binding`, `scan_handler_stmts`, `reactive_state_slots`)
- **Root cause:** `protocol_has_persistent_locals` returns true for any `Assign`/`Sample`/`Recv` anywhere in protocol body, including round-local temporaries, so any protocol assigning/sampling a local satisfies `protocol_stateful` and bypasses `E_ADEQ_STATE_MISMATCH`. `scan_handler_stmts` propagates only `then_taint`, discards `else_taint` and inner loop taints, so reactive state reads in else branches are not recognized.
- **Repro A (`state_local.oven`):** functionality `F` with persistent `state: last=0`; protocol `P realizes F` has two rounds and a local `k <-$ Bits(128)` (no persistent protocol state). `oven check --format json state_local.oven` exit `0` Ok diagnostics `[]`.
- **Repro B (`state_else.oven`):** F handler reads `last` only in `else` branch (`if c: v=0 else: v=last; deliver(B,Res(v))`). `check state_else.oven` exit `0` Ok diagnostics `[]`.
- **Control (`state_then.oven`):** same read in `then` branch -> exit `3` `E_ADEQ_STATE_MISMATCH` (`reactive state slot [last], no persistent state`).
- **Observed:** local/else variants both `check` exit `0`, `ok:true`; then control exit `3`; local/else bake also fail for unrelated/prover reasons (Burnt/Underbaked) rather than gate diagnostic, confirming gate bypass.
- **Ground truth:** A round-local temporary/sample is not persistent protocol state; functionality persistent `last` must be matched by storage in protocol. Reading reactive state in `else` must be detected just like `then`; both should trigger `E_ADEQ_STATE_MISMATCH`.
- **Expected:** Distinguish actual persistent protocol state/state map/shared variables from local bindings; merge taints from all branches and loop bodies; reject local-only protocol when realizing stateful functionality, and reject state read hidden in else/loop.
- **Fix:** Only mark protocol stateful from declared persistent `state:`/protocol state variables/module fields (not ordinary locals); perform union taint merge over then+else and loop bodies in `scan_handler_stmts`; add stateful gate tests for locals and branch placement.

---

### `EXT-GW5-207` — Medium — Nested lvalue assignments (`a[0][1]=7`, `a[i].field=v`) rejected via synthetic `a[]` identifiers

- **Category:** 4 (Expressibility/core language correctness) · **Phase:** `glass-box`
- **Previously documented internally:** AUD-EVL-28 / deepseek:AUD-SYN-01 (nested lvalue synthetic `a[]` paths); still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `compiler/crates/proofoven-syntax/src/parser.rs` (`expr_to_pattern`, `expr_base_name`), `compiler/crates/proofoven-ir/src/typecheck.rs` (`check_names_in_assign_target`), `compiler/crates/proofoven-eval/src/eval.rs` (`extract_nested_lhs_path`, `bind_pattern_assign`)
- **Root cause:** Parser lowers nested lvalues to `Pattern::Index`/`Pattern::Field` with synthetic base strings like `a[]`/`a.b` instead of structured path. Static name checker treats pseudo-name as identifier; evaluator only reconstructs nested path for compound-assignment Binary RHS. Normal nested assignments valid per parser's `is_valid_assign_target` fail as undefined identifiers at check/eval.
- **Repro (`nested_check.oven`):**
```oven
level L1
fn f(a: List) -> List:
  a[0][1] = 7
  return a
```
```sh
oven check --format plain nested_check.oven  # EXIT 1 E_NAME_UNDEFINED 'a[]'
```
- **Observed:** exit `1`, `E_NAME_UNDEFINED` (`undefined identifier 'a[]' (did you mean 'a'?)`) at line3; equivalent failure for `a[0].v=x`, map nested fields, compound assignments.
- **Ground truth:** `a[0][1] = 7` is valid nested lvalue expression on List/Map according to grammar and semantics; should mutate element and return updated `a`, not error about `a[]`.
- **Expected:** Parse/typecheck/evaluate nested lvalue paths structurally; base resolves to `a`, nested indices/fields assign correctly; no synthetic identifier names.
- **Fix:** Store structured lvalue path (`base ident` + list of Index/Field accesses) in AST/pattern; name-check base identifier and evaluate nested updates via shared path extraction; add nested list/map/struct assignment tests.

---

### `EXT-GW5-208` — Medium — Qualified enum constructor patterns with payloads (`E.A(x,y)`) unparseable

- **Category:** 4 (Expressibility/core language correctness) · **Phase:** `glass-box`
- **Previously documented internally:** R2-CMP-01 (parse_pattern rejects qualified payload constructor `Enum.Variant(x)`); still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `compiler/crates/proofoven-syntax/src/parser.rs` (`parse_pattern`: checks `(` before `.`; `.` consumes one field then fails to accept following argument list)
- **Root cause:** In `parse_pattern`, after identifier parser checks for `(` before handling `.`. For `E.A(x, y)`, sees `.`, consumes a single field name A, and never accepts following argument list. Payload constructors only parse unqualified, while nullary variants use qualified `E.A`; AST already has `Pattern::Constructor{name,args}` for unqualified form.
- **Repro (`enum_ctor_pat.oven`):**
```oven
level L1
enum E:
  A(Int, Int)
fn unpack(e: E) -> Int:
  match e:
    E.A(x, y) => x + y
```
```sh
oven check --format plain enum_ctor_pat.oven # EXIT 1 parse error
```
- **Observed:** exit `1`, `E_SYN_UNEXPECTED_TOKEN`: `expected ':' or '{', found '('` at `E.A(x, y)`. Repo audit fixtures `tests/audit/audit-3/t8.oven`, `t31.oven` similarly fail to parse.
- **Ground truth:** Qualified variant constructor with payload is normal enum pattern spelling; must parse to constructor pattern `E.A` with args `(x,y)` just like unqualified `A(x,y)`/qualified nullary `E.A`.
- **Expected:** `parse_pattern` accepts optional dotted qualifier before constructor name and optional argument list `(patterns...)`; `E.A(x,y)` works and typechecks/matches payload.
- **Fix:** Parse qualified path first (`ident (. ident)*`), then optional `(pattern args)`; build Pattern::Constructor with qualified name/args; add parser tests for qualified nullary/payload constructors and match runtime.

---

### `EXT-GW5-209` — High — Merkle root duplicates last node at odd levels, breaking binding/second-preimage (`[a,b,c]` root == `[a,b,c,c]`)

- **Category:** 4 / cryptographic correctness (Merkle commitment binding) · **Phase:** `glass-box`
- **Previously documented internally:** R2-STD-06 (merkle_root Bitcoin CVE-2012-2459 duplicate-last collision); still reproduces on `1c52b08` (not claimed fixed).
- **Files:** `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:388-419` (`merkle_root_eval`, line408 duplicates last node at every odd level), mirror `proofoven-eval/src/gpu_kernels.rs:2095-2135` (`merkle_root_blake3` same duplicate-last), dispatch `stdlib/self_hosted.rs:638`
- **Root cause:** Merkle implementation handles odd width by duplicating last node as sibling (`level.push(last)`) instead of promoting unpaired node with domain-separated odd-node/leaf-count commitment. Distinct leaf sequences with/without duplicated last leaf produce identical root, violating collision/second-preimage binding of Merkle commitment.
- **Repro (`merkle.oven`):**
```oven
level L1
fn r3() -> Bytes:
  return merkle_root(["a", "b", "c"])
fn r4() -> Bytes:
  return merkle_root(["a", "b", "c", "c"])
```
```sh
oven eval merkle.oven 'r3()' --format plain
# 0xed8605ebfe26aa2297121509414d14cbc7b84ddfdcc4e5f4263112a639f064fb (exit0)
oven eval merkle.oven 'r4()' --format plain
# same root (exit0)
oven eval merkle.oven 'r3() == r4()' --format plain  # true exit0
```
- **Observed:** `[a,b,c]` and `[a,b,c,c]` yield identical `0xed8605eb...64fb`, equality true, both exit0.
- **Ground truth:** A Merkle commitment must bind the sequence/leaf set; different leaf multisets/sequences must have distinct roots (except negligible hash collision). Duplicating odd last leaf makes `[a,b,c]` and `[a,b,c,c]` collide exactly, so a root/opening for one is valid for the other and second-preimage binding fails. Also apply to every odd level.
- **Expected:** Roots differ for the two sequences; canonical domain-separated tree/leaf-count or promote-unpaired-node rule; `.oven` and Rust GPU implementations bit-for-bit consistent.
- **Fix:** Replace duplicate-last padding with domain-separated odd-node promotion or include leaf count/level tags in internal hashing; ensure leaf/internal/odd-node prefixes; mirror in Rust `gpu_kernels.rs`; add collision/opening binding tests.

---

### `EXT-GW5-210` — Critical — Sample-commutation/canonicalization ignores dependencies inside opaque `$zq$sym$` distribution tokens → false `PROOFED` equivalence at loss 0

- **Category:** 1 (False PROOFED / unsound game canonicalization) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/game_lower.rs:4633-4705` (`normalize_canon_dist` encodes parameterized distributions as opaque `$zq$sym$<ident>`/`$bits$sym$<ident>`), `:4849-4917` (`float_independent_samples_outward` only body first-use), `:4978-5009` (`canonicalize_independent_sample_order`), `:5009-5130` (`canonical_binder_pair`/`canonical_binders_rec` alpha-renumber binder without rewriting references in dist token); mirrors `proofoven-rewrite/src/{rules,engine}.rs` (`subtree_free_vars`/`free_vars` see token atom only)
- **Root cause:** Parameterized sample distribution expressions are stored as opaque atoms with embedded variable names. Sample-dependence/commutation analysis looks only at body use, not free variables inside `dist`, and alpha-renaming does not rewrite variables referenced in dist tokens. Dependent samples are treated as independent/commutable; after renumbering, a distribution depending on a local sample can collide with one referencing a game parameter, making semantically different games canonically identical and yielding zero-step/loss `PROOFED`.
- **Repro (`dep_sample4.oven`):**
```oven
level L3
game G1:
  a <-$ Z(17)
  b <-$ Z(a)
  return b
game G2(_v0: Z(17)):
  b <-$ Z(_v0)
  a <-$ Z(17)
  return b
theorem dep_sample_false
  claim: G1 === G2
  bound: 0
proof:
  G1 ~> G2 by canonicalize | loss: 0
```
```sh
oven bake --no-lean --format plain dep_sample4.oven # EXIT 0 PROOFED
oven bake --no-lean --format json dep_sample3.oven  # identical-game control: EXIT 0 Proofed
oven bake --no-lean --format json dep_sample2.oven  # non-alpha-colliding control: EXIT 5 Burnt
```
- **Observed:** `dep_sample4` exit `0`, `== ProofOven Bake [◌ PROOFED] ==`, `✓ verified G1 ~> G2 by canonicalize | loss: 0`, Stage4 `Rust-Checked (proofoven-certcheck) — verified 1 certificate(s)`, `Status: NO ATTACK FOUND WITHIN MODEL`. Identical-game control exit0 Proofed; non-colliding dependent sample control exit `5` `Burnt` `E_PROVER_REWRITE_FAIL`.
- **Ground truth:** `G1`: `a` uniform Z(17), then `b` uniform Z(a) (if a=0 empty/edge; otherwise depends on a). `G2(_v0)`: for `_v0=1`, `b` fixed 0 then independent `a`; distributions differ with parameter `_v0` vs local `a`. They are not identical zero-loss equivalent games; ordering/renaming swapped a parameter dependency with local sample.
- **Expected:** Commutation/alpha-renaming/canonicalization must account for free variables in distribution; dependent samples cannot be reordered; parenthesized dist variable references must be renamed with binder; fail closed on unresolved non-constant distributions.
- **Fix:** Represent distribution AST symbolically rather than opaque token/parse variables from tokens into dependency analysis; include free vars in `float_independent_samples_outward`/commutation guards and rewrite dist refs during alpha/canonical binder renumbering; mirror in rewrite engine `free_vars`; add dependent-sample canonicalization tests.

---

### `EXT-GW5-211` — High — Call-site `using` overrides silently ignored for direct user-function and closure calls

- **Category:** 6 (Evaluator semantics/capability override) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs:4916-4943` (`invoke_value`: `Value::Closure`/`BuiltinFn("fn:")` return before applying `using_vals`), `:5021-5030` (`using_vals` pushed only in generic builtin fallback)
- **Root cause:** `using_vals` is consulted only for generic builtin path; calls through closure or user fn discard override map. `eval_call` refuses fast-path for non-empty using_vals but `invoke_value` drops them, so `h(using SHA256=fake)(x)`/`((y)=>SHA256(y))(using SHA256=fake)(x)` executes real SHA256 instead of override.
- **Repro (`using_userfn.oven`, `using_closure.oven`):**
```oven
fn fake(x: Bytes) -> Bytes: return Hex("0000...0000")
fn h(x: Bytes) -> Bytes: return SHA256(x)
fn via_h(x: Bytes) -> Bytes: return h(using SHA256 = fake)(x)
fn via_closure(x: Bytes) -> Bytes:
  g = (y) => SHA256(y)
  return g(using SHA256 = fake)(x)
```
```sh
oven check --format json using_userfn.oven    # ok:true diagnostics[]
oven eval using_userfn.oven 'via_h(Hex("01")) == h(Hex("01"))' --format plain # true
oven eval using_userfn.oven 'via_h(Hex("01")) == expected_fake(Hex("01"))' --format plain # false
oven eval using_closure.oven 'via_closure(Hex("01")) == SHA256(Hex("01"))' --format plain # true
```
- **Observed:** checks exit0; `via_h==h` true, `via_h==fake` false; closure equals real SHA256. Overrides ignored for direct user-fn/closure calls.
- **Ground truth:** Call-site `using SHA256=fake` must bind SHA256 inside callee/closure to fake, so `via_h` returns all-zero fake and differs from real SHA256.
- **Expected:** Apply using overrides into function/closure execution environment/using_stack for every call kind (user fn, closure, recursion, higher-order/builtin fallback).
- **Fix:** Push/pop using override frame for all `invoke_value` branches before executing closure/fn body; merge call using_vals with CLI/global overrides in canonical precedence; add user-fn/closure/higher-order override tests.

---

### `EXT-GW5-212` — High — Self-hosted stdlib sessions drop caller `using_stack`/global `using_overrides`

- **Category:** 6 (Evaluator/stdlib override isolation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs:685-694` (`instantiate_session` creates default EvalOptions, copies only fns/root scope), `:744-782` (`invoke_self_hosted_fn` swaps RNG only, not using_stack/using_overrides)
- **Root cause:** Self-hosted modules execute in separate pooled EvalSession with empty using_stack/default CLI overrides. Call-site overrides and `--using` never reach SHA256 calls inside self-hosted HMAC_SHA256 etc.
- **Repro (`using_selfhosted.oven`):**
```oven
fn fake(x: Bytes) -> Bytes: return Hex("0000...0000")
fn normal(k: Bytes, m: Bytes) -> Bytes: return HMAC_SHA256(k, m)
fn direct(k: Bytes, m: Bytes) -> Bytes: return HMAC_SHA256(using SHA256 = fake)(k, m)
fn via_map(xs: List) -> List: return map(using SHA256 = fake)(xs, (x) => SHA256(x))
```
```sh
oven eval using_selfhosted.oven 'normal(Hex("00"),Hex("01")).to_hex' --format plain # 3d7afb...
oven eval using_selfhosted.oven 'direct(Hex("00"),Hex("01")).to_hex' --format plain # same 3d7afb...
oven eval using_selfhosted.oven 'direct(Hex("00"),Hex("01")) == normal(Hex("00"),Hex("01"))' --format plain # true
oven eval using_selfhosted.oven 'via_map([Hex("01")])[0] == fake(Hex("01"))' --format plain # true (map/path honors override)
```
- **Observed:** `direct` HMAC using SHA256=fake equals normal HMAC (real SHA256), both hash `3d7afb...`; callback map path honors override (`true`). Overrides fail only when entering self-hosted module code.
- **Ground truth:** Overridden SHA256 inside HMAC_SHA256 should replace SHA256, changing HMAC output; call-site/global using must propagate into self-hosted module execution.
- **Expected:** Per-invocation self-hosted session must inherit caller using_stack/using_overrides/RNG/options (or use caller context), so overrides apply inside stdlib implementations.
- **Fix:** Pass caller's EvalOptions/using_stack/using_overrides into pooled self-hosted session invocation (save/restore around call), share override resolution; add HMAC/self-hosted override parity test with map path.

---

### `EXT-GW5-213` — Medium — One-sided `if`/loop branch bindings are inserted into outer type environment

- **Category:** 4 (Typechecker scope/soundness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:11311-11337` (`merge_branch_envs`: `(Some(t), None)` inserts t into base when absent), `:11339-11354` (`merge_single_branch_env`: inserts branch-only key), called at `:11133,11166,11179,11200`
- **Root cause:** Environment join treats variables defined only on one branch/loop as unconditionally bound in outer scope. Static checker accepts reads of variables nonexistent on untaken path and allows branch assignment to change outer variable type to Any.
- **Repro (`if_scope.oven`, `if_scope2.oven`):**
```oven
fn f(c: Bool) -> Int:
  if c: x = 1
  return x
fn g() -> Int:
  for i in 0..0: y = 2
  return y
const x = "global"
fn h_global(c: Bool) -> Str:
  if c: x = 1
  return x
```
```sh
oven check --format json if_scope.oven   # exit0 ok:true diagnostics[]
oven eval if_scope.oven 'f(false)' --format json # error undefined identifier: x exit1
oven check --format json if_scope2.oven  # exit0 ok:true
oven eval if_scope2.oven 'f(true)' --format json  # type Int value 1
oven eval if_scope2.oven 'f(false)' --format json # type Str value "\"global\""
```
- **Observed:** `check` accepts both; runtime `f(false)` undefined `x`; `if_scope2` `h_global` returns Int on true branch, Str global on false branch despite declared `-> Str`.
- **Ground truth:** Variables assigned only conditionally are not definitely bound after branch (`f(false)` undefined); outer binding type cannot become Int/Str Any depending branch under `-> Str`. Checker must reject/type error.
- **Expected:** Definite-assignment/join rules: variables only in one branch not bound outer; branch mutation of outer var requires compatible join type; loop-zero/conditional definitions not outer; report E_NAME_UNDEFINED/E_TYPE_MISMATCH.
- **Fix:** Fix merge_branch_envs/merge_single_branch_env to intersect definitely-bound vars and join types conservatively; don't insert (Some,None) keys; if variable preexists with type, join types (may Any) and validate returns; add scope/type tests.

---

### `EXT-GW5-214` — Medium — `match` arm scoping depends on whether pattern binds variables, leaking/suppressing arm-local assignments

- **Category:** 4 (Evaluator scoping inconsistency) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs:3475-3487` (`eval_stmt_match`: returns eval_block_cf directly when `bindings.is_empty()`, else pushes/pops scope)
- **Root cause:** Wildcard/literal arms execute in caller scope, so new arm-local assignments leak out; binding arms push temp scope, so arm-local assignments vanish after arm. Static checker accepts both.
- **Repro (`match_scope.oven`):**
```oven
fn with_binding(x: Int) -> Int:
  match x:
    y: z = 7
  return z
fn with_wildcard(x: Int) -> Int:
  match x:
    _: z = 7
  return z
```
```sh
oven check --format json match_scope.oven # exit0 ok:true
oven eval match_scope.oven 'with_wildcard(1)' --format json # value 7 exit0
oven eval match_scope.oven 'with_binding(1)' --format json # error undefined identifier: z exit1
```
- **Observed:** wildcard arm assignment `z` survives return z (7); binding arm same assignment disappears/undefined. Both check accepted.
- **Ground truth:** Arm-local variables should have consistent block scope: either both vanish after arm or explicit outer assignment semantics; behavior cannot depend on pattern form. As written both functions should behave same (likely undefined z unless z outer declared).
- **Expected:** Always create arm scope for match bodies (push/pop regardless of bindings), and static checker scope rules match; add tests wildcard/literal/binding arms.
- **Fix:** In `eval_stmt_match`, always push edge/block scope for arm execution and pop after, even when bindings empty; or declare outer variable explicitly if assignment intended; align typechecker definite scoping; add parity tests.

---

### `EXT-GW5-215` — Medium — Unknown type names validated only for `type` aliases, not `struct` fields/`enum` payloads/`fn` signatures

- **Category:** 4 (Typechecker declaration validation gap) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/typecheck.rs:14073-14089` (`check_decl_well_formedness_in_scope` calls check_type_expr_known only for TopDecl::TypeAlias), helper `:13915-13989` has no callers for Fn params/returns, Struct fields, Enum payloads
- **Root cause:** Declaration well-formedness pass omits `TopDecl::Fn`, `TopDecl::Struct`, `TopDecl::Enum` from unknown-type validation. Invalid type names silently accepted as if declared.
- **Repro (`unknown_type.oven`, `enum_unknown.oven`, control `type_alias_unknown.oven`):**
```oven
struct S:
  a: Bogus
fn f(x: Bogus) -> Bogus:
  return x
fn g() -> Int:
  return 1
```
```oven
enum E:
  A(Bogus)
```
```sh
oven check --format json unknown_type.oven # exit0 ok:true diagnostics[]
oven eval unknown_type.oven 'f(7)' --format json # ok true type Int value 7
oven check --format json enum_unknown.oven # exit0 ok:true
oven check --format json type_alias_unknown.oven # exit1 E_NAME_UNDEFINED Bogus
```
- **Observed:** struct field/fn param/return/enum payload using unknown `Bogus` check exit0 ok; `f(7)` eval succeeds; type alias control rejects `Bogus`.
- **Ground truth:** Unknown type names in any declaration are invalid; `Bogus` not declared. Must emit E_NAME_UNDEFINED for fn/struct/enum just like type alias.
- **Expected:** Run `check_type_expr_known` over all type expression sites in Fn params/return, Struct fields, Enum payloads, Scheme methods, etc.; reject unknown types.
- **Fix:** Extend declaration well-formedness pass to every TopDecl with TypeExpr (Fn, Struct, Enum, Scheme/Algebra/Protocol/etc); reuse `check_type_expr_known`; add negative tests for unknown types in each declaration kind.

---

### `EXT-GW5-216` — Critical — IPA verifier ignores proof `inner_product`; tampered inner product accepted as verified (known internal R2-STD-05 still reproduces)

- **Category:** 1 (False verification / accepted forged IPA proof) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:5153-5251` (`sigma_verify_ipa`), `:7388-7399` dispatch, `stdlib/self_hosted.rs:2932-2959` wrapper; `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:256` producer emits inner_product, `:258-358` verify_ipa
- **Root cause:** `prove_ipa` emits `{"inner_product": a·b mod l, ...}` in proof map, but neither Rust `sigma_verify_ipa` nor Layer-1 `verify_ipa` reads/checks `proof["inner_product"]`; verification only checks n/commitment/L/R/a_final/b_final/folding equation. Any claimed inner product passes.
- **Previously documented internally:** `specs/17-verified-reliability/exploration/r2_advanced_stdlib_kats.md` R2-STD-05; still reproduces on `1c52b08` (not fixed). Retained as external repro of unfixed core verification bug.
- **Repro (`ipa_tamper.oven`):**
```oven
level L1
fn check_tamper() -> Bool:
  a = [1, 2, 3, 4]
  b = [5, 6, 7, 8]
  pi = SigmaBullets.prove_ipa(a, b)
  bad = pi
  bad["inner_product"] = 999999
  return SigmaBullets.verify_ipa(bad)
```
```sh
oven eval --format plain ipa_tamper.oven 'check_tamper()' # true exit0
```
- **Observed:** `true`, exit `0`; no rejection.
- **Ground truth:** Inner product for `[1,2,3,4]·[5,6,7,8]` is `70`; tampered `999999` does not match commitment. Verifier must reject tampered proof field (`false`).
- **Expected:** Bind `inner_product` (and commitment) into transcript/verification equation; reject inconsistent/tampered value and out-of-range scalars.
- **Fix:** Commit separately to vector commitment C_ab and claimed inner product c, reconstruct P=C_ab+c·U and validate folding/Fiat–Shamir; compare proof inner_product within range; mirror Layer-1/Rust; add tamper tests.

---

### `EXT-GW5-217` — Critical — `symbolic_msr`/`trace_equiv` reverse `Sign(sk,msg)` arguments: signed secret `Verified`; signing key falsely leaked

- **Category:** 1 (False Verified and false attack due translation/term argument reversal) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs:83-85` (`Term::sign(msg,sk)` stores Sign(msg,sk)), `:4653-4655` surface `sign(sk,msg)` lowered as `Term::sign(lowered[0],lowered[1])` -> msg=sk, sk=msg; `:2087-2091` intruder extracts first slot as signed message; `trace_equiv.rs:113-117,4000-4001` same reversed `BiTerm::sign(msg,sk)`. Surface convention `sign(sk,msg)` per `ir_model.rs:1494-1508`, BLS/schemes.
- **Root cause:** Constructor parameter order `(msg,sk)` vs surface order `(sk,msg)` swapped at lowering; signing key placed in signed-message slot and actual message in key slot. Intruder signature rule reveals first slot => both false negative (hides leaked signed message) and false positive (attacks signing key).
- **Repro A (`sign_secret.oven`):**
```oven
level L1
protocol SignedSecret
  threat active adversary (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      s = Sign(0, secret)
    Alice -> Bob: s
```
```sh
oven attack --engine native --format json sign_secret.oven
# exit0; native overall_verdict {"Verified":{"max_depth_reached":1,"states_explored":2}}
# property_results [["Secrecy(Secret)",{"Verified":...}]]
```
- **Observed A:** exit `0`, native `Verified` on Secrecy(Secret) even though signed plaintext `secret` is publicly recoverable from signature.
- **Repro B (`sign_t.oven`):** `sk_a <-$ Z_q; msg <-$ Z_q; s=Sign(sk_a,msg); Alice->Bob:(s,msg)`. `oven attack --engine native --format json sign_t.oven` exit `0`; native overall `AttackFound` on `Secrecy(Secret)` with witness `Fresh("Alice_r1_s1_sk_a",0)` and `Out(Pair(Sign(Fresh(sk_a),Fresh(msg)),Fresh(msg)))`—attacker extracts `sk_a` from first Sign slot.
- **Observed B:** false attack on signing key `sk_a`; ground truth signature reveals public message `msg`, not `sk_a` (must remain secret).
- **Ground truth:** Lower `Sign(sk,msg)` to `Term::sign(msg,sk)` (swap arguments or fix constructor convention consistently across msr/trace_equiv/rewrite/Lemma rules); then `SignedSecret` sign(0,secret) reveals secret -> AttackFound, and `SignedMsg` sign(sk,msg) only reveals msg -> no sk_a attack.
- **Expected:** Correct semantics in symbolic_msr and trace_equiv: intruder reveals message slot, not key; align with ir_model/BLS/signature rules and replay.
- **Fix:** Fix argument order at `symbolic_msr.rs:4653` and `trace_equiv.rs:4000` (pass lowered[1] as msg, lowered[0] as sk) or change Term::sign/BiTerm::sign API to explicit named slots and Hamiltonian check; add sign secrecy/leak tests for both engines.

---

### `EXT-GW5-218` — Critical — Schnorr `SigmaBullets`/`ZKP` verifier never checks statement-witness relation; arbitrary statements forgeable (known internal DEEP-EVAL-02 still reproduces)

- **Category:** 1 (False verification / arbitrary statement forgery) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:4547-4596` (`build_zkp_proof`), `:4674-4757` (`verify_zkp_proof`), `stdlib/self_hosted.rs:2846-2901`, `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:74-100` (`SigmaBullets.prove`), `:102-171` (`SigmaBullets.verify`)
- **Root cause:** `prove(tag,stmt,wit)` hashes `(tag,stmt,wit)` to `w`, sets `Y=w·G`, generates Schnorr proof of knowledge of freshly chosen `w` for prover-generated `Y`; verify checks only proof's own `public_key`, Fiat–Shamir challenge, `zG=R+cY`, stmt_hash; never checks relation between `Y`/witness and public statement `stmt` (or caller expected key/commitment). Prover can choose any witness and forge proof for any statement.
- **Previously documented internally:** `specs/17-verified-reliability/exploration/deep_eval_stdlib.md` DEEP-EVAL-02; still reproduces on `1c52b08` (not fixed).
- **Repro (`zkp_soundness.oven`):** `attacker_forge_any_statement(stmt)`: `pi = SigmaBullets.prove("demo/preimage", stmt, "attacker-chosen-witness"); return SigmaBullets.verify("demo/preimage", stmt, pi)`.
```sh
oven eval --format json zkp_soundness.oven \
 'attacker_forge_any_statement(SHA256(Hex("deadbeef")))'
```
- **Observed:** exit `0`, `"ok":true`, `"type":"Bool"`, `"value":"true"`; attacker with only public commitment `stmt` can produce verifying proof for arbitrary statement.
- **Ground truth:** A Sigma proof claiming knowledge of preimage/relation of public statement must not verify without witness or when prover embeds its own unrelated public key; honest control with correct preimage true, attacker without witness must fail/false.
- **Expected:** Bind proof to explicit statement algebra (e.g., Y=w·G relation with statement commitment or caller public key), verify relation in prove/verify; reject unstructured/string statements or attacker-supplied public_key; no arbitrary statement proof.
- **Fix:** Redesign ZKP API to take explicit relation/public key or commitment and verify `wit·G == stmt`/hash relation; do not trust proof-embedded public_key; reject unsupported string stmt with error; mirror Layer-0/Layer-1.

---

### `EXT-GW5-219` — High — `Rabin.invert` returns non-root for non-residue inputs (known internal DEEP-EVAL-08 still reproduces)

- **Category:** 4 (Cryptographic primitive domain validation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/stdlib/rabin_gm_paillier.oven:64-71` (`Rabin.invert`), `stdlib/self_hosted.rs:1652-1683` wrapper
- **Root cause:** `Rabin.invert(p,q,y)` computes `rp=y^((p+1)/4) mod p`, `rq=y^((q+1)/4) mod q`, CRT-combines without checking y is quadratic residue mod p/q or verifying `r^2 == y mod p*q`. For non-residue, exponents square to `-y` at nonresidue prime, producing value that is not square root.
- **Previously documented internally:** `DEEP-EVAL-08` / R2-STD-10 family; still reproduces on `1c52b08` (not fixed).
- **Repro (`rabin_bad.oven`):**
```oven
level L1
fn check(p: Int, q: Int, y: Int):
  n = p * q
  r = Rabin.invert(p, q, y)
  return (r, (r * r) % n, y, (r * r) % n == y)
```
```sh
oven eval --format json rabin_bad.oven 'check(7, 11, 2)'
```
- **Observed:** exit `0`, `"ok":true`, `"type":"Tuple"`, `"value":"(74, 9, 2, false)"`: returned r=74, r² mod77=9 ≠ y=2.
- **Ground truth:** p=7,q=11 Blum primes; y=2 non-residue mod11 (squares mod11 {1,3,4,5,9}), so no square root mod77 exists. Must fail closed/error, not silently return non-root.
- **Expected:** Validate Y is quadratic residue and result squares to y mod n; reject invalid inputs with explicit error; don't return bogus root.
- **Fix:** Check Legendre symbols/root verification `(rp^2 mod p == y mod p)`, `(rq^2 mod q == y mod q)` and final `r^2 mod n == y`; validate p,q prime/Blum; fail closed on nonresidue/zero/non-coprime.

---

### `EXT-GW5-220` — Critical — V2/V1 `rw_mba_neg_to_not_inc` applied to untyped/generic `Neg` with no BitVec guard → forged dual-certified V2 certificate

- **Category:** 2 (Forged certificate accepted) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:1301` (`canonical_rule_table` encodes `rw_mba_neg_to_not_inc` as un(Neg,x)->bin(BvAdd,un(BvNot,x),c1())), `:752-827` (check_binder_freshness has no arm for rule, fallthrough true); `lean/ProofOven/Kernel/CryptoExpr.lean:1482` same untyped encoding; `Metatheory/RewriteSoundness.lean:1954` theorem only for `BitVec n`; executable `proofoven-rewrite/src/rules.rs:159,1798-1804` has `(bneg ?x)` with `SortGuard::uniform(Sort::BitVec, ["?x"])`; `GameIr.lean:313-328` defaultNatAlgebra (`neg x=x`, `bvNot`, `bvAdd`)
- **Root cause:** Certificate `CryptoExpr` collapses fixed-width bitvector `bneg` into generic overloaded `CryptoUnOp::Neg` shared by modular negation rules; V2/V1 replay validates rule application only by syntactic pattern + binder freshness, with no sort/domain/bitwidth. `rw_mba_neg_to_not_inc` has no sort/freshness guard in certcheck/Lean, so replay accepts `Neg(x) ≡ BvAdd(BvNot(x),1)` for any untyped term even though executable rule is bitvector-only with width guard and RewriteSoundness proves only BitVec n; under defaultNatAlgebra concrete eval `Neg(2)=2` vs `BvAdd(BvNot(2),1)=1`. Same table/executable drift affects sibling MBA/BitVec rules (`rw_mba_not_to_neg_dec` etc).
- **Previously documented internally:** related rule-bijection mismatch `R3-PRV-10` (exploration/r3_rules_prover_audit.md) covering `rw_mba_{neg_to_not_inc,not_to_neg_dec}` bneg vs Neg; still reproduces as accepted forged V2 cert.
- **Repro cert (`forged_neg_v2.json`, generated scratch):** `G0` return `Neg(Nat(2))`; `G1` return `BvAdd(BvNot(Nat(2)), One)`; hop ProgramEquiv ExprRewriteAt stmt0 rule `rw_mba_neg_to_not_inc` forward, loss0/bound0, resealed digest.
```sh
oven verify-cert --format json forged_neg_v2.json # EXIT 0 accepted
oven verify-cert --lean --format plain forged_neg_v2.json # EXIT 0 dual-certified
```
- **Observed:** JSON exit0 `ok:true`, `accepted:true`, `reject_reason:null`, `diagnostic_code:null`, `cert_blake3:95ed976b...82af`, hops_checked1. `--lean` exit0:
```text
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   95ed976b1dcd433d7d14a34d35432e20721e8688277321c0b2e3635b821482af
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=95ed976b1dcd433d
```
- **Ground truth:** Under kernel's own defaultNatAlgebra, G0 evaluates `Neg(2)=2`, G1 evaluates `BvAdd(BvNot(2),1)` with `BvNot(2)=0` => `1`, so G0≠G1; zero-loss equivalence is false. In typed semantics rule is fixed-width BitVec identity, not theorem about generic/ZMod Neg. Certificate must be rejected unless explicit BitVec sort/width guard carried in CryptoExpr and mirrored in Lean.
- **Expected:** Reject forged certificate; encode sort/bitwidth guards in kernel rule table/Lean for MBA/BitVec rules (or separate BvNeg from modular Neg with typed sorts); require executable↔kernel 1-to-1 typed guards.
- **Fix:** Add TCB sort/width type system or rule-specific side conditions to CryptoExpr/Lean matching `SortGuard::uniform(BitVec)` and `MbaExpandGuard`; reject untyped Neg application; audit all BitVec rules for missing sort guards; add regression verify-cert test.

---

### `EXT-GW5-221` — High — Adequacy Gate 3 weak-primitive check ignores `reduction` bodies and helper `fn`s

- **Category:** 4 (Invalid adequacy guard acceptance) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-ir/src/adequacy.rs:519-529` (`gate3_primitives_and_oracles`), `find_extract_in_stmts`/`find_extract_or_ks_in_proof` only walk simulator bodies and theorem/lemma ProofItems; never `TopDecl::Reduction` bodies or `TopDecl::Fn` helpers
- **Root cause:** `E_ADEQ_WEAK_PRIMITIVE` extraction check scans only direct simulator bodies and proof items; a reduction invoked by theorem can call `ZKP.extract` while theorem only requires plain `ZKP.Soundness`; Gate3 accepts. Same for extracts hidden in helper functions.
- **Repro (`adeq_red_extract.oven`):**
```oven
level L2
import std.crypto.ZKP
import std.assump.DDH
algebra G : PrimeOrderGroup(secparam = 128)
game Real: x <-$ Z_q; return x
game Ideal: y <-$ Z_q; return y
reduction R(ch) for DDH(G):
  e = ZKP.extract(ch)
  return ch
theorem t
  requires ZKP.Soundness
  assuming DDH(G)
  claim: Real ~=_c Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using R | loss: Adv(DDH(G))
```
```sh
oven check --format json adeq_red_extract.oven     # EXIT 0 Ok diagnostics[]
oven check --format json adeq_red_extract_ctl.oven # direct extract: EXIT 3 E_ADEQ_WEAK_PRIMITIVE
```
- **Observed:** reduction-extract variant exit `0`, `ok:true`, status Ok, no diagnostics; control with direct `x=ZKP.extract(ch)` in theorem proof exit `3`, `E_ADEQ_WEAK_PRIMITIVE`.
- **Ground truth:** Reduction body is part of relied-upon proof and calls `ZKP.extract`, requiring KnowledgeSoundness not plain Soundness; Gate3 must reject.
- **Expected:** Recursively scan reduction/method bodies and helper fn call graph/simulator cone for extraction/KS primitives; emit `E_ADEQ_WEAK_PRIMITIVE` regardless of where extractor appears.
- **Fix:** Extend Gate3 analysis to all declarations reachable from theorem proofs (reductions, their methods, helper fns, scheme methods, nested expressions), propagating capability requirements; add reduction/helper negative tests.

---

### `EXT-GW5-222` — High — `AdaptorSig.extract` returns arbitrary scalar from invalid signatures/pre-signatures without verification

- **Category:** 4 (Cryptographic primitive domain validation) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2692-2697` (`adaptor_extract` simply returns `s - s_hat mod l`), dispatch `self_hosted.rs:3282-3287`
- **Root cause:** `adaptor_extract` unpacks `s_hat` from pre-signature and `s` from signature, returns difference mod order; never verifies pre-signature/signature or checks `sig.R == pre.R + pre.T` or signer keys/messages/statements. Arbitrary scalar/T yields requested witness extraction.
- **Repro (`adaptor_extract_bad.oven`):**
```oven
level L1
import std.adv.AdaptorSig
fn probe() -> Tuple:
  (sk, pk) = AdaptorSig.keygen()
  (w, T) = AdaptorSig.gen_statement()
  pre = AdaptorSig.pre_sign(sk, T, "m")
  forged = (T, pre["s_hat"] + 42)
  return (AdaptorSig.verify(pk, "m", forged), AdaptorSig.extract(pre, forged), w)
```
```sh
oven eval --format json adaptor_extract_bad.oven 'probe()'
# EXIT0: value "(false, 42, 101256832...)"
```
- **Observed:** `AdaptorSig.verify` false but `extract` returns 42 (arbitrary delta), no error/Unit.
- **Ground truth:** `forged` is not valid adapted signature (verify false), R_adapted != R+T; `extract` must reject invalid signature/pre-signature/mismatched statement rather than return forged scalar as witness.
- **Expected:** Validate pre-signature, adapted signature, keys/statements/R relation before extraction; on failure error/Unit/false.
- **Fix:** In `adaptor_extract` verify pre_signature and adapted signature under signer pk/message/T, check `sig.R == pre.R + pre.T` and scalar ranges, then return `s - s_hat`; reject invalid inputs; mirror Layer-1/Rust; add forged-signature tests.

---

### `EXT-GW5-223` — Medium — VM bytecode direct calls cannot invoke functions with omitted default parameters

- **Category:** 6 (VM vs tree-walker semantics) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/vm.rs:1894-1975` (`compile_call` emits `CallDirect` for any fn_ids), `:2994-3005/~5135` (argc != callee.params bail); `eval.rs:5090-5114` (omitted_defaults only in top-level `exec_user_fn`)
- **Root cause:** Default-argument fallback exists only entering `exec_user_fn` from tree-walker/interpreter. VM-compiled caller emits CallDirect with source argc; VM enforces exact argc == params with no default support, so valid omitted-default call inside compiled fn fails.
- **Repro (`vm_nested_default.oven`):**
```oven
level L1
fn g(x: Int = 7) -> Int: return x
fn h() -> Int: return g() + 1
```
```sh
oven eval --format json vm_nested_default.oven 'h()' # EXIT1 missing argument g expected1 got0
oven eval --format json vm_nested_default.oven 'g()' # EXIT0 value7
```
- **Observed:** top-level `g()` fallback returns7; nested VM `h()` fails `missing required argument(s) in call to 'g': expected 1, got 0`.
- **Ground truth:** Both calls valid; `h()` must return8; VM and tree-walker semantics must agree.
- **Expected:** VM CallDirect bind default parameter expressions for omitted trailing/named args, or disable compiling callers/functions with defaults and fall back; parity test.
- **Fix:** Extend VM call dispatch/bytecode to populate omitted default params from callee declarations (same as exec_user_fn); or compile default-fill instructions at call site; add VM/AST default-param tests.

---

### `EXT-GW5-224` — Medium — Lambda parameter default expressions not captured in closures

- **Category:** 6 (Closure capture semantics) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs:9361-9373` (`collect_lambda_free_vars` scans body only, ignores `params[].default`), `:3996-4016` (`eval_expr_lambda`)
- **Root cause:** Closure capture analysis never visits lambda parameter default expressions. Default referencing enclosing local is evaluated at invocation in frame lacking captured local -> undefined identifier.
- **Repro (`lambda_default_capture.oven`):**
```oven
level L1
fn f(k: Int) -> Int:
  g = (x: Int, y: Int = k) => x + y
  return g(1)
```
```sh
oven check --format json lambda_default_capture.oven # EXIT0 Ok
oven eval --format json lambda_default_capture.oven 'f(5)' # EXIT1 undefined identifier: k
```
- **Observed:** check accepts; eval exits1 `undefined identifier: k`; control with `y: Int = 0` returns1 exit0.
- **Ground truth:** `k` is enclosing local captured by closure; `g(1)` should default y=5 and return6, or checker reject defaults referencing enclosing locals.
- **Expected:** Include param defaults in free-variable capture set so closure captures k; or reject if unsupported.
- **Fix:** In collect_lambda_free_vars traverse each param default expression plus body; capture referenced outer vars; add lambda-default-capture test.

---

### `EXT-GW5-225` — Medium — `let x: T <-$ ...` / `let x: T <- ...` silently discards declared type annotation

- **Category:** 4 (Type annotation ignored) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-syntax/src/parser.rs:6792-6828` (`parse_let_stmt` parses `ty` then constructs Stmt::Sample{pattern,dist}/Stmt::Recv{pattern,source,from_recv} without `ty`; AST variants have no type field)
- **Root cause:** Type annotation parsed and discarded for sampled/received bindings, unlike assignment `let x:T = ...` which retains it; checker infers from dist/source and never validates annotation. Contradictory annotation silently ignored.
- **Repro (`let_sample3.oven`):**
```oven
level L1
fn f() -> Bits(128):
  let x: Bits(8) <-$ Bits(128)
  return x
```
```sh
oven check --format json let_sample3.oven # EXIT0 Ok
oven eval --format json let_sample3.oven 'f()' # EXIT0 type Bytes 16-byte value
```
- **Observed:** check exit0 no diagnostics; eval returns Bytes16 (128-bit) despite declared `Bits(8)`. Control `let x: Bits(8) = 0:128` exits1 `E_TYPE_MISMATCH`.
- **Ground truth:** Declared x type Bits(8) conflicts with Bits(128) distribution; must reject or enforce bounded type, not silently ignore. Same for Recv.
- **Expected:** Preserve type annotation on Sample/Recv AST and typecheck/coerce/validate; contradictory binding reports E_TYPE_MISMATCH.
- **Fix:** Add optional type annotation to Stmt::Sample/Recv or separate typed pattern, retain in parser/lowering, check against inferred/sample domain, fail on mismatch; add tests.

---

### `EXT-GW5-226` — Critical — Non-injective `sanitize_ident` collides `k`→`ov_k` with user `ov_k`, reclassifying leaked nonce as shared key → false `PROVED`

- **Category:** 1 (False PROVED / translation unsoundness) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:359-389` (`sanitize_ident` prefixes reserved keywords with `ov_`), `:660-710` (sanitized shared/session keys/public msgs), `:1217-1240` (`lower_expr` checks shared_keys contains safe)
- **Root cause:** `sanitize_ident` not injective: reserved keyword `k` becomes `ov_k`; literal user identifier `ov_k` remains `ov_k`. `shared_keys` keyed by sanitized name; unbound cross-party identifier `k` recorded as shared key ov_k; locally sampled fresh nonce literally named `ov_k` then collides and lowered as `SymKey("ov_k")` instead of secret Var. Tamarin proves secrecy for model while real protocol sends fresh nonce in clear.
- **Repro (`collide_shared.oven`):**
```oven
level L1
protocol SharedCollide
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      y = k
      ov_k <-$ Bits(128)
    Alice -> Bob: ov_k
    Bob:
      x = k
```
```sh
oven attack --engine tamarin --format json collide_shared.oven # EXIT0 PROVED
oven attack --engine both --format json collide_shared.oven   # EXIT1 MODEL-ILLFORMED ov_k rebound
oven attack --engine tamarin --format json collide_shared_control.oven # rename r: EXIT5 BURNT replay verified
```
- **Observed:** Tamarin `PROVED` (`PROVED by tamarin ... digest=de5b8934...`) exit0; control with `r` exits5 BURNT `attack witness independently replayed and verified` derived `~r[Alice#0]`; `both` exit1 MODEL-ILLFORMED `identifier ov_k rebound`.
- **Ground truth:** `ov_k <-$ Bits(128)` is fresh secret nonce sent in clear; must be BURNT/attack. Collision only arises from sanitized shared-name `ov_k` from unbound `k` alias/shared-key classification.
- **Expected:** Sanitization injective and shared-key classification not collide after sanitization; attr/fresh sample remains secret, Tamarin/Both should find/replay attack.
- **Fix:** Make sanitize_ident injective (escape user `ov_` prefix / prefix with length/hash/label that cannot collide with user names or sanitize all generated identifiers with unique namespace/e.g. prefix `$` disallowed in user identifiers); avoid name-only shared-key detection collisions; add reserved-keyword collision tests.

---

### `EXT-GW5-227` — High — Tuple receiver pattern collapses distinct non-variable wire elements to one `recv_item`, false equality and ProVerif rebound hides Tamarin BURNT

- **Category:** 6 (Engine-layer translation failure) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:1620-1667` (`derive_recv_expect` fallback `RecvPatternItem::BindVar("recv_item")`), `:1670-1696` (`SymTerm::Tuple` receiver expectation); Tamarin/ProVerif emit `<recv_item,recv_item>`/`let (recv_item,recv_item)`
- **Root cause:** Every tuple element not variable/PartyId/SymKey falls to single synthetic name `"recv_item"`. When sent tuple has two distinct non-variable expressions (e.g. `(1,2)`), receiver expectation requires both positions bind same value. Tamarin/Replay receiver only accepts equal fields; ProVerif emits receiver pattern rebinding `recv_item` twice -> Warning identifier rebound -> MODEL-ILLFORMED, discarding definite Tamarin CandidateBurnt.
- **Repro (`tuple_recv2.oven`):**
```oven
level L1
protocol TupleRecvReplay2
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      a = 1
    Alice -> Bob: (1, 2)
    Bob:
      nb <-$ Bits(128)
    Bob -> Alice: nb
```
```sh
oven attack --format json tuple_recv2.oven # EXIT2 MODEL-ILLFORMED
```
- **Observed:** exit `2`, `MODEL-ILLFORMED`, note `proverif reported MODEL-ILLFORMED: Warning: identifier recv_item rebound.`; Tamarin report `overall.verdict:"candidate_burnt"` on `sec_bob_nb` (`~nb`), proverif warnings same rebound. Tamarin trace shows Bob receiving `In((~atk_n[Adv#0], ~atk_n[Adv#0]))`, false equality.
- **Ground truth:** Receiver must accept `(1,2)` distinct elements; per-position fresh receiver variable names, never shared `recv_item`. Correct translation would not rebound and Tamarin attack replay would yield BURNT exit5, not hidden ModelIllformed exit2.
- **Expected:** Assign unique fresh wire pattern variable per tuple position (position-indexed); ensure ProVerif/Tamarin/Replay use same expected pattern; preserve Tamarin Burnt over secondary ProVerif warning per known combine fix.
- **Fix:** In `derive_recv_expect`/renderer create unique per-position names (`recv_item_0`, `recv_item_1`, .../fresh symbol); never reuse recv_item within one tuple; coordinate template replay; add distinct tuple/expression pattern tests and avoid ProVerif rebound warnings.

---

### `EXT-GW5-228` — High — Weak Fiat–Shamir (`PROTO-FROZEN-HEART`) detector disabled by any verification-shaped statement; unrelated `assert(true)` hides finding

- **Category:** 4 (Attack detector false negative/guard) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:1391-1411` (`is_verification_shaped`), `:1413-1423` (`find_weak_fs_findings` early return if verification-shaped)
- **Root cause:** `is_verification_shaped` treats presence of any `Stmt::Verify`/`Stmt::Assert` or bool/comparison Return anywhere in function/protocol as proof body is verifier and skips all Weak Fiat–Shamir analysis. A weak prover with unrelated assert(true)/verify/comparison return is never reported.
- **Repro (`frozen_weak.oven` / `frozen_weak_assert.oven`):**
```oven
level L1
fn weak_fs(g: Int, pk: Int, r: Int, sk: Int) -> Map:
  // frozen_weak_assert adds: assert(true)
  R = g ^ r
  c = H(R, g)
  z = (r + c * sk) % 1000003
  return {"R": R, "z": z}
```
```sh
oven attack --format json frozen_weak.oven        # report W_HEURISTIC_FINDING PROTO-FROZEN-HEART
oven attack --format json frozen_weak_assert.oven # report diagnostics[] plugin findings[] NO ATTACK
```
- **Observed:** `frozen_weak` report diagnostic `[PROTO-FROZEN-HEART] Weak Fiat-Shamir in weak_fs: challenge c=H(R,g) omits public binding(s) ["pk"]`; `frozen_weak_assert` with single `assert(true)` report diagnostics `[]`, plugin_audit findings `[]`, verdict `NO ATTACK FOUND WITHIN MODEL`.
- **Ground truth:** Unrelated `assert(true)` does not remove missing pk binding in Fiat–Shamir challenge; weak FS finding must still be reported (and bake W_UNCLAIMED_ATTACK_FOUND/warning).
- **Expected:** Remove whole-body verification-shape skip; analyze prover/signature-generation transcripts independently of verifier statements, or scope exclusion narrowly to actual verification-only function; maintain invariance under no-op assert.
- **Fix:** Make `is_verification_shaped` precise (only verifier entrypoints with no witness-dependent challenge generation, or inspect challenge call dataflow regardless of asserts); add invariance test injecting assert(true)/verify(true) into vulnerable prover.

---

### `EXT-GW5-229` — Critical — Stage-3 hop-continuity check exempts literal `"Goal"`/`"Start"` user games; disconnected hops prove false claim

- **Category:** 1 (False PROOFED / false NO ATTACK) · **Phase:** `glass-box`
- **Files:** `compiler/crates/proofoven-prover/src/prover.rs:1829-1831` (`if prev.to_game == "Goal" || next.from_game == "Start" { continue; }` in Stage-3 chain continuity)
- **Root cause:** Stage-3 validation skips `prev.to_game == next.from_game` whenever prior hop ends at literal game name `"Goal"` or next hop starts at literal name `"Start"`. Those are ordinary user-declarable games (`resolve_local_game` accepts them; `is_valid_game_ref` treats as anchors). Therefore proof `G0 ~> Goal; Start ~> G2` with unrelated `Goal`/`Start` accepted as continuous chain G0→G2, even though `Goal` and `Start` are not connected. Stage4 certcheck does not have exemption and rejects, but non-certifying Stage3 surfaces (`bake --no-certify`, `attack` default) report false success.
- **Repro (`goal_start_bypass2.oven`):**
```oven
level L3
game G0:
  k <-$ Bits(128)
  return k
game G2:
  return 0:128
game Goal:
  k <-$ Bits(128)
  return k
game Start:
  return 0:128
theorem goal_start_bypass
  claim: G0 === G2
  bound: 0
proof:
  G0 ~> Goal by egg | loss: 0
  Start ~> G2 by egg | loss: 0
```
```sh
oven --format plain bake --no-lean --no-certify goal_start_bypass2.oven # EXIT 0 PROOFED
oven --format json attack goal_start_bypass2.oven                       # EXIT 0 ok:true
oven --format plain bake --no-lean goal_start_bypass2.oven              # EXIT 5 E_CERT_HOP_DISCONTINUITY
```
- **Observed:** `bake --no-certify` exit `0`, `== ProofOven Bake [◌ PROOFED] ==`, Stage3 `1 theorem(s) → PROOFED`, `✓ verified G0 ~> Goal by egg` and `✓ verified Start ~> G2 by egg`; default `attack` exit `0`, `ok:true`, no findings/NO ATTACK FOUND. Default certifying bake exit `5`: `[E_CERT_HOP_DISCONTINUITY] HopDiscontinuity { hop_index:1, expected:"Goal", found:"Start" }`.
- **Ground truth:** `G0` returns uniform Bits(128), `G2` returns constant `0:128`; TVD=1−2^-128, not zero-loss equivalent. Two unrelated hops `G0==Goal` and `Start==G2` do not prove claim `G0===G2`.
- **Expected:** Enforce chain continuity `prev.to_game == next.from_game` for all games including names Goal/Start; reject discontinuity in Stage3 (matching Stage4); `bake --no-certify` and `attack` must not report Proofed/NO ATTACK.
- **Fix:** Remove literal `"Goal"`/`"Start"` exemption in Stage-3 continuity check; only allow synthetic anchors if represented as non-shadowable internal IDs and genuinely connected to claim endpoints; add regression test for user games named Goal/Start and parity between Stage3/Stage4/attack.

---

## 3. Defences That Held (Representative Commands)

- **No silent engine fallback:** `oven bake --engine both` with missing binaries → exit `3`, `E_ENGINE_UNAVAILABLE`; mock Tamarin `1.4.0` → exit `3`, `ENGINE-UNAVAILABLE ... need >= 1.12.0`.
- **Exit 6 contracts:** mock `EngineDisagreement` and real `ReplayFailed` → exit `6` in `bake` and `attack` across `plain`/`json`/`sarif`, with non-empty SARIF error results.
- **Real symbolic engines:** `C11`/`C12`/`C13`/`G07` → replay-verified `BURNT` exit `5`; `G05` no false burn; `examples/19_symbolic_privacy_equivalence.oven` fail-closed `MODEL-ILLFORMED`.
- **W3 static invariant:** `grep -n 'to_ascii_lowercase\|contains("' estimator.rs assumption_resolve.rs` → no matches.
- **Infoflow controls:** canonical `senc` (`w5_04`), `r xor m` OTP, `g^sk`, direct `r xor 0`, local lambda shadowing, `aes_decrypt`, local closure sink all behaved correctly.
- **W2/W3/W6/W7 controls:** WASM Stage-1/2 guards on `W_ATTACK_INCONCLUSIVE` and nonce/type errors; `--no-certify` V3 → exit 3 `Underbaked`; missing Lean → fail closed; 117 malformed parser inputs → 0 panics; basic AST↔VM parity; `cook` Lean comment sanitizer blocks `/-`/`-/` and escapes strings.
- **Cryptanalysis controls:** unrolled loop control distinguishes (exit 5); `reveal != hide` evaluator test; secure diff protocol remains `Equivalent`; ProVerif correctly caught AEAD/HMAC attack; `proto_falsify` ReusableKey probes confirmed no standalone verdict-changing bypass.

---

## 4. Limits

- All findings are glass-box; no independent black-box-only phase was performed before reading source.
- Forged V2 certificate replay/CryptoExpr/GameIr and Rust↔Lean parity were audited in deeper rounds, yielding four accepted forged-certificate findings (`EXT-GW5-79`, `80`, `101`, `116`) plus the V3 `trusted_instance` prime-order-group problem (`EXT-GW5-130`); the full Lean kernel metatheory/induction soundness was not formally re-proved from scratch.
- Full 1,263-case corpus, all oracles (`O1`–`O12`), and full `lake build` were not rerun; live probes targeted W5 plus sampled W2–W4 and W6/W7 fixes.
- Status SMT/CryptoVerif parser issues (`EXT-GW5-09`) were verified via unit/probe API, not through a wired CLI command; these parsers are currently not on the main `bake`/`attack` path.
- Expanded/deep 3-agent rounds (including high-reasoning variants) added `EXT-GW5-30`..`229`: additional infoflow, engine/CLI, prover/estimator/bound-algebra, ZK, trace-equivalence, targeted-key, freshness, reduction-falsifier, stdlib robustness, forged-certificate, artifact-verifier, VM-parity, simulator-isolation, cryptographic-diff, constant-time/typecheck, lock/certificate, serializer/DLEQ-binding, evaluator-lifecycle, proof-scope/claim/termination, pantry/toolchain, crypto-verifier, and core language/prover/certificate/crypto-convergence findings. Live-verified new root-cause counts by stage: initial report 29 (`01`–`29`); +21 (`30`–`50`); +10 (`51`–`60`); +5 (`61`–`65`); +24 deep round 6 (`66`–`89`); +12 deep round 7 (`90`–`101`); +15 deep round 8 (`102`–`116`); +14 deep round 9 (`117`–`130`); +6 deep round 10 (`131`–`136`); +11 deep round 11 (`137`–`147`); +5 deep round 12 (`148`–`152`); +17 deep round 13 (`153`–`169`); +16 deep round 14 (`170`–`185`); +18 deep round 15 (`186`–`203`); +7 round 16 (`204`–`210`); +10 round 17 (`211`–`220`); +9 round 18 (`221`–`229`), plus further manifestations folded into existing root causes (`16`, `67`, `133`, `135`, `171`) rather than new IDs. Final totals after severity normalization: **229 root-cause entries (119 Critical, 60 High, 49 Medium, 1 Low)**. The audit still did **not** converge to zero new root causes: late core rounds 15–18 added 18, 7, 10, and 9 root causes respectively, with persistent Critical findings across proof/claim binding, typechecker, translation, prover/kernel rules, verifier and serialization layers. The WASM-authoritative surface was folded into `EXT-GW5-16/17`; `proto_falsify` nonce-reuse alias bypass is confirmed as `EXT-GW5-44`. Late entries whose root causes were already documented internally (`EXT-GW5-185` DEEP-EVAL-06, `203` DEEP-EVAL-03, `209` R2-STD-06, `216` R2-STD-05, `218` DEEP-EVAL-02, `219` DEEP-EVAL-08, `204/208` R2-CMP-01, `205` AUD-IR-02, `207` AUD-EVL-28, `220` R3-PRV-10) are annotated as still-reproducing on `1c52b08` rather than silently counted as new discoveries.

---

## 5. Phase Coverage

- **Black-box phase:** 0 findings claimed as blind (source was opened during target scoping for W5 surfaces). Live CLI/probe reproduction was performed for every reported finding.
- **Glass-box phase:** Audited `proofoven-engines/{ir_model,status,tamarin,proverif,replay,combine,registry}.rs`, `proofoven-prover/{infoflow,estimator,keyspace,game_lower,prover,bound_algebra}.rs`, `proofoven-cryptanalysis/{symbolic_msr,trace_equiv,proto_falsify,zk_detectors,reduction_falsify,symmetric_trails,targeted,plugin_registry,freshness,flow}.rs`, `proofoven-certcheck/{game_ir,crypto_expr,core_v3,hop_v2,...}.rs`, `lean/ProofOven/Kernel/*.lean`, `proofoven-wasm/src/lib.rs`, `proofoven-cli/src/{bake,workers,common,cook,artifact,diff,estimate,kitchen,resolve,pantry,...}.rs`, `proofoven-eval/src/{eval,vm,value,runner,stdlib/mod,stdlib/crypto,stdlib/zk_and_helpers,stdlib/frontier,stdlib/frontier_advanced,stdlib/frontier_modes,stdlib/text_bytes,stdlib/math}.rs`, `proofoven-syntax/src/{lexer,parser}.rs`, `proofoven-ir/src/{typecheck,freshness,assumptions,adequacy}.rs`, and cumulative W2–W4/W6/W7 fixes.

---

## 6. Provenance & Cleanup

- **Commit attacked:** `1c52b08c8f1fc704bfaaa7c35c9c3788e12853a2` (`1c52b08`), branch `spec17-verified-reliability`.
- **Model:** DeepSeek V4.1 Flash 1214 (`opencode-go/deepseek-v4.1-flash`); the ten final deeper-reasoning rounds used the high-reasoning variant `opencode-go/deepseek-v4.1-flash#high`.
- **Scratch cleanup:** `/tmp/po-ext-gw5/` (initial scratch) and `/tmp/po-ext-gw5b/`..`/tmp/po-ext-gw5r/` (round scratch through round 18) were removed; all eighteen paths verified absent after final cleanup. (Earlier `/tmp/po-ext-gw5/` had been recreated by concurrent other-auditor processes with foreign files; it was later absent at final cleanup and not touched by this audit's removal commands.)
- **Repository:** only this findings file was added/modified by this audit as explicitly requested; no source files modified by this audit, no commits/pushes. All scratch was outside the repo. At final check, concurrent tracked modifications under `specs/17-verified-reliability/corpus/` were present from other processes/auditors; they were not made or touched by this audit and are left as found.
- **Toolchain note:** During the expanded audit a subagent wrapper mistake truncated `~/.local/bin/tamarin-prover`; the exact pinned `tamarin-prover 1.12.0` release binary was reinstalled from the GitHub release archive with pinned SHA-256 `201be06f469e47cff554df6ca93db8366fc2c69d70c61fcbd1370a1074b469c6` and live-verified (`tamarin-prover 1.12.0` + Maude `3.5.1`) before final reproductions.
