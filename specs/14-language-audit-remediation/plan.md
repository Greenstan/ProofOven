# Phase 12 — Language Audit Remediation Plan

**Source:** full-language audit (7 parallel auditors + manual reproduction), 2026-12-28.
**Scope:** grammar, evaluator/VM, type system, declarations, protocol/scenario/ZK DSL, proof DSL & certificates, stdlib, CLI/tooling/editors/docs.
**Criteria:** (1) Strictness · (2) Redundancy · (3) Clarity · (4) Robustness · (5) Implementedness · (6) Practicality.
**Sync sweeps:** §K covers the docs, website, test-suite and benchmark sweep (inventory, tooling, per-file checklists, wave placement).
**Related:** Phase 11 (`specs/13-phase11-first-class-schemes/plan.md`) is integrated with this plan. See **§J** for decisions, overlaps, prerequisites, Phase 11 gaps, the syntax-compatibility check, and the **unified execution order (§J.6)**. Spec 13 carries the matching amendments in its §0.
**Runs after spec 15:** `specs/15-semantic-core-and-security-notions/plan.md` defines what a verdict means: one semantic Core, security notions as library games, and `BAKED` only for Lean theorems about the user's own programs. It runs **ahead of** this plan's PRF items and reshapes Wave 1. Spec 15 §8 lists the items it supersedes or absorbs, and **§J.6 below has been amended to match**. Where the two disagree, spec 15 §8 wins.

## Legend

- Severity: `HIGH` / `MED` / `LOW`.
- `✅` = reproduced manually against `compiler/target/release/oven` built 2026-12-28 11:20.
- `⚠️` = auditor reproduced it on an earlier binary; behaviour changed in the 11:20 WIP build (now `UNDERBAKED`, possibly for an unrelated reason). Re-verify with fully declared games before closing.
- No mark = auditor-reported with file:line evidence, not yet independently re-run.
- Line numbers refer to the working tree at audit time (uncommitted changes were in flight in `prover.rs`, `bake.rs`, cryptanalysis, stdlib `.oven`); treat them as approximate.
- Repro programs from the audit: `/tmp/opencode/audit-{1..7}/*.oven`, `/tmp/opencode/verify/*.oven` (copy any that become regression tests into the repo; `/tmp` is not durable).

## Root causes (cross-cutting)

| # | Root cause | Findings it explains |
|---|---|---|
| RC-1 | **Accept-and-ignore**: parser consumes clauses and drops them; unknown attrs/keys/args accepted; `_ =>` fallthroughs return `Unit`/defaults. | SYN-01..07, DCL-02/13/14/22, PRO-09/19, TOOL-01/02 |
| RC-2 | **No real static check**: `typecheck.rs` is ~10 lints; no name resolution, no expression types; `TypedIr` has no types. | CHK-*, DCL-01/04/05/16/28, PRO-02/03/05 |
| RC-3 | **Prover trusts labels**: most tactics only do bound arithmetic; V2 bridge fabricates evidence. | PRF-* |
| RC-4 | **Free-form strings where structure is needed** (threat, bounds, refine, cost, scheme bounds, parties, evidence-kind classification). | PRO-01, PRF-07/09/20, DCL-11/15/21 |
| RC-5 | **Docs/implementation drift** (precedence, tactics, flags, namespaces, LSP, diagnostics, highlighters). | SYN-08/10, PRF-12, STD-22/23, TOOL-13/19/20/21 |
| RC-6 | **Parallel implementations** (AST walker vs VM, Rust vs `.oven` stdlib, two primitive registries, two binaries, syntax aliases). | EVL-03/18, STD-27/29, TOOL-10, RED-* |

---

## Roadmap

> P0–P3 are **priority classes**. The **execution order** (interleaved with Phase 11 steps) is the wave plan in **§J.6**.

### P0 — Soundness (block any "BAKED/verified" claim on these)
PRF-01, PRF-02, PRF-03, PRF-04, PRF-05, PRF-06, PRF-11a–k, PRF-12, PRF-13, PRF-14, PRF-15, PRF-16, PRF-17, PRF-18, PRF-19, PRF-22, PRO-01, PRO-05, PRO-12, DCL-22, TOOL-02 (mislabelled "re-executed" attacks), TOOL-03.

### P0 — Stdlib correctness / security
STD-01, STD-02, STD-03, STD-04, STD-05, STD-06, STD-07, STD-08, STD-09, STD-13, STD-20, STD-21.

### P1 — Static check pass (one new pass fixes most strictness findings)
CHK-01..06, DCL-01, DCL-02, DCL-03, DCL-04, DCL-05, DCL-16, DCL-17, DCL-18, DCL-28, SYN-01, SYN-02, SYN-03, SYN-04, SYN-23, PRO-02, PRO-03, PRO-04.

### P1 — Evaluator safety & parity
EVL-01, EVL-02, EVL-03, EVL-04, EVL-07, EVL-12, EVL-13, EVL-14, EVL-15, EVL-18, EVL-19, EVL-28, EVL-29, PRO-07, PRO-08, PRO-10, PRO-11, TOOL-05, TOOL-17.

### P2 — Implement-or-reject half-built features
DCL-06..15, DCL-19..21, DCL-23, DCL-25, PRO-09, PRO-13..18, PRO-21, SYN-05..07, SYN-10, SYN-18, EVL-08, EVL-16, EVL-22, TOOL-14, TOOL-15, TOOL-16, TOOL-23, STD-10..12, STD-14..19, STD-24.

### P3 — Prune, unify, and align docs
RED-*, REM-*, DEM-*, SYN-08, SYN-09, SYN-11..17, SYN-19..22, STD-22, STD-23, STD-25..34, TOOL-01, TOOL-04, TOOL-06..13, TOOL-18..22, PRO-19, PRO-20, PRO-22..26, EVL-05, EVL-06, EVL-09..11, EVL-17, EVL-20, EVL-21, EVL-23..27, PRF-07..10, PRF-20, PRF-21, PRF-23..26.

### Process rules for every fix
1. Turn the repro into a regression test (a `.oven` fixture plus an expected diagnostic or verdict) before you fix it.
2. If a feature isn't really implemented, it must **fail closed**: emit `E_UNIMPLEMENTED` (or a specific code). It must not be accepted silently.
3. After fixing a docs-drift item, add a parity test so it can't regress: docs↔clap, docs↔diagnostic registry, highlighters↔lexer/parser keyword set, stdlib docs↔registry.

---

## A. Proof DSL, prover, certificates (PRF)

- [x] **PRF-01** `HIGH` ✅ — **An unproved L3 theorem is BAKED when its games are declared.** `game Real_Secure(): b <-$ uniform(0..2); return b` / `game Ideal_Secure(): return 1` / `theorem … assuming DDH(G) claim: Real_Secure ~=_c Ideal_Secure bound: Adv(DDH(G))` with no `proof:` gives `✓ BAKED summed=0`. The empty proof passes `verify_decl` (`prover.rs:1234-1406`), and the certificate uses `G0 ~ G0` with zero hops (`certcheck_bridge.rs:1067-1072`), which `check_certificate` and `verify-cert --source` both accept. *Fix:* at L3, require a hop chain from the claim's LHS to its RHS whose endpoints match the claim. Reject zero-hop chains unless LHS≡RHS syntactically. Never emit a synthesized `G0==G0` certificate.
- [x] **PRF-02** `HIGH` ⚠️ — **Claim-endpoint resolution is bypassed** when the games aren't declared and `--strict` isn't set (`prover.rs:1350-1366`). `t_sloppy.oven` with `claim: TotallyFakeGame(1) ~=_c OtherFakeGame(2)` was BAKED. The 11:20 build now emits `E_PROVER_UNBOUND_GAME`. *Fix:* make endpoint resolution strict by default at L3, and add a regression test.
- [x] **PRF-03** `HIGH` ⚠️ — **`requires` bypasses the `~=_s` ban on computational assumptions.** The semantic check reads only `assuming` (`prover.rs:1279-1286`), so `requires DDH(G)` with `~=_s` was BAKED, while `assuming DDH(G)` correctly raises `E_PROVER_STAT_COMPUTATIONAL_ASSUMP`. *Fix:* check `requires ∪ assuming`.
- [x] **PRF-04** `HIGH` ⚠️ — **`check_bound` is silently skipped** when the RHS is `claimed_bound` or the LHS starts with `max(` (`prover.rs:1722-1741`). The parser also rewrites `case corrupt(C)` to `case_corrupt(C)` (`parser.rs:3687-3742`). Both `check_bound max(1, 2) <= 0` and `check_bound case corrupt(C) <= claimed_bound` were BAKED. *Fix:* evaluate every `check_bound` and implement per-case bounds, or remove the syntax.
- [x] **PRF-05** `MED` — **Proof-body statements are never checked.** `ProofItem::Stmt` only gets the secret-escape scan (`prover.rs:1742-1766`). `x = totally_undefined_function(...)` and `y = 1/0` inside a proof were accepted. *Fix:* typecheck and name-resolve proof statements, or forbid them.
- [x] **PRF-06** `MED` — **Assumption names aren't resolved.** `assuming TotallyMadeUpAssumption(42)` only warns "unused". The estimator's fallback treats any unknown name as a generic symmetric cipher with λ bits (`estimator.rs:1406-1553`, final fallback at `1550-1553`). `asp_matches` ignores parameters, so `DDH(G)` matches a declared `DDH` (`prover.rs:4519-4531`). *Fix:* resolve against declared `assumption`s and the stdlib; unknown names are errors; match parameters too.
- [x] **PRF-07** `MED` — **`refine` is raw text.** The parser stores each line as `Stmt::Assign` with an `Expr::Str` value (`parser.rs:3918-3958`) and a synthetic `"estimators:<count>"`. The estimator re-reads the source slice (`estimator.rs:68-70`). Unknown keys go to `explicit_params`, an invalid `metric=` is coerced to `BrFixed`, and `parse_target` takes the first numeric token it finds (`estimator.rs:220-276`). Orphan or duplicate `refine nonexistent_theorem:` is ignored (`prover.rs:662-667`). *Fix:* a structured `refine` AST with key validation, a closed enum of metrics, and target-existence checks.
- [x] **PRF-08** `MED` — **`case` kinds are free strings.** Only `corrupt`, `malicious` and `sim` count as corrupted, so `case typo:` is silently treated as honest. The `using Sim` simulator is checked only if it was declared. *Fix:* a closed enum for case kinds, and require the simulator to be declared.
- [x] **PRF-09** `MED` — **Theorem `threat` is free text.** `threat banana elephant` was BAKED, and only the substrings QPT/ROM/AGM are inspected. *Fix:* share the structured threat grammar from PRO-01.
- [x] **PRF-10** `LOW` ⚠️ — **`===` accepts tactics other than egg when the loss defaults to zero.** `by stat_tvd` with the loss omitted defaults to 0 and was accepted for perfect equivalence (`prover.rs:1252-1277`, `2876-2878`). *Fix:* `===` should only accept AST/rule replay, and a missing loss is an error.
- [x] **PRF-11** `HIGH` — **Most tactics are label-only.** Each sub-item must check its precondition against the endpoint game IR, or be downgraded to `admit`:
  - [x] **PRF-11a** ✅ `bad_event`: doesn't compare the games, ignores the flag, doesn't check "identical outside the bad event", and the lemma is optional once `| loss:` is given. `t_badevent.oven` (`by bad_event(bogus_flag)`) gives `✓ BAKED`. The docs require `using bound_lemma`.
  - [x] **PRF-11b** ✅ `h_coeff`: only does argument and loss arithmetic, and accepts arbitrary unrelated games (`t_hcoeff.oven` gives `✓ BAKED`).
  - [x] **PRF-11c** ✅ `indiff`: only checks the loss, the MD-name, and the simulator *string*. An undeclared simulator is accepted (`t_indiff_fakesim.oven` gives `✓ BAKED`).
  - [x] **PRF-11d** ✅ `agm` / `ggm` and the undocumented `agm_extract` / `ggm_extract`: only check that a model is present somewhere, that the assumption name is in a hardcoded list, and that loss > 0. No extraction and no group consistency (`t_agm.oven` gives `✓ BAKED`; `prover.rs:1830, 3350`).
  - [x] **PRF-11e** `stat_tvd` / `renyi`: share one match arm (`prover.rs:2799`). The Rényi `alpha` is ignored and any string argument is accepted.
  - [x] **PRF-11f** `forking`: only checks for a ROM substring, a declared assumption, and a nonzero loss.
  - [x] **PRF-11g** `hybrid`: only multiplies the lemma bound. `using` is optional. There is no hybrid game construction and no verification of the `1..=N` range (`prover.rs:2505-2615`).
  - [x] **PRF-11h** `sim_synth`: only does the secret-escape scan (`prover.rs:2953-2987`) and neither synthesizes nor requires a simulator. A standalone `ProofItem::ByStrategy` creates a fake `Start ~> Goal` hop (`prover.rs:1693-1721`), which leads to `E_CERT_HOP_DISCONTINUITY`.
  - [x] **PRF-11i** `egg` / `rewrite` / `canonicalize`: the direct game-AST comparison is real only when there are no arguments. With any rule or lemma hint, the games aren't compared at all.
  - [x] **PRF-11j** `reduce`: endpoint verification is real only when a declared `reduction` exists and both endpoint bodies are present. Otherwise it only checks the label, the assumption cone, and the bound.
  - [x] **PRF-11k** `admit`: correct (L3 → Underbaked, L2 → ParBaked). Keep it, but de-duplicate the warning (see PRF-24).
- [x] **PRF-12** `HIGH` — **The guide documents tactics that don't exist.** It lists `qrom_o2h`, `tree_forking`, `induct` and `lean` (`docs/guide/05-proofs-and-baking.md:42-47, 277, 428`). The parser accepts any identifier (`parser.rs:3744-3862`), and all four fail with `E_PROVER_UNKNOWN_STRATEGY` (`prover.rs:3475-3484`). There is dead encoding code for them in `lower.rs:905` and `certcheck_bridge.rs:818, 970`. *Fix:* implement them or remove them from the docs and the dead code.
- [x] **PRF-13** `HIGH` — **`game H2 = H1 with:` patches are never applied.** `base` and `patches` are parsed (`parser.rs:2509-2544`, `ast.rs:466-479`), but the prover only secret-checks the patches (`prover.rs:1625-1654`) and V2's `collect_ast_games` reads only the body (`certcheck_v2_bridge.rs:362-390`). LaTeX renders them as a game diff (`cryptocode.rs:979-1020`). `game G1 = G0 with: replace a by 0` is therefore treated as unrelated to G0, and `by egg` fails. The patch parser only accepts expressions, so `replace return a by …` is rejected (`parser.rs:2683-2700`). *Fix:* apply patches before lowering, in both the prover and V2, and allow statement-level patches.
- [x] **PRF-14** `HIGH` ✅ — **`realizes` and `indiff` claims carry no proof obligation.** `theorem realizes_cheat claim: P realizes F` and `theorem indiff_cheat claim: AnyConstruction(P) indiff IdealRO using NoSim`, both without a proof, give `✓ BAKED` (`t_realizes_indiff.oven`). `verify_decl` only special-cases the fields of `Expr::Indiff` (`prover.rs:1028-1117`). *Fix:* require a simulator-based proof chain, validate that the functionality and simulator exist, or reject the claim at L3.
- [x] **PRF-15** `HIGH` — **The parameters and body of an `assumption` are never used.** `extract_assumption_games` reads only the nested `TopDecl::Game` bodies (`game_lower.rs:2584-2606`). The assumption body is only typechecked for purity, linearity and secrets. `reduction … for Assump` is optional, and an empty reduction is accepted. *Fix:* give assumptions semantics and require `for` on reductions.
- [x] **PRF-16** `HIGH` — **The V1 certificate accepts vacuous evidence.**
  - `equivStrategy labels => !labels.isEmpty` (`lean/…/HopProof.lean:479`).
  - `leanWitness label => !label.isEmpty` (`:509`).
  - `badEvent` trusts an `identicalOutside` boolean (`:481`), and `hop.rs` mirrors all three.
  - `by egg (fake_lemma)` emits `lean_witness` evidence (`certcheck_bridge.rs:825, 879`), and `verify-cert --source` ACCEPTED it.
  - V1 `--source` binds only the TypedIR digest, theorem name, assumptions and bound, never the claim text or the proof (`bake.rs:3505-3584`).

  *Fix:* evidence must carry checkable content, and the source binding must include digests of the claim and the proof.
- [x] **PRF-17** `HIGH` — **The V2 bridge fabricates certificates.**
  - It substitutes `default_canonical_game` (`certcheck_v2_bridge.rs:391`).
  - It synthesizes a hybrid template and a `PrBadProof::FailureEvent` from a hop label (`725-760`).
  - It synthesizes a simulator game or `min_dist`, and **raises** `hop_loss` and `claimed_bound` (`894-903`, `978-980`, `1035-1037`).
  - It replaces user games with canonical assumption games (`1306`), and builds a custom assumption's Real/Ideal pair from a single endpoint.

  Every bogus proof tried (badevent, stat_tvd, indiff with a fake sim, an opaque reduction, egg plus a rule) passed `--cert-v2`. V2 `--source` checks only the digest, rigor and theorem name (`bake.rs:3586-3631`), and a cert with an inflated `claimed_bound` was still `✓ ACCEPTED`. *Fix:* derive `GameIr` strictly from the source, never synthesize games or evidence or mutate bounds, and bind the claim, assumptions, bound and proof digest.
- [x] **PRF-18** `MED` — **The "Lean-verified" impression is stronger than reality.** The bridge does run `lake env lean --stdin` (`lean-bridge/src/runner.rs:90`) and `#print axioms`. But the emitted V1 Lean only validates `HopEvidence.isValidFor` booleans and labels (`HopProof.lean:476-513, 744`). The pure-Rust `LeanWitnessEvidence` check only requires a non-empty name and allowed axioms (`hop.rs:650-660`). `LeanWitnessV2 { live_verified: true }` is accepted offline, with no live check (`hop_v2.rs:1536-1551`). *Fix:* fail closed unless a live Lean audit artifact is attached.
  - **[Spec 15] That fix is necessary but not sufficient.** "A game returning 1 ≈ₛ a game returning 0" passes `--certify-lean` *live*, and `verify-artifact` labels it "L3 Certified" (spec 15 `fixtures/must_fail/mf01`). Running Lean proves nothing when the emitted theorem is about labels and loss sums. The real fix is spec 15's V3 certificate, whose Lean *statement* is the security claim about the compiled programs. Until then, a live Lean run must not raise a verdict (spec 15 F1).
- [x] **PRF-19** `HIGH` — **Bound algebra uses `f64` with a 1e-12 epsilon** (`bound_algebra.rs:70-170, 310-400, 453-461`). That can treat tiny real losses as zero, and it diverges from certcheck's exact `RatBound`. *Fix:* exact rational or symbolic algebra, shared with certcheck.
- [ ] **PRF-20** `MED` — **Evidence variants are classified by substring**, with `contains("bad"|"stat"|"fork"|"lean"|"reduce"|"ddh")` in two divergent copies: `certcheck_bridge.rs:658-900` and `lean-bridge/src/emit.rs:1433-1540`. For example, `forking` becomes `treeForking` in `emit.rs:1469` but `Statistical`/`Custom("tree_forking")` in `certcheck_bridge.rs:818`. *Fix:* one structured mapping from strategy enum to evidence.
- [x] **PRF-21** `MED` — **The four indistinguishability operators have only partial semantics.**
  - `~=` has no rule at all.
  - `~=_c` only warns under an unbounded threat.
  - `~=_s` only checks `assuming` (PRF-03).
  - `===` only checks for a zero bound and rejects `reduce`.
  - LaTeX renders both `~=` and `~=_c` as `\approx_c` (`cryptocode.rs:393`).
  - At runtime all four are plain equality (`eval.rs:2029`, `vm.rs:1545`).

  *Fix:* give each operator a full regime rule, define `~=` as "infer the regime, then record it", and treat them as proof-only (EVL-26).
- [x] **PRF-22** `MED` — **Lemma and theorem are almost identical, and unproved lemmas are trusted as zero-loss hints.** Lemmas skip complexity estimation unless refined. *Fix:* an unproved lemma used by a theorem must make that theorem Underbaked, or the user must mark the lemma explicitly as `admit`. Then merge lemma and theorem, or give them a real distinction.
- [x] **PRF-23** `LOW` — **Undocumented aliases**: `rewrite`=`egg`, plus `auto`/`game_equiv`/`game_lower` as argument values (`prover.rs:1830, 3350`). *Fix:* keep one canonical name each.
- [x] **PRF-24** `LOW` — **`admit` warns twice**: `W_ADMIT_HOP` from typecheck and a second warning from the prover.
- [x] **PRF-25** `MED` — **`bad_event` doesn't match its docs.** The docs require `using bound_lemma`, but the implementation accepts `| loss: x` on its own. *Fix:* enforce the lemma.
- [ ] **PRF-26** `MED` — **`by sim_synth` duplicates the `--synthesize-sim` CLI flag** and isn't a real tactic. *Fix:* demote it to tooling only (see PRO-12).
- [x] **PRF-27** `LOW` — **`Prob`/`Card` in proofs are only string-normalized.** The VM can't compile `Prob` (`vm.rs:1703`). Keep them as specification and LaTeX notation, but they must not bear any proof weight.

## B. Protocol / functionality / simulator / scenario / ZK DSL (PRO)

- [x] **PRO-01** `HIGH` — **The threat model is free text.**
  - `parse_corruption_mode` matches substrings and falls back to `CorruptionMode::Custom(trimmed)`, which nothing consumes (`proofoven-ir/src/lower.rs:1243-1272`). `parse_threat_models` ignores unknown words and malformed models (`ast.rs:391-455`).
  - `threat ptt (1-of-2, malicous)` and `PTT … in ROMM(H)` both pass `check`, and `bake` reports PROOFED.
  - Mode precedence loses information: `"malicious adaptive"` becomes `Adaptive`, and `"malicious semi-honest"` becomes `SemiHonest`.
  - The threshold in `Mobile(threshold: …)` is never read (`adequacy.rs:1232`), so threshold 999 raises no diagnostic.

  *Fix:* a closed grammar covering mode, adaptivity, t-of-n, the adversary class, and idealized models (ROM/QROM/AGM/GGM with a required argument). Unknown tokens are errors with did-you-mean suggestions.
- [ ] **PRO-02** `HIGH` — **`zk_tx` `require` accepts non-Bool values and arbitrary statements.** `exec_zk_tx` treats only `Ok(Bool(false))` as failure (`eval.rs:2687-2704`). `require: x + 1; print("ok?")` with `x=-1` returns true. `require: nonexistent_fn(sk)` passes `check`, and runtime errors are swallowed as `false` (`eval.rs:2695-2708`). *Fix:* `require` must be a predicate-only Bool expression, errors must propagate, and names must be resolved.
- [x] **PRO-03** `HIGH` — **Protocol header clauses aren't validated.** `requires TotallyMadeUpCapability`, `assuming FAKE_ASSUMPTION(G)`, `oracles H: NOTAMODEL("x")` and the duplicate `parties: [A, A]` are all accepted (`misc.oven`). *Fix:* resolve capabilities and assumptions, use a closed enum of oracle models, and reject duplicate parties.
- [x] **PRO-04** `HIGH` — **Party labels in functionality handlers and `deliver` are unchecked.** Gate 7 validates only protocol bodies (`adequacy.rs:1445`). `collect_used_parties` (`lower.rs:1488-1545`) only checks the first argument when `trigger=="input"` (`lower.rs:1528`) and misses the `on corrupt`/`on heal` labels (`1527-1537`). A functionality with `parties: A, B` and `on input(Z, …)`/`deliver(Q, …)` passes, and so does `on corrupt(ZZ):` in a protocol. *Fix:* run Gate 7 over every handler, `deliver` and arrow in both functionalities and protocols.
- [x] **PRO-05** `HIGH` — **The `realizes` target isn't validated.** Gate 2 only checks theorem, scenario and simulator targets (`adequacy.rs:171-330`). `realizes F_DoesNotExist` passes. If a protocol omits `parties:` and names a missing functionality, Gate 7 emits nothing. *Fix:* the target must be a declared `functionality`, and the protocol's parties must be compatible with it.
- [x] **PRO-06** `HIGH` — **The new `declared_parties` fields from commit a0b1d68 are never used.** `ProtocolIr.declared_parties` and `ProtoItem.declared_parties` are only read by AST tests and LaTeX fixtures. Inheritance is resolved inside Gate 7's local AST scan and never propagated into the IR `parties`. *Fix:* propagate the resolved party set into the IR and consume it downstream.
- [x] **PRO-07** `HIGH` — **Protocol execution doesn't isolate parties.** A `PartyBlock` sets `current_party` but shares the single variable scope (`eval.rs:2949-2979`). In `iso.oven` B outputs A's local `secret=42`, and in `iso2.oven` B reads A's variable without any message. Dotted inputs are flattened to their leaf name (`eval.rs:2806-2819`), so `A.x` and `B.x` collide, and an unknown `A.nonexistent = 5` is accepted. *Fix:* one environment per party, with values crossing parties only via messages.
- [ ] **PRO-08** `HIGH` ✅ — **Scenario `expect` only understands the identifier `no_abort`** (`eval.rs:3218-3227`). `no_nonce_reuse`, `abort_on_replay(...)`, `false` and `1 == 2` are all ignored, and the run passes. *Fix:* evaluate every expect as a Bool predicate, make a false one fail the run, and implement the documented named predicates.
- [ ] **PRO-09** `HIGH` — **Scenario `parties`, `steps`, `attack` and `network` do nothing.**
  - `ScenarioDef` has no `attacks` field (`eval.rs:70-79`), and `run_scenario` never reads `parties` or `steps` (a `print` in `steps` never runs).
  - `parse_attack_stmt` discards `as cap` and the body (`let _cap`, `let _body`, `parser.rs:3088-3104`) and returns `Call("on_msg", …)`. `forward` and `inject` become plain calls, and `drop` is unsupported.
  - `parties:` is a raw `split(',')` (`parser.rs:2839-2850`), and `network:` is swallowed (`parser.rs:2851-2854`).

  *Fix:* implement corruption and interception execution, or reject these clauses with `E_UNIMPLEMENTED`.
- [ ] **PRO-10** `HIGH` — **Scenario `inputs` is fragile.**
  - Indexes are ignored for Exact and Random: keys are `target.join(".")`, so `A.X[1]=10, A.X[2]=20` gives `X=20` (`eval.rs:3143-3212`).
  - A `where` constraint binds only `target.last()` (`eval.rs:3173-3183`) and swallows errors as false, which ends in a 10k-iteration timeout. The documented `where |C.QueryRound inter S.InitSet| == 2` breaks, and `benchmarks/psi/psi_ca.oven` fails with "rejection sampling timed out for L.RoundUpdate".
  - The label and round on `Coins` are dropped (`eval.rs:3194`, `parser.rs:2967`), so the tape is never pinned.
  - A generator's index works only for a range or a single index (`eval.rs:3191`).
  - Seed precedence contradicts the docs, which say `--seed` overrides it (`eval.rs:3117-3124`).
  - Unknown inline keys such as `[seed=…, zorp=2]` are ignored (`parser.rs:2786-2804`).

  *Fix:* honour indexes, bind qualified names, propagate errors, implement the coin tape, and reject unknown keys.
- [x] **PRO-11** `HIGH` — **`output (a, b)` parses as a call to a function named `output`**, because `starts_expr_after_kw` excludes `LParen` (`parser.rs:4347-4375`). It passes `check` and then fails at runtime with `undefined identifier: output`. Guide 03 (line 155) and `benchmarks/v2/correctness_suite/cases/strong/a11_traitor_tracing_broadcast.oven:37` both use this form. *Fix:* treat `output` as a statement head regardless of a following `(`.
- [x] **PRO-12** `HIGH` — **Simulators are mostly cosmetic.**
  - The `simulator` body is never executed; it is only scanned by Gate 4 (`adequacy.rs:750-900`) and the prover's secret-escape check (`prover.rs:1164`).
  - The `realizing` and `synthesize` fields are never read.
  - `--synthesize-sim` only prints report lines (`bake.rs:1347-1352, 1846-1877`), and the CEGIS "templates" are hardcoded strings (`cegis.rs:397-440`).
  - `synthesize_simulator` ignores declared simulator blocks and tests every protocol (`cegis.rs:33-55`).
  - A theorem using `by sim_synth` with no simulator reports verified (`syn.oven`).

  *Fix:* execute the simulator and compare its transcript distribution with the ideal one, wire CEGIS output into the proof, or remove the feature.
- [x] **PRO-13** `HIGH` — **A `functionality` is never executable.** `register_decls` only registers message-tag constructors (`eval.rs:618-647`). `leakage` (`ast.rs:228`) has no consumer, and `state` is only scanned for effects. A scenario that targets a functionality passes Gate 2 (`adequacy.rs:203-209`) and then fails with `undefined identifier: F`. *Fix:* a reactive ideal-machine runtime, plus a leakage-compatibility check against `realizes`.
- [ ] **PRO-14** `MED` — **`on input`/`on recv`/`on corrupt`/`on heal`/`on query` handlers never run** (`eval.rs:2999`, `{}`).
- [x] **PRO-15** `MED` — **`send`/`recv` have no semantics.** `recv` just evaluates its operand (`eval.rs:1167-1170`), so `let y <- recv 999` gives 999. The arrow form only records views (`eval.rs:2981-2998`). Nothing checks queues, ordering, types, or that sender and recipient match. Gate 7 only runs when a party set is declared, and eval creates a `PartyView` for any recipient name. *Fix:* typed message queues with ordering checks.
- [ ] **PRO-16** `MED` — **`exec_protocol` has magic defaults.** It defines `pk = g`, `sk_s = 1`, `sk_l = 1` and `ZKP` when they are absent (`eval.rs:2819-2853`), leaking threshold-ElGamal names into the core evaluator. It drops positional protocol arguments (`_pos_args`), and a missing parameter only surfaces later as `undefined identifier: n`. *Fix:* remove the defaults and check parameter binding.
- [ ] **PRO-17** `MED` — **`zk_tx` doesn't match its docs.** `state` is re-created on every call (`eval.rs:2687-2692`), so the same nullifier passes twice. The docs claim R1CS/PLONKish lowering and a standalone prover/verifier binary (`docs/guide/04-zkp-and-contracts.md:83-87`); neither exists. `constraint_count` just counts statements. `check` doesn't run the ZK detectors, and `exec_zk_tx` returns only a Bool. *Fix:* implement persistent state and lowering, or demote `zk_tx` to an `@circuit fn` with corrected docs.
- [ ] **PRO-18** `MED` — **Protocol `oracles` ignore the declared tag at runtime.** Eval binds `BuiltinFn("RO:<proto>.<oracle>")` and ignores the `ROM("tag")` argument (`eval.rs:2772-2778`). The tag is used only in Gate 3's collision scan (`adequacy.rs:364-382`).
- [x] **PRO-19** `MED` — **Protocol clauses are parsed and discarded**: a non-string `abort(expr)` message, the parameters in `party P(params)` (`parser.rs:2033`), and `channels` (`parser.rs:1745-1747`). Misspelled functionality clauses can silently become a `PartyBlock` or a statement.
- [x] **PRO-20** `LOW` — **Duplicate protocol names or header clauses aren't rejected**; `push_unique` hides them, and which clause wins (first or last) varies.
- [x] **PRO-21** `LOW` — **`cohort` docs and code disagree, and the encoding is a hack.** The docs say "ignore threshold > size", but the code rejects threshold ≥ size (`typecheck.rs:2248-2266`). `cohort` is encoded as `OnHandler{trigger:"cohort"}` (`parser.rs:2228-2315`, `lower.rs:1415`). *Fix:* give it a dedicated AST node and align the docs.
- [ ] **PRO-22** `LOW` — **`E_PROOF_SIM_FAIL` is reused for a missing ZKP witness** (`proto_falsify.rs:584`), while the docs describe it as transcript divergence (`docs/reference/diagnostics.md:117`).
- [ ] **PRO-23** `MED` — **Functionality and protocol duplicate a state/party/handler language.** A functionality has a `state:` header list; a protocol has `ProtoStmt::State`. Neither side's `state` or `leakage` is compared under `realizes`. *Fix:* share one reactive-machine model.
- [ ] **PRO-24** `LOW` — **`output` outside a `PartyBlock` doesn't consistently populate `party_outputs`.**
- [ ] **PRO-25** `MED` — **`deliver` and `leak` are unconstrained.** `deliver` is allowed anywhere, and `leak` only records a trace (`eval.rs:1349-1362`). No leakage policy is checked against the declared `leakage`.
- [x] **PRO-26** `MED` — **`on <anything>(…)` accepts any trigger name** (`parser.rs:2170-2225`). *Fix:* a closed set of triggers.

## C. Top-level declarations & type-level constructs (DCL)

- [x] **DCL-01** `HIGH` — **Top-level declarations get no static type or name checking.** `check_types` (`typecheck.rs:14-162`) contains only lint passes. `const C: Bits(8) = "not a bits value"` and `const Y = Z` (undefined) give 0 errors. Calling a `sketch` passes `check` and fails at runtime, and so do missing imports. See CHK-01.
- [x] **DCL-02** `HIGH` — **Attributes are never validated.**
  - `parse_leading_attrs` accepts any name and arguments (`parser.rs:545-603`). Only a handful are read: `allow`, `device`, `constant_time`/`ct`, `secret`, `latex` (in `proofoven-cli/src/cook.rs`), `circuit`, `max_concurrency` and `concurrent` (`zk_detectors.rs`/`bake.rs`), and `expected_iters` (by the parser). `ddt`, `lat`, `one_way`, `inverse` and `whatever_tag` have no consumers. *(Correction from the §K scan: `latex` is consumed.)*
  - `@allow(does_not_exist)` is accepted, and `is_file_allow_attr` accepts any `@allow(...)` before `import`/`level` (`parser.rs:6196-6209`).
  - `@allow(...)` before a `const` is a parse error, because the declaration guards require `attrs.is_empty()` (`parser.rs:317-330`).
  - `has_ct_attr` treats *any* positional argument named `constant_time` as CT, so `@foo(constant_time)` turns on CT analysis (`typecheck.rs:836-848`).

  *Fix:* a central attribute registry (valid targets, arity, argument enum), errors on unknown attributes, consistent placement, and a closed set of `@allow` tags. **Phase 11:** the registry must ship with the Phase 11 attributes and their typed argument schemas from day one: `@one_way`, `@roles(...)`, `@correctness(delta = <exact rational>)`, `@auto_test(trials = Int>0)`, `@no_auto_test`, `@inverse(<fn ident>)`, and the `@allow` tag `scheme_missing_inverse`. Until each Phase 11 step lands, an attribute it introduces is *registered but reserved*: it raises `E_UNIMPLEMENTED_ATTR` and is never silently ignored (see §J.4 G11).
- [x] **DCL-03** `HIGH` — **The bracket form `[constant_time]` is silently ignored by lowering.** The parser stores bracket attributes with `name: ""` (`parser.rs:575-579`), and `lower.rs:604-609` matches only the `@` form. Typecheck, the VM and `rust_codegen.rs:4178` do read the arguments. `@ct` produces bitword CT=1, but `[ct]` produces CT=0. `tests/phase01/algorithms/aes128.oven:11` uses the bracket form, so its `BitWordItem.constant_time` is false. *Fix:* normalize both forms in the parser and share one helper.
- [x] **DCL-04** `HIGH` — **Duplicate declarations are accepted.** A duplicate `const X`, `fn f`, struct field or enum variant all pass `check`, and the last one wins at runtime (`X==2`, `f()==2`). The same goes for sbox/oracle/stub names colliding with fns or consts (`define_local` overwrites).
- [ ] **DCL-05** `MED` — **Struct and enum constructors aren't checked** (`exec_struct_ctor`, `eval.rs:2628-2664`):
  - Missing fields are omitted: `Point(1)` has no `y`, and `s.b` errors later.
  - Unknown fields are accepted (`S(qqq=7)`), and extra positional arguments are dropped (`Point(1,2,3,4)`).
  - `Point({foo:"bar"})` copies an arbitrary map, field types are ignored, and `s.unknown = 42` adds a field (`eval.rs:1632-1648`).
  - Enum constructors ignore arity and types (`eval.rs:2486-2489`), so `E.B(1)` is accepted for `B(Int,Int)`.
- [ ] **DCL-06** `MED` — **Enum and pattern-matching gaps.**
  - The qualified payload pattern `E.B(x,y)` is a parse error (`parser.rs:5004-5060`), and nested `A.B.C` patterns fail to parse.
  - A bare `ECB` pattern binds *anything* unless that variant is in scope (`eval.rs:1664-1674`), so both `Mode.ECB` and `Mode.CTR` match the first arm.
  - `Pattern::Index` always returns false (`eval.rs:1728`).
  - A tuple pattern matches only a `Tuple`, although binding accepts a List, so `match [1,2]: (a,b):` is non-exhaustive (`eval.rs:1680-1694`).
  - The VM doesn't compile `Match` (`vm.rs:1313-1322`) or a `Constructor` assignment (`vm.rs:1367`).

  *Fix:* resolve variants statically, add exhaustiveness checks, support recursive patterns, and implement or reject `Index`.
- [x] **DCL-07** `HIGH` — **Modules and schemes share one flat global namespace.** `register_decls` registers module bodies (`eval.rs:686-701`) and scheme bodies (`702-713`) globally, and lowering does the same (`lower.rs:562-584`). With two modules, `M1.helper(1)` returned M2's result (101). *Fix:* consistent name mangling across eval, the VM and lowering. **→ Absorbed by Phase 11 Step 0** for schemes. This plan extends it to `module`s, using the **shared qualified-name mangler** in §J.7 (one mangler for modules, schemes and import prefixes, never three).
- [x] **DCL-08** `MED` — **Module namespace maps include only `Fn` and `Protocol`** (`eval.rs:692-698`). `Outer.Inner.get()` fails, and consts, structs, enums, sboxes and stubs are missing from the map while consts still leak globally (`eval.rs:736-738`). **Phase 11:** the scheme `Map` from Step 0 has the same gap; build both maps with one helper that exports every member kind (fn, const, type, sbox, stub, nested module/scheme).
- [x] **DCL-09** `HIGH` — **Scheme parameters are never bound** (`eval.rs:756-762`), so `P.foo()` fails with `undefined identifier: n`. Module parameters are only bound to their defaults, with no instantiation path (`eval.rs:741-749`): `M(128)` fails with `map value is not callable`. *Fix:* bind scheme defaults per Phase 11 Step 0.5, and apply the same mechanism to module params. Instantiation with arguments is rejected for both, as `E_SCHEME_INSTANTIATION_UNSUPPORTED` (Phase 11) and `E_MODULE_INSTANTIATION_UNSUPPORTED` (new, same machinery).
- [x] **DCL-10** `HIGH` — **`impl` does nothing in eval but is still lowered.** `register_decls` and `eval_top_decl` have no `Impl` arm, but `lower.rs:585-587` visits the body. `Bad.bar()` returns the scheme's 1 and the impl's 42 is unreachable, and the bigo target `encrypt` is lowered three times. `Impl.path`/`for_ty` are read only by the LaTeX bib scanner (`latex/tables.rs:353`), and there's no interface-conformance check. **Decision (2026-12-28):** keep parsing `impl`, but **stop lowering and typechecking its body** and emit `W_IMPL_IGNORED` ("`impl` has no effect; declare the contract with `scheme … is Kind`"). This lands as part of Phase 11 Step 0, because lowered `impl` bodies reintroduce the bare names that Step 0 removes. Spec 13's non-goal is amended to match. Full removal is revisited after Phase 11.
- [x] **DCL-11** `HIGH` — **Scheme bounds are raw strings** (`parser.rs:1041-1053`), consumed only by an estimator substring search (`estimator.rs:160-228`). `scheme Bad : PrimeOrderGroup(lambda)` enforces nothing. Spec 13 features are missing: `is Kind`, `decrypt = encrypt^-1`, shorthand methods. **→ Absorbed by Phase 11 Steps 1–2.** Addition from this audit: an unknown kind name, whether in `is Foo` or the legacy `: Foo`, is `E_SCHEME_UNKNOWN_KIND` with did-you-mean suggestions (§J.4 G02). The legacy bound form never silently drops a kind.
- [x] **DCL-12** `HIGH` — **SBox table entries silently vanish.** `register_decls` evaluates table cells with `.ok()` + `filter_map(as_i128)` during the first pass (`eval.rs:554-558`). `[0,"oops",3]` becomes `[0,3]`, so `Tbl(1)==3`. A const reference is undefined at registration time and is also dropped: with `const V=7; sbox S=[V,2,3]`, `S(0)==2`. *Fix:* evaluate tables in a second pass and error on non-integer cells.
- [x] **DCL-13** `LOW` — **SBox arity is loose.** Extra parameters are dropped (`parser.rs:972-979`), and extra call arguments are ignored because `exec_sbox` uses `pos_args.first()` (`eval.rs:2595-2606`). An sbox without parentheses errors. The expression-body form `sbox Body2(x: Int) -> Int = x * 3` is surprising.
- [ ] **DCL-14** `MED` — **`where` clauses are discarded.** The sbox `where` clause is consumed and dropped (`parser.rs:989-997`), and it breaks on a `=` binding. The impl `where` is skipped (`parser.rs:1090-1097`).
- [ ] **DCL-15** `MED` — **An unknown algebra alias silently becomes Ristretto255** (`eval.rs:763-779`, default at `772-775`), so `algebra G = UnknownCurve` passes `check`. Bounds are raw strings (`parser.rs:936-945`), and the body and params aren't evaluated.
- [x] **DCL-16** `MED` — **Import handling has several flaws.**
  - Missing members of a std group are ignored (`eval.rs:950-980`), so `import std.math.{does_not_exist}` passes `check`.
  - `import does.not.exist` passes `check` and errors only at eval, without a span (`eval.rs:912-916, 1061-1066`). `import std.assump.DDH` likewise passes `check` and fails in `test`.
  - A group import overwrites existing locals (`eval.rs:1066`): a local `const K=100` becomes the imported 7.
  - The entire root scope except `__` names is exported, with no visibility control (`eval.rs:1031-1039`).
  - Importing a file runs its tests and prints (`eval.rs:1044-1047`).
  - An alias isn't allowed with a group import (`parser.rs:661`).
- [x] **DCL-17** `MED` — **`level` handling is inconsistent.**
  - Duplicates are allowed, with three different policies: lowering keeps the last (`lower.rs:559-561`), the resolver keeps the first (`resolve.rs:1296-1301`), and roast keeps the first (`roast.rs:111-116`). Modules can mutate the file level.
  - `level L4` parses as two expression statements, because `looks_like_level_decl` only matches L0–L3 (`parser.rs:439-444`), which makes the invalid-level error at `parser.rs:613-620` unreachable.

  *Fix:* allow exactly one file-level `level`, and validate its value.
- [x] **DCL-18** `MED` — **Stub constraint tags are free-form.** `from_stub` classifies tags as `Unknown(...)` (`resolve.rs:580-632`), which fails only under `oven resolve` (`E_RESOLVE_NO_MATCH`). `properties: [totally_made_up_tag]` passes `check`.
- [x] **DCL-19** `MED` — **A stub's `as_ideal` is stored as debug-formatted text**, `format!("{:?}", e.node)` (`eval.rs:675-680`). The prover only looks for the substring `"randomoracle"` (`estimator.rs:119-129`, `prover.rs:613-620`), so the argument is meaningless, and a stub body is never executed. *Fix:* a structured `IdealModel`.
- [ ] **DCL-20** `MED` — **`oracle` isn't callable and its syntax is inconsistent.** Eval never registers it (default arm `eval.rs:830`), so calling it fails with `undefined identifier: H`. It is lowered only for effects and Big-O (`lower.rs:643-654`, `bigo.rs:24-27`). `oracle H(x) -> T` is a parse error; it requires `:`, unlike every other callable.
- [x] **DCL-21** `MED` — **The `fn` cost annotation is raw text** (`parser.rs:3289-3309`), extracted by `parse_declared_cost` (`bigo.rs:568-623`). `@ Cost blah` only triggers a `W_BIGO_MISMATCH` warning (`bigo.rs:67-82`). *Fix:* a structured cost AST, with a parse error when malformed.
- [x] **DCL-22** `HIGH` ✅ — **`decreases` and effect rows are discarded.** `decreases Expr` is parsed and dropped (`let _ = self.parse_expr()`, `parser.rs:3310-3313`), and effect rows are dropped too (`parser.rs:3277-3289`). The L3 termination gate only checks that the header text contains `"decreases"` (`prover.rs:711-720`), so a comment satisfies it. A non-terminating `fn fact(n) decreases bogus: return fact(n)` at L3 passes `check`. The docs claim "decreases-checked recursion" (guide 01:193-194, 220). *Fix:* store the measure in the AST and actually check it, or remove the claim.
- [x] **DCL-23** `MED` — **A `sketch` can't be called at any level**, and its params and ret are unused. Only the L3 gate exists (`typecheck.rs:76-105`). *Fix:* document that calling one is always an error, or bind a symbolic placeholder.
- [x] **DCL-24** `LOW` — **`refine` targets aren't validated**; an orphan `refine` is silently ignored. Duplicates PRF-07.
- [x] **DCL-25** `HIGH` — **`type` aliases are essentially unimplemented.** The target is consulted only by `is_composite_type_expr` in `stdlib/math.rs:726`. There is no substitution anywhere: `type MyByte = Byte` doesn't coerce. `TypeAlias.params` are unused, and an opaque `type Opaque` is accepted at every level. *Fix:* **implement substitution; don't remove it.** Phase 11 §3.1 allows `TypeDecl` as a scheme member, and the Step 2 contract checks compare parameter types, which needs alias expansion. This lands with the TypeExpr canonicalizer in §J.7 (Wave 2).
- [ ] **DCL-26** `LOW` — **`Param.is_secparam` and `Param.is_const` are dead fields**: they are set (`parser.rs:4043-4064`) and never read.
- [x] **DCL-27** `LOW` — **`secparam` duplicates are allowed**, and it silently defaults to 128.
- [x] **DCL-28** `MED` — **Const type annotations are ignored.** `const K: Bits(8) = 0x1FF` stays 511, and `const C: Int = "hi"` gives 0 errors.

## D. Grammar & surface syntax (SYN)

- [x] **SYN-01** `HIGH` ✅ — **Statement separators aren't enforced.** `parse_stmt_block` (`parser.rs:4253-4290`) and `parse_source_file` (`266-289`) never require a newline or `;`, and `parse_top_decl` falls back to `parse_stmt` (`430-432`). `fn f(): a = 1 b = 2; return b` is accepted and prints 2. `fnn foo(x) = x` parses as a constructor assignment. `retur 42` parses as two expression statements and passes `check`, as does `g() h()`. *Fix:* require terminators, and make an unknown declaration head an error rather than a fallback.
- [x] **SYN-02** `HIGH` — **Invalid assignment targets are accepted.** `finish_expr_stmt` turns any LHS into a pattern via `expr_to_pattern` (`parser.rs:4628-4673, 6159-6185`), so `1 = 2` and `g(x) = 1` pass `check` and fail at runtime with "unsupported assignment pattern". The pattern also gets a fabricated `Span::default()` (`6183`).
- [x] **SYN-03** `HIGH` ✅ — **Malformed literals are split silently.** `0b12` gives 1, as the tokens `0b1` and `2` (`lexer.rs:704-805`). `0x1ff:8` is silently truncated to 255. `Hex"ff"` parses as `Hex` plus a string and evaluates to the Hex namespace. A trailing `_` is accepted. Bits widths are inconsistent: width 8 gives an `Int`, width ≥16 gives `Bytes`, other widths give a masked Int, and `0x1234:12` truncates to 564 (`eval.rs:1787-1795`). *Fix:* reject an invalid digit right after a base prefix, an overflowing width suffix, and any prefix other than exactly `hex` or `HEX`.
- [x] **SYN-04** `HIGH` — **The type-attribute bracket heuristic is whitespace-sensitive** (`looks_like_type_attr_bracket`, `parser.rs:481-507`; `parse_type`, `4151-4167`). `fn f(x: Byte [constant_time, ddt])` is a parse error, while `fn g(y: Byte [constant_time])` parses as an *array type* of length `constant_time`. *Fix:* a real attribute grammar.
- [ ] **SYN-05** `MED` — **`Pr` and `GF` hijack ordinary identifiers.** `Ident("Pr")` followed by `[` always becomes `Expr::Prob` (`parser.rs:5440-5449`), so in `fn f(Pr): return Pr[0]` the parameter is ignored. `fold_gf2_poly` rewrites the second argument of *any* `GF(...)` call at parse time (`parser.rs:5556-5564`). *Fix:* reserve these names or use dedicated syntax, and move the rewrite into typecheck or lowering.
- [ ] **SYN-06** `MED` — **Non-string messages to `assert`, `abort` and `verify` are discarded** (`parser.rs:4528-4541, 4768-4786`): `assert(x==0, some_expr)` aborts with the default `"abort"`. *Fix:* require a string literal, or evaluate the message expression.
- [ ] **SYN-07** `MED` — **Unknown named arguments are ignored**: for `time`/`bigo`/`plot` (`parser.rs:4728-4760, 4945, 4988`, `_ => {}`), and for `property` (`parser.rs:3214-3247`, where `trials="abc"`, negative trials and `bogus=9` are all ignored).
- [x] **SYN-08** `HIGH` ✅ — **Precedence tables disagree with the parser** (`docs/guide/01-syntax-and-basics.md:99-116`, `specs/01-language-and-ir/grammar-and-proof-dsl.md:54-71`):
  - Unary binds looser than `^` (unary bp 25 < pow bp 26), so `-2^2 = -4` and `~1^2 = -2`.
  - `not` has bp 5, looser than comparison, so `not 1 == 1` means `not (1 == 1)`.
  - Pipe has bp 8, tighter than comparison (bp 6), so `1 |> len == 2` feeds 1 into `len`. The guide says pipe is prec 0.5; only the spec's 3.5 matches.
  - Comparisons are left-associative, but the docs say non-associative.
  - Chained ranges like `0..1..2` are accepted (`parser.rs:5113-5119, 5246, 5327-5362`).

  **Decision (2026-12-28): the parser is right; fix the docs.** Keep `-2^2 = -4` (math convention), `not` looser than comparison, and pipe tighter than comparison, and document comparisons as left-associative (or make chained comparisons an error, which is a separate decision). Add precedence golden tests, including `x^-1`, `-x^-1`, `encrypt^-1`, and `f^-1(x)` (see SYN-23).
- [x] **SYN-09** `LOW` — **`inter`/`union` share a precedence level with `||` concat** (`parser.rs:5253-5254`), so `{1} union {2} inter {2}` evaluates to `{2}`.
- [ ] **SYN-10** `HIGH` — **Documented syntax that doesn't exist**, each to be implemented or removed from the docs and spec:
  - [ ] `a[i : w]` bit-range indexing: the index parser only knows `..` (`parser.rs:5576-5641`).
  - [ ] `0^lambda` width suffix: parses as `Pow` (`parser.rs:5397-5418`), so `0^8` is Int 0. **Remove it from the docs and don't implement it.** With Phase 11, `^` means exponentiation or `^-1` inversion only. Use `zeros(n)` or `0:n` for zero strings.
  - [ ] `///` doc comments "preserved for LaTeX/LSP": the lexer skips them, and the AST has no doc field.
  - [ ] `Z_p^*` type: parse error.
  - [ ] Quantum statements: `apply H to q`, `declassify(x) by public`, `x <- measure q`, `(a,b) <- measure_proj q in M`, `ctrl(q):` (parse error), `discard`, `erase`, `adjoint`. The others parse as generic expressions, pass `check`, and fail at eval with `undefined identifier`.
  - [ ] The `oracle_model` declaration: in the spec keyword list and highlighters, but absent from the parser.
  - [ ] Unicode aliases `↦ ▷ ⊆ \`: documented, but the lexer rejects them.
  - [ ] `E_SYN_AMBIGUOUS_XOR`: the registry says the lexer/parser emits it, but it is emitted by `typecheck.rs:418`.
- [ ] **SYN-11** `MED` — **Contextual keywords leak into ordinary positions.**
  - At statement start, `print(...)` and `assert(...)` always parse as statements, so a user function with those names can't be called there. The same applies to `log`, `leak`, `deliver`, `output`, `yield`, `time`, `bigo`, `plot`, `step`, `on`, `on_heal`, `cohort`, `field` and `let`.
  - Inside a fn, `field x = 1` is sugar for an assignment.
  - Operator words (`inter`, `union`, `clmul`, `tensor`, `after`, `realizes`, `indiff`, `Pr`, `GF`) hijack identifiers.

  *Fix:* a smaller set of truly reserved keywords, with everything else validated by grammar.
- [ ] **SYN-12** `LOW` — **`oven fmt` is a whitespace normalizer, not an AST formatter** (`fmt.rs:23-29, 235-286`). It rewrites `on heal`/`cohort` by string heuristics and leaves accepted garbage untouched, yet its help says "Losslessly format". *Fix:* build an AST pretty-printer with a round-trip test for every construct, or rename it. **Phase 11:** Step 1 asks fmt to rewrite the legacy `scheme X: Bound` to `is Bound` and to "keep whichever method style the user wrote". Implement the rewrite as a **span/token-based edit** on the lexer stream, not a string heuristic, so it survives the later move to a real CST formatter (§J.4 G07).
- [x] **SYN-13** `MED` — **Block error recovery silently swallows tokens**: block loops `advance()` without recording an error when they make no progress (`parser.rs:4269-4271, 4303-4305`).
- [x] **SYN-14** `MED` — **Lexer edge cases**:
  - `t.0.1` lexes `0.1` as a float, giving a parse error.
  - Raw newlines are allowed inside strings.
  - `.5` and `1.` aren't supported.
  - `1e999` becomes infinity.
- [ ] **SYN-15** `LOW` — **`{}` and lambda bodies are ambiguous.** `{}` is always an empty Set, so there's no empty-Map literal. The lambda block-vs-map heuristic (`parser.rs:5748-5800`) treats `(x) => {}` as a block.
- [ ] **SYN-16** `MED` — **`forall`/`exists`/`∀`/`∃` are hard keywords with no grammar rule** (`lexer.rs:43-44, 1449-1450, 1566-1567`); the parser only allows them as field names (`parser.rs:190-191`). *Fix:* remove them or implement them.
- [ ] **SYN-17** `LOW` — **Attributes after a type in the `sbox` signature are handled only by `parse_inline_bracket_attr`** (`parser.rs:985`), which is inconsistent with SYN-04.
- [ ] **SYN-18** `MED` — **The third argument of `Share(T, t, mode)` is discarded** (`parser.rs:4122-4125`).
- [x] **SYN-19** `LOW` — **Comprehension limits.** Only one generator is allowed, and there are two equivalent filter syntaxes, `…, cond` and `… if cond` (`parser.rs:5855-5857, 5911-5913`).
- [x] **SYN-20** `LOW` — **Call validation gaps.** Duplicate named arguments aren't rejected, and combining `using` with arguments isn't validated.
- [ ] **SYN-21** `LOW` — **Two `while` annotation syntaxes**: `while c @ expected_iters(e)` and `while c (@ expected_iters(e))` (`parser.rs:4853-4868`).
- [x] **SYN-22** `MED` — **The `<- query`, `<- measure` and `<- measure_proj` forms parse** but have no semantics (see SYN-10).
- [x] **SYN-23** `HIGH` ✅ — **`f^-1(x)` parses as `f ^ -(1(x))`**, a call on the integer literal `1`, and `check` reports 0 errors (`fn f(x): return x; y = f^-1(3)`, confirmed in the IR JSON). Phase 11 makes `f^-1` a first-class inverse, so users will naturally write `encrypt^-1(ct, k)`. *Fix:* recognise `^ -1` (the exact token sequence `^`, `-`, `1`, not followed by a digit) as a **postfix inverse operator** at postfix precedence, producing `Expr::Inverse(f)` (or `Binary(Pow, f, -1)` with postfix binding), so `f^-1(x)` = `(f^-1)(x)` and `x^-1 * y` = `(x^-1) * y`. Also add a static error for calling a literal (`E_CALL_NON_CALLABLE`). Lands with Phase 11 Step 1.

## E. Static checking & type system (CHK)

- [x] **CHK-01** `HIGH` ✅ — **There is no expression typechecker.** `typecheck.rs:14-161` is a set of security lints: XOR ambiguity, IO, CT, L3, GPU, ZKP-verify, legacy, cohorts, Abadi–Needham, and linearity. `fn bad(x: Int) -> Int: return "not an int"`, `const C: Int = "hi"`, `y: Bool = 7`, `x: Int = "hello"`, `1 + true`, `"a" < 3`, `if x:` on an Int, and a struct field of the wrong type all give `0 error(s)`. *Fix:* bidirectional inference and checking over `Expr`/`Stmt`/`Pattern`, using parameter, return, field and builtin signatures. `check` must fail on these programs.
- [x] **CHK-02** `HIGH` — **Function-call binding accepts anything.** In `bind_params` (`eval.rs:2512-2533`; the VM mirrors it at `vm.rs:4470-4487`), a missing argument becomes `Value::Unit`, while extra positional arguments and unknown named arguments are ignored. `f(1)` errors only when the missing argument is used; `f(1,2,3)` and `f(a=5, b=6, c=99)` are accepted.
- [x] **CHK-03** `HIGH` — **Type annotations are ignored except for `Byte`** (`coerce_if_byte`/`is_scalar_byte_type`, `eval.rs:3571-3588`). An alias such as `MyByte` isn't resolved, and a `Bits(8)` parameter isn't coerced. Guide 01 §5 promises context inference for `Nat`, `Z_26`, `Z_q`, `F_p` and `Bits`. ✅ `fn e(c: Z_26, k: Z_26) -> Z_26: return c + k` gives `e(20,10) = 30`, and `uniform(Z_26)` yields a plain `Int`, while `Z(26)` values do wrap (`4 (mod 26)`). **Phase 11 blocker:** the headline example `encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]: [ c + k | c in pt ]` only behaves as a cipher if `Z_n`-annotated parameters, returns and `uniform(Z_n)` produce ring elements (§J.4 G03).
- [x] **CHK-04** `MED` — **`check` resolves neither names nor imports**: undefined identifiers, sketch calls, missing imports and `import std.assump.DDH` all pass. Its report header says "type/effect check".
- [ ] **CHK-05** `HIGH` — **`TypedIr` contains no types.** It wraps the raw `SourceFile` plus string metadata (`types.rs:134-148`). The docs claim "strictly typed" and a "dependent-lite + linear quantum + cost typechecker" (guide 01, SPEC). *Fix:* rename it, or populate the types, and correct the docs.
- [x] **CHK-07** `HIGH` (found 2026-12-29) — **`Bits(n)` vs `Int` comparisons are silently false.** `types_compatible` (`type_canon.rs:463`) deliberately treats `Bits(_)` as compatible with `Int`/`Nat`/`ZMod`/`Field`, so `fn coin() -> Int` may return a `Bits(1)` and `b == 1` passes `check`. At runtime `Bits(n)` is `Value::Bytes`, and `values_equal` (`proofoven-eval/src/stdlib/mod.rs:214`) falls through `_ => false` for `Bytes` vs `Int`, while ordering raises `cannot compare Bytes and Int`. So `Pr[coin() == 1]` reports 0 for a fair coin, and every caller of `values_equal` (`assert`, `!=`, `in`, `match`, set/map lookup, attack-engine "recovered == secret" checks) can silently get the wrong answer. **Decision (user, 2026-12-29): literals only.** `Bits(n)` and `Int` are distinct types; a `Bits(n)` value may be compared with an `Int` *literal* that fits in n bits (checked at compile time); everything else needs explicit `int(b)` / `bits(x, n)` (unsigned, big-endian, as hex literals print); a `-> Int` function returning `Bits` is `E_TYPE_MISMATCH`. *Fix:* (0) measure: temporarily make both holes report and sweep every corpus plus the Rust tests to size the migration; (1) runtime: `==`/`!=` across incomparable families is an error in both the tree-walker and the VM (differential test), with containers keeping structural inequality, documented; (2) static: a comparison rule for `==`/`!=`/ordering plus strict returns/assignments per the decision, with the runtime check as backstop for untyped code; (3) confirm or add `int`/`bits` conversions; (4) migrate the corpus (codemod where mechanical) with a reviewed baseline and verdict diff; (5) audit other `_ => false` / silent-coercion fallbacks in evaluator, attack engine and certcheck comparisons, hashing and ordering; (6) regression `Pr[coin() == 1]` is about 0.5 or a clear error, never 0, plus a property test that cross-family equality is defined or errors; docs (guide 01 types). **Done (2026-12-29):** step 0 found 1 Bits/Int assignment (`tests/audit/audit-1/zero.oven`) and 1 non-literal comparison (website `keyword-reference.ts`), both migrated (`scripts/codemod_chk07.py --check`); 16,891 runtime `values_equal` fallback hits, from container/match equality, which stays structural. Runtime: `try_values_equal` / `values_equal_with_literal` in the tree-walker and VM (`EqLit`..`GeLit`), parity-tested; comparing a distribution with a value errors with a sample-first hint (this also fixed `Pr[uniform(0..2) == 0]`, which silently reported 0, and the EV-01 test now checks the estimate is about 1/2). Static: `comparison_rule` (literal fit by bit length, any width), strict `Bits`/`Int` returns and assignments. Conversions: `int(b)`, new `bits(x, n)`, which errors when `x` does not fit (no silent truncation). Audit: `sort` no longer coerces mixed values to floats. **Follow-ups:** (a) the CoreV3 finite evaluator (`core_v3.rs` `eval_expr_fin`) defaults unbound variables and non-pair projections to `Nat(0)`; it only feeds `compute_advantage_curve` after a certificate has already failed, so it cannot accept a bad proof, but it could overstate an attack on a malformed program. A `prog_well_typed` guard is not usable yet because the core type checker rejects valid attack mutants (for example a `(pk, sk)` pair passed to `AdvChoose`); widen the type checker, then add the guard. (b) In untyped code the runtime literal exception is syntactic, so `h = Hex("01"); h == 1` compares the bytes as an unsigned integer instead of erroring; typed `check` rejects it.
- [x] **CHK-06** `MED` — **`test`, `bench`, `roast` and `eval` skip lowering, typecheck and adequacy entirely** (`parse_file_only` in `roast.rs:101, 1238, 1315` and `compile.rs:218`), so a file with type or linearity errors still passes `oven test`. *Fix:* typecheck before executing, or document an explicit "script mode". **Phase 11 blocker:** Step 3's runner needs `SchemeInfo`, which lives on `TypedIr`. Either `oven test` lowers first (preferred), or `analyze_scheme` is a pure function over the AST that the runner calls directly. Do both: keep the analysis AST-pure and make `oven test` lower (§J.4 G01).

## F. Evaluator / VM semantics (EVL)

- [x] **EVL-01** `HIGH` — **The tree-walker has no recursion limit.** `exec_user_fn`/`invoke_value` recurse without a depth guard (`eval.rs:2359-2377, 2536-2593`); only the VM enforces `MAX_CALL_DEPTH = 16_384` (`vm.rs:19, 4490`). A recursive function that uses `match` (which isn't VM-compilable) aborts with `fatal runtime error: stack overflow` (exit 134), whereas the same recursion without `match` gets a clean error.
- [x] **EVL-02** `HIGH` ✅ — **`i128::MIN / -1` and `i128::MIN % -1` panic** (`eval_bin_div`, `eval.rs:4611`; `eval_bin_mod`, `eval.rs:4631`): "attempt to divide with overflow", exit 101. *Fix:* use `checked_div`/`checked_rem`, or promote to BigInt.
- [x] **EVL-03** `HIGH` — **Map string indexing only works inside VM-compiled functions.** `eval_index` converts the index with `as_i128()?` before matching `Value::Map`, which makes the Str branch at `2088-2095` unreachable (`eval.rs:2038`). The VM special-cases maps (`vm.rs:3957-3978`, `2309-2319`). So `m["a"]` at the top level errors with "expected Int, got Str" but works inside a `fn`. `m["a"] = 2` fails everywhere, while `m.a = 2` works.
- [x] **EVL-04** `HIGH` — **Set equality disagrees with set hashing.** `values_equal` says `GfElem(1) == Int(1)` and lets `Bytes` equal `Int`/`List` (`stdlib/mod.rs:243-248, 259-270, 274-295`), but `value_key_string` produces `gf:..` vs `i:1` and falls back to the display string for lists, tuples and closures (`mod.rs:440-468`). `Set ==` switches algorithm at length 8: pairwise below, hash keys above (`mod.rs:357-362`). Result: `small1 == small2` is true but `big1 == big2` is false. Every closure hashes to `"<closure>"`, so `inter`/`union` can collapse distinct closures or maps. *Fix:* a single structural canonical key, used everywhere.
- [x] **EVL-05** `MED` — **Cross-type comparison and arithmetic are permissive and asymmetric.** `1 == "1"` is false with no error, while `hex"01" == 1` is true. `true + 1 == 2`, `true * 5 == 5`, `true & 1 == 1`, `true ^ 2 == 1` (via `value_to_bigint`, `mod.rs:70-81`). But `true < 1` and `hex"01" < 2` raise errors (`compare_values`, `eval.rs:3838-3869`).
- [ ] **EVL-06** `MED` — **`Byte` coercion masks silently** (`as_u8`, `value.rs:231-250`): `Byte(300)` is `0x2c` and `Byte(-1)` is `0xff`, and `x: Byte = 300` passes `check`.
- [x] **EVL-07** `HIGH` — **The sampling contract for `<-$` is broken.** `bernoulli`, `cbd`, `discrete_gauss` and `laplace` sample immediately when called (`dist.rs:274-301`), while `uniform` returns a `Dist` descriptor. `eval_stmt_sample` then samples *from the result* (`eval.rs:1214-1226`). So `x <-$ bernoulli(0.5)` fails with "cannot sample uniformly from Bool", `<-$ cbd(2)` fails, and the docs example `[ <-$ cbd(2) | _ in 0..16 ]` (`docs/stdlib/distributions-and-rng.md:40`) fails. *Fix:* every sampler returns a descriptor.
- [ ] **EVL-08** `MED` — **Distribution parameters aren't validated.**
  - `bernoulli(2.0)` is accepted.
  - `cbd(-3)` casts the negative value to a huge `usize`, an effectively infinite loop (`dist.rs:190-197, 290-292`).
  - `discrete_gauss(-1)` and `laplace(0)` are accepted.
  - `sample_bigint_below` uses a biased modulo reduction (`dist.rs:168-177`).
  - `<-$` on an Int, Bool or Float silently falls back to uniform sampling.
- [x] **EVL-09** `MED` — **Division and modulo don't pair up.** `-7 / 2 == -3` truncates toward zero, but `-7 % 2 == 1` is Euclidean, so `(a/b)*b + a%b ≠ a`; also `-3 % -5 == 2`. *Fix:* pick floor or truncation for both, and document it.
- [x] **EVL-10** `MED` — **Slicing chooses between bits and bytes by a length heuristic** (`eval_slice`, `eval.rs:2126-2150`). On `hex"0102"`, both `[0..2]` and `[0..16]` give `0x0102`, while `[0..8]` gives `0x01`. *Fix:* explicit or type-directed bit vs byte slicing.
- [ ] **EVL-11** `MED` — **Map literal keys are stringified.** Bare identifier keys are literal names, not variable values, so `{x: 1}` keys on "x" even when `x = 7`. Keys sort lexicographically, so `"10" < "2"` (`eval.rs:1858-1872`).
- [ ] **EVL-12** `HIGH` — **`Pr[...]` turns errors into `false`** via `.as_bool().unwrap_or(false)` (`eval.rs:1941`). It is also a fixed, undocumented 1000-trial Monte Carlo run that consumes the PRNG (`eval.rs:1936-1947`).
- [ ] **EVL-13** `HIGH` ✅ — **`realizes` and `indiff` evaluate to `true` unconditionally** (`eval.rs:1770-1782`): `(1 realizes 2)` gives `true`. *Fix:* make them proof-only, and a runtime error otherwise.
- [ ] **EVL-14** `HIGH` — **`time`, `bigo` and `plot` silently do nothing outside a `bench`** (`eval.rs:1207`, `vm.rs:1305-1311`). *Fix:* make them an error or a lint outside `bench`.
- [x] **EVL-15** `MED` — **Shift and rotate semantics are inconsistent** (`eval.rs:4887-4964`):
  - An `Int` shift clamps the count to 127 and wraps: `1 << 127 == 1 << 128 == -2^127`, and `1 << -1 == -2^127`.
  - `BigInt << -1` casts the count to a huge `usize`, a possible OOM.
  - On a Byte, `<< -1` gives 0 but `>>> -1` gives `0x02`.
  - `hex"01" <<< -1` is a no-op.
  - Rotating an Int truncates it to u64.

  *Fix:* require non-negative, width-bounded counts and apply the same width rules everywhere.
- [x] **EVL-16** `MED` — **The tree-walker materializes ranges eagerly** (`range_to_vec`, `dist.rs:210-228`, via `eval.rs:1487-1489`), so `for i in 0..10^9` runs out of memory, while the VM has a lazy `RangeI64`. `--max-steps` doesn't bound memory.
- [x] **EVL-17** `MED` — **A failing `assert` re-evaluates its operands** to format the failure detail (`eval.rs:1267-1273`), repeating side effects such as RNG draws and calls.
- [ ] **EVL-18** `MED` — **The VM silently falls back to the tree-walker.** It can't compile `SetComp`, `Lambda`, `InlineSample`, `Prob`, `Realizes`, `Indiff` (`vm.rs:1700-1705`) or `Sample`, `Recv`, `Verify`, `Output`, `Deliver`, `Leak`, `Send`, `Yield`, `Abort`, `Match`, `StepRound` (`vm.rs:1312-1328`). `try_compile_fn` returns `None` and the whole function runs on the tree-walker, with no diagnostic and no recursion guard.
- [x] **EVL-19** `MED` — **Differential tests miss every divergence found here.** `vm_differential_tests.rs` and `stage_a_safety_tests.rs` don't cover map indexing, recursion, set equality, `<-$` samplers, or top-level vs in-function behavior. Two more suspected divergences, both unverified: `JumpIfLocalZero` with a Float local, and closures or builtins bypassing `MAX_CALL_DEPTH`.
- [x] **EVL-20** `LOW` — **`property` with `trials=0` silently runs 1 trial** (`eval.rs:795-796`).
- [ ] **EVL-21** `MED` — **A typo in `--device` silently becomes `Auto`** (`DeviceMode::from_str_lossy`, `gpu_kernels.rs:59-69`): `--device gu` runs on the CPU.
- [ ] **EVL-22** `MED` — **The GPU path isn't in the release build.** The real wgpu shaders sit behind the `gpu-wgpu` feature, which isn't a default (`proofoven-eval/Cargo.toml:10`, where default is `["parallel"]`), so the release build is CPU-only. `Stmt::Time` with `device=gpu` always forces the CPU (`runner.rs:210-215`). `merkle_root` and `batch_ec_mul` are CPU-only (`gpu_kernels.rs:2140-2165`). `assert_eq!` on lengths could panic (`gpu_kernels.rs:485, 1749`). *Fix:* be honest about capability in `doctor` and the docs.
- [ ] **EVL-23** `LOW` — **`Value::ModuleRef` is never constructed**, though it is listed in `type_name`.
- [ ] **EVL-24** `MED` — **`inter`/`union` always return a Set**, even for List inputs: `[1,2] inter [2,2]` gives `{2}` (`eval.rs:4984-5013`).
- [ ] **EVL-25** `MED` — **`tensor` and `after` both evaluate to a 2-tuple at runtime** (`eval.rs:2032`; the VM maps `After` to `Op::Tensor`, `vm.rs:1548`). *Fix:* make them proof-only.
- [ ] **EVL-26** `MED` — **All four `~=` operators are runtime equality** (`eval.rs:2029-2031`, `vm.rs:1545-1546`). *Fix:* make them proof-only (see PRF-21).
- [ ] **EVL-27** `LOW` — **`verify`, `assert` and `abort` fail through different channels**: `verify` and `abort` produce `ControlFlow::Abort`, `assert` produces `ControlFlow::Error`, and outside protocols they become errors with different prefixes. *Fix:* document the roles (`assert` for tests and checks, `verify` for protocol guards).
- [x] **EVL-28** `HIGH` ✅ — **`Z_q` and `Z_p` are fixed global domains, not "integers mod the variable `q`/`p`".**
  - `stdlib/mod.rs:696-697` binds `Z_q` to the Ristretto255 order (~2^252) and `Z_p` to the default field prime. A curve scope rebinds `Z_q` to that curve's order (`eval.rs:2796-2797`).
  - So `q = 11; e <-$ Z_q` samples a 76-digit number, and `p = 23; a <-$ Z_p` samples a 75-digit one. In textbook Diffie-Hellman the next line, `g^a mod p`, then fails with `exponent too large for non-modular pow` (spec 15 `fixtures/beginner/f4.oven`).
  - `x = 5; f <-$ Z_x` is `undefined identifier: Z_x` at runtime, while `check` reports 0 errors.

  *Fix:* `Z_<ident>` resolves `<ident>` in scope, so `Z_q` ≡ `Z(q)`. The global defaults become named constants (`Ristretto.Z_q`). A use of the default next to a user binding of `q` or `p` is an error with a fix-it. Do this together with G03/CHK-03.
- [x] **EVL-29** `HIGH` ✅ — **`x <-$ Z(n)` doesn't sample.** `b <-$ Z(23)` binds the descriptor `{__type: "ModRing", modulus: 23}`; only `uniform(Z(p))` samples (`20 (mod 23)`). *Fix:* part of the EVL-07 sampler contract: a ring or type used as a distribution means uniform over it, in every sampling position.

## G. Standard library (STD)

- [x] **STD-01** `HIGH` ✅ — **`Curve.P384` is wired to P-256**: `("P384", crypto::p256_namespace())` at `stdlib/mod.rs:689`, so `Curve.P384.order() == P256.order()` is true. `primitives.rs:1186-1213` advertises 384/192-bit security with `runtime_backed:false`. Guide 05:166, 169 tells users to switch to `Curve.P384` to get 192 bits. *Fix:* implement P-384, or make it an error.
- [x] **STD-02** `HIGH` ✅ — **`is_prime` is Miller–Rabin with the fixed bases 2..37** (`math.rs:100-150`), so the composites `318665857834031151167461` and `3317044064679887385961981` return true. It feeds `find_generator`, `is_primitive_root` and `TLP.setup`, and the docs claim "deterministic / Baillie-PSW" (`docs/stdlib/math-and-algebra.md:26`). *Fix:* BPSW, plus pseudoprime regression tests.
- [x] **STD-03** `HIGH` ✅ — **`min`/`max` compare through f64** (`math.rs:1687-1737`): `min([9007199254740993, 9007199254740992])` returns the larger value. *Fix:* exact comparison.
- [x] **STD-04** `HIGH` — **The iO public key contains the secret key.** `iO.sw_pke_keygen` puts `__obf_prf_key: k` into `pk` (`stdlib/frontier_advanced.oven:813-817`; Rust copy at `frontier.rs:1767-1775`), and `pk.__obf_prf_key == sk.prf_key`. The docs call it a concrete Sahai–Waters PKE (`docs/stdlib/advanced-encryption-and-obfuscation.md:203-209`).
- [x] **STD-05** `HIGH` ✅ — **`ZKP.extract` is the identity function** (`crypto.rs:5729`): `ZKP.extract(42)` gives 42. `ZKP.sim_prove` routes to `sigma_prove`, which needs a witness, instead of simulating (`self_hosted.rs:2705-2725`). The docs describe it as extraction (`zkp-and-commitments.md:31`). *Fix:* implement it, or raise an error.
- [x] **STD-06** `HIGH` — **`ElGamal.ThresholdExp.*` are mocks that depend on ambient variable names** (`crypto.rs:5591-5695`):
  - `encrypt_batch` returns `hash_set_elem` strings as both the ciphertext and the witness.
  - `rerand_mul` reads the session variables `InitSet` and `Y` (`5640-5641`), and `partial_dec_with_proof` reads `r` (`5669`).
  - `combine_dlog_small` returns `card` instead of computing a discrete log.

  They are presented as threshold ElGamal (`public-key-and-ec.md:236`, guide 03).
- [x] **STD-07** `HIGH` ✅ — **A modulus of 0 panics** in `poly_eval([1,2],3,0)`, `det(M,0)`, `rref(M,0)`, `inv(M,0)`, `mat_mul(A,B,0)` and `lagrange_interp([(0,1),(1,2)],5,0)` (`math.rs:1764-1770, 1915-1932`, plus the matrix paths).
- [x] **STD-08** `HIGH` ✅ — **`to_bytes_be`/`to_bytes_le` don't validate.** `to_bytes_be(1,-1)` panics with "capacity overflow". `to_bytes_be(-5,1)` gives `0x05`, discarding the sign. `to_bytes_be(0x1234,1)` gives `0x34`, silently truncating, and `to_bytes_be(1,0)` gives `0x` (`text_bytes.rs:288, 293`; `mod.rs:91-113`).
- [x] **STD-09** `HIGH` ✅ — **`xor_bytes` zero-pads the shorter operand**: `xor_bytes(hex"0102", hex"01")` gives `0x0103` (`text_bytes.rs:237-247`), which hides length bugs in OTP and MAC code. *Fix:* require equal lengths.
- [x] **STD-10** `MED` — **Byte and bit helpers accept bad sizes.** `from_bits([2, …])` masks with `&1` (`text_bytes.rs:323`). `chunks(xs, -1)` gives `[[1,2]]` (`:336`). `pad_10star(bs, -1)` casts to `usize::MAX` and nearly runs out of memory (`:378-385`).
- [x] **STD-11** `MED` — **`GF` masks wrong-degree polynomials and doesn't check irreducibility** (`math.rs:1314-1325`): `GF(8, 0x11b)` silently becomes `{deg:3, poly:11}`.
- [ ] **STD-12** `MED` — **`gf_mul` takes 2 arguments and reduces mod 256** (`math.rs:1739-1745`); the docs say 3 arguments with a field polynomial (`math-and-algebra.md:85`). `gf_mul(256,1)` gives 0.
- [x] **STD-13** `MED` — **RSA defaults are weak**: `RSA_DEFAULT_BITS=1024`, `RSA_MIN_BITS=512`, max 3072 (`pk_sym_extra.rs:110-112`), and `RSA_OAEP.keygen(512)` succeeds. The README labels it "SECURE (>=3072b)" (`docs/stdlib/README.md:73-74`).
- [ ] **STD-14** `MED` — **`Lattice.bkz` clamps silently.** The block size is clamped to 2–40 and tours to 64 (`proofoven-lattice/src/bkz.rs:187, 192`), but the result is still labelled `BKZ(64)`.
- [x] **STD-15** `MED` — **`ElGamal.keygen` with an unknown curve silently uses Ristretto255** (`elgamal.oven:7-19`, `self_hosted.rs:1363`); both `"foo"` and `"P384"` do.
- [ ] **STD-16** `LOW` — **`hist(samples, bins)` ignores `bins`** (`dist.rs:354-370`), although the docs promise binning (`distributions-and-rng.md:31`).
- [ ] **STD-17** `LOW` — **`sort` and `zip` don't validate.** `sort` of mixed types treats non-numerics as 0.0 (`math.rs:2119-2135`): `sort([1,"a"])` gives `["a",1]`. `zip` silently truncates.
- [x] **STD-18** `MED` — **`TLP.lock`/`TLP.trapdoor_unlock` accept any `phi_n`** (`frontier_modes.oven:111-169`): `phi + 2` round-trips through the "trapdoor".
- [x] **STD-19** `LOW` — **`Shamir.reconstruct([])` silently returns 0** (`self_hosted.rs:1479-1495`).
- [x] **STD-20** `MED` — **`BLS12_381.hash_to_g1` isn't RFC 9380** (`G1Affine::from_random_bytes(SHA256(msg))` plus cofactor clearing, `crypto.rs:1982-2018`), but the docs cite IETF BLS / RFC 9380 (`public-key-and-ec.md:110, 129-131`). *Fix:* implement RFC 9380, or relabel it as non-interoperable.
- [x] **STD-21** `MED` — **11 primitive metadata entries have `runtime_backed:false`**: AES256, SHA512, SHA3_512, MLDSA, P384, Ed25519, X25519, HKDF, Argon2id, Schnorr, ChaCha20Poly1305. None of them exists as a builtin, yet the README says "zero symbolic mocks remaining". *Fix:* implement them, or move them out of the registry into roadmap metadata.
- [ ] **STD-22** `MED` — **Documented namespaces are missing**: `std.sym.OTP` (`field 'sym' not found`), `std.oracle.ROM`, `std.pq.LWE`, `std.mpc.*`, `std.assump.*`, `std.pk.ElGamal`, `std.pk.Rabin` (README:68 and the import map at :139). See also STD-34.
- [ ] **STD-23** `MED` — **More docs/signature drift.** `classical-and-legacy.md:313` mentions CBC-PKCS7 and RSA-PKCS1v15, but only `AES_CBC_NoMAC`/`TextbookRSA` exist. The Rabin/GM/Paillier `keygen()` default is 64-bit, and the security matrix should say so.
- [x] **STD-24** `LOW` — **`ElGamal.ThresholdExp(curve, threshold)` ignores the threshold**: `(Curve.P256, "2-of-2")` gives the same result as `(Curve.P256, 2, 2)`.
- [x] **STD-25** `HIGH` — **Argument order differs across symmetric APIs** (`symmetric-encryption.md:298` even calls this out). *Fix:* one convention, with key first. **Decision (2026-12-28): this lands in the new Phase 11 Step 8b**, *after* the bit-exact Step 8 migration. Step 8b changes the order behind deprecated compatibility shims (`W_DEPRECATED_ARG_ORDER` for one release) and updates the parity baseline intentionally, with each changed signature listed in the commit.
  - **[Spec 15 review] A runtime shim can't detect the old order** when the swapped parameters have the same type. `AES128.encrypt(pt, key)` takes two `Byte[16]` values, so `(pt, key)` and `(key, pt)` look identical. The repo already has both: `parser_tests.rs:518` calls `AES128.encrypt(Hex(v.pt), Hex(v.k))`, and `phase4a_cli_tests.rs:350` calls `AES128.encrypt(k, pt)`, which today silently computes the wrong thing. Flipping the order in place would silently flip every existing caller.
  - **Required instead:** for every API whose reordered parameters share a type (AES128/256, SPECK, AES_CMAC, the CTR/CFB/OFB `data`/`key`/`iv` triple), the deprecation release makes **positional** calls an error (`E_AMBIGUOUS_ARG_ORDER`, with a fix-it to named arguments `key=`, `pt=`). The codemod rewrites each in-repo call site to named arguments, based on its *current* meaning. Key-first positional calls are allowed only in the release after that. `W_DEPRECATED_ARG_ORDER` remains only for APIs whose parameter types differ. Phase 11 role inference (§6.2) still handles user schemes in any order.

  | API | Argument order | Location |
  |---|---|---|
  | `AES128.encrypt` | `(pt, key)` | `crypto.rs:5294` |
  | `AES_CTR/CFB/OFB.encrypt` | `(data, key, iv)` | `aes_modes.oven:8, 37, 64` |
  | `AES_GCM.encrypt` | `(key, nonce, aad, pt)` | |
  | `ChaCha20.encrypt` | `(key, nonce, counter, data)` | |
  | `ChaCha20_Poly1305.encrypt` | `(key, nonce, aad, pt)` | |
  | `Ascon.encrypt` | `(key, nonce, aad, pt)` | |
  | `SPECK.encrypt` | `(key, pt)` | |
  | `AES_CMAC.mac` | `(key, msg)` | |
- [x] **STD-26** `MED` — **`ElGamal.keygen` returns `(sk, pk)`** (`elgamal.oven:7-18`); every other keygen (RSA, MLKEM, Rabin, GM, Paillier, ABE, FROST, iO) returns `(pk, sk)`. *Fix:* standardize on `(pk, sk)`. **Decision: in Phase 11 Step 8b.** Because the PKE contract (§4.1) expects `keygen -> (pk, sk)`, **ElGamal migrates to `scheme ElGamal` in Step 8b, not Step 8**, together with this fix and STD-15 (unknown curve). This avoids a stdlib scheme that fails its own inferred contract.
- [x] **STD-27** `HIGH` — **Every Layer-1 primitive exists twice**: as a Rust reference and as embedded `.oven`, for example `frontier.rs` vs `frontier_modes.oven`/`frontier_advanced.oven`. The namespace constructors are duplicated too (`crypto.rs:2351-2620` vs `self_hosted.rs:593-902`). `call_rust_reference` (`self_hosted.rs:1238`) has no CLI switch. *Fix:* pick one canonical implementation, or keep the other test-only with generated parity tests. **→ Vehicle: Phase 11 Step 8.** The `.oven` scheme declarations become canonical, the namespace tables are generated from them, and the Rust reference is `#[cfg(test)]` parity-only. Behavioural fixes to Layer-1 functions (STD-08, -09, -10, -13, -15, -18, -19, -24) land **after** Step 8, on the single implementation, so nothing is fixed twice.
- [x] **STD-28** `MED` — **Aliases with no distinction**:
  - `push`≡`append` (`math.rs:2092`), `diff`≡`set_diff`, `entropy`≡`shannon_entropy`.
  - `ROM`≡`RandomOracle` (`mod.rs:606-607`), `PrimeOrderGroup`≡`p256_namespace`.
  - `Ascon.seal/open`≡`encrypt/decrypt` (`pk_sym_extra.rs:1373, 1393`).
  - `SPECK.encrypt` dispatches by length to `encrypt_128_128` etc.
  - `ZKP.pedersen_commit/prove_ipa/verify_ipa`≡`SigmaBullets.*` (`self_hosted.rs:876-881`).

  **Phase 11:** during Step 8, aliases become `Ident = Expr` scheme members (`seal = encrypt`), recorded in one generated alias table. Removing an alias is a Step 8b breaking change with a deprecation warning.
- [x] **STD-29** `MED` — **There are two primitive registries**, `stdlib/meta.rs` (`PrimitiveMeta`) and `proofoven-ir/src/primitives.rs` (`PrimitiveInfo`), and both `ChaCha20Poly1305` and `ChaCha20_Poly1305` exist in `primitives.rs`. *Fix:* a single source of truth. **Phase 11:** Step 0.6 (`W_SCHEME_SHADOWS_STDLIB`) must query this single registry. Unify the registries in Wave 0, or at least make Step 0.6 depend only on `proofoven-ir/src/primitives.rs`.
- [ ] **STD-30** `LOW` — **Global and namespace copies duplicate each other**: `SHA256` vs `std.crypto.SHA256` vs `std.hash.SHA256`; `P256` vs `std.ec.P256` vs `Curve.P256`; and the static `Lattice` aliases (`lattice.rs:17-58`).
- [ ] **STD-31** `MED` — **The default prelude is bloated**: 11 frontier namespaces with 49 methods (iO, PathORAM, TraitorTracing, BroadcastEnc, IPFE, ABE, PuncturedPRF, …), plus classical and legacy primitives and about 60 `__l0_*` helpers. *Fix:* move them into opt-in packs such as `std.adv`, `std.educational` and `std.legacy`.
- [ ] **STD-32** `LOW` — **Set operations are duplicated**: `diff`/`set_diff`, `sym_diff`, and `is_subset` vs `<=`, as asserted equivalent in `set_ops_and_legacy_tests.rs`.
- [ ] **STD-33** `MED` — **Some primitives lack official test vectors**: SPECK, Ascon AEAD, MLKEM (FIPS 203), RSA-OAEP/PSS, X25519/Ed25519 if added. These passed: SHA-256/SHA3-256/BLAKE3("abc"), HMAC RFC 4231 cases 1–2, AES-CMAC RFC 4493, AES-128 FIPS-197, ChaCha20 and ChaCha20-Poly1305 RFC 8439, AES-GCM NIST, MD5/SHA1/CRC32/DES.
- [ ] **STD-34** `MED` — **ZK backends documented in guide 04 are missing.** `docs/guide/04-zkp-and-contracts.md:13-17` shows `import std.zk.{PLONK, SigmaBullets}` and names `Groth16`, `PLONK` and `FRI`, but `std.zk` contains only `SigmaBullets` and `ZKP` (✅ `oven eval 'std.zk'`). *Fix:* implement them, or remove them from the guide.

## H. Tooling: CLI, kitchen, plugins, trace, bench, estimate, LSP, editors, diagnostics (TOOL)

- [ ] **TOOL-01** `HIGH` — **`ProofOven.kitchen` accepts unknown keys, and many fields are dead.** There's no `deny_unknown_fields` (`kitchen.rs:25-158`): `[unknown_section]`, `totally_unknown_key` and `unknown_security_key` are all accepted, though bad *types* are rejected. These fields are parsed but never consumed:
  - [ ] `exec.property_trials` (`kitchen.rs:275-276`): with `property_trials=2`, properties still ran 1000 trials. **Phase 11:** wire it in. The precedence for generated properties is `@auto_test(trials)` › kitchen `exec.property_trials` › default 256.
  - [ ] `threads` (`kitchen.rs:269`)
  - [ ] `lint.ascii_only`, `lint.require_domain_sep`, `lint.warn_bigo_mismatch`
  - [ ] `solvers.timeout`, `solvers.max_memory`, `solvers.cache`, `solvers.tier2_packs`
  - [ ] `cook.bin.opt_level`, `cook.bin.target`, `cook.bin.constant_time`
  - [ ] `cook.lean.kernel_version`
  - [ ] `security.falsify_budget_secs` (it is resolved, but has no consumer and no CLI flag)
- [x] **TOOL-02** `HIGH` — **The `detector`/`attack_model` schema is unvalidated** (`plugin_registry.rs:440-560`).
  - `unknown_key=42`, `severity=123` and `require_verify="yes"` are accepted.
  - `severity="warning"` still exits with code 5 (`has_plugin_findings` ignores severity, `bake.rs:4635-4650`), contradicting the docs.
  - `ir_layer` passes through unvalidated (`layer_to_pillar`, `plugin_registry.rs:562-573`): `on totally_bogus_layer` reports the pillar `totally_bogus_layer`, and omitting `on` gives an empty pillar.
  - Every finding, including static `min_secparam` and substring `forbid` matches, is labelled "ATTACK FOUND & RE-EXECUTED WITHIN MODEL" (`plugin_registry.rs:173-190`).
  - The DSL has only 5 rules: `require_verify`, `require_replay_guard`, `min_secparam`, `forbid_admit`, `forbid` (`plugin_registry.rs:424-436`).

  *Fix:* validate keys, types, a severity enum and a layer enum. Honor warning severity, and label static findings honestly.
- [x] **TOOL-03** `HIGH` — **`--pillar sym|nt|bv` and `--sym-mode` ignore the user's file.**
  - `run_nt_audit_probe` uses a fixed N=90581, m=42, p=1019 (`bake.rs:3105-3240`).
  - `run_bv_audit_probe` checks a fixed `(x xor y) xor y != x` and `x+y==42` (`3249-3310`).
  - `run_sym_engines` runs fixed AES/Feistel/PRESENT/SPECK/ChaCha cases (`3851-3930`), always followed by `analyze_sbox("AES")` and `certify_aes_4round_active_sboxes` (`4603-4635`).
  - An empty file produces identical output, and `caesar.oven --pillar sym` reports `report: None` with no BRK-19. Classical attacks run only under `proto|all|reduction` (`bake.rs:4490-4565`), contradicting the guide 06 table.
  - `--certify-lrat` always certifies AES, whatever the file.

  *Fix:* lower the user's IR into these engines, or move the probes to `oven doctor` and fix the docs.
- [x] **TOOL-04** `MED` — **Invalid `property` trial counts silently default**: `trials=0` runs 1, while `trials="abc"`, a negative count, or an unknown argument runs 1000 (`parser.rs:3214-3247`). *Fix:* a parse error.
- [x] **TOOL-05** `MED` — **`oven sweep` treats failing conditions as passes.** `ok = eval_expr(...).is_ok()` (`runner.rs:446-520`), so `--expr '1 == 2' --runs 5` reports passed 5, failed 0. With no scenario and no `--expr`, every run passes (`runner.rs:488-494`). *Fix:* require Bool true, and error when there's no target.
- [x] **TOOL-06** `MED` — **`--plugin` is a single `Option<String>`** (`lib.rs:421`), so repeating it errors, although guide 06 says to repeat it. An unknown plugin ID exits 0 with `executed_strategies: []`. *Fix:* make it a `Vec<String>`, and error on unknown IDs.
- [x] **TOOL-07** `MED` — **`oven init --template nonsense` silently uses the protocol starter** (`compile.rs:90`), and the documented `pqc` template isn't implemented.
- [x] **TOOL-08** `MED` — **`cook` ignores flags that don't apply to the target**: `--to latex --certify --verify --verify-aeneas --entry Nope` exits 0 (`cook.rs:828-1030`). *Fix:* reject incompatible flag and target combinations.
- [x] **TOOL-09** `LOW` — **`trace` doesn't do what the docs promise.** `--break-on` runs the whole program and filters hits afterwards (`roast.rs:1029-1160, 1090-1115`); the docs say it "halts automatically". JSONL replay parses the file as `.oven` and fails with "undefined identifier: null".
- [x] **TOOL-10** `HIGH` — **The `oven` and `proofoven` binaries are identical** (`src/main.rs:1-3` and `src/bin/proofoven.rs:1-3` both call `run_cli()`, with two `[[bin]]` entries). *Fix:* keep one binary plus a symlink or alias.
- [x] **TOOL-11** `MED` — **Local `--json` flags duplicate the global `--format json`** on `resolve` and `verify-cert` (`lib.rs:236-237, 372-374` vs `lib.rs:93`).
- [x] **TOOL-12** `LOW` — **The certification flags combine confusingly.** In `bake`, `--no-lean` disables *all* certification unless a `--certify-*` flag is given; in `verify-artifact`, it only skips Lean (`bake.rs:787-796`).
- [x] **TOOL-13** `HIGH` — **Flags documented in `docs/cli/commands.md` and guide 06 don't exist in clap.** *Fix:* generate the docs from clap, and implement or remove each item below.
  - [x] `oven roast --inputs`
  - [x] `oven test --tier`, `--filter`, `--junit`
  - [x] `oven sweep --grid`, `--out`, `--threads`
  - [x] `oven bigo --target`, `--axes`, `--sweep`, `--latex` (only `--empirical` exists)
  - [x] `oven trace --dap-stdio`, `--scenario`, `--breakpoint`
  - [x] `oven bake --scenario`, `--falsify-budget`, `--maxdepth`, `--no-falsify`, `--hints`, `--watch`, `--tui`
  - [x] `oven bench --workloads`, `--compare`, `--out`
  - [x] `oven cook --overlay-trace`, `--release`
  - [x] `oven check --level`, `oven compile --level`
  - [x] `oven compile --emit rust` (only `ir|lean|all`, `compile.rs:270`)
  - [x] `oven doctor --json`
  - [x] Global `--cache-dir`, `--no-cache`, `--threads`, `--timeout`
  - [x] `oven fmt <paths...>`: the docs say plural, the code takes a single `<FILE>` (`lib.rs:172-181`)
  - [x] `oven workers warmup | recycle | clean-cache`: only `status|list` are accepted (`workers.rs:81-90`)
  - [x] `oven init --template pqc`
  - [x] `oven test`: the docs say `[<file.oven>]` is optional, but the code has `required=true` (`lib.rs:531`)
  - [x] Undocumented flags that do exist: `sweep --expr`, `trace --using`, `trace --save-trace`, `bake --no-lean`
- [ ] **TOOL-14** `HIGH` — **`trace --into-primitives` doesn't trace execution.** It scans the source text for `SHA256(`/`AES128(` and builds synthetic events from literal arguments only, falling back to a zero key and plaintext (`roast.rs:964-1024`, `1016-1022`). The events are appended after the runtime trace (`1090-1105`), calls with computed arguments or inside helpers are missed, and it splits lines on `//` even inside strings. *Fix:* instrument the evaluator, or drop the claim.
- [x] **TOOL-15** `HIGH` — **`oven estimate <file> --export-svg/--plot` always plots MLWE**: `build_plot_bundle("mlwe", None, …)` (`estimate.rs:719-724`), which produced `MLWE Classical Bit-Security Curve` for a DDH file.
- [x] **TOOL-16** `MED` — **`bench` output doesn't match the docs.**
  - The docs promise `p50`, `p95` and throughput, but `BenchOutcome` has only `ns_per_op` (`value.rs:62-69`, `render.rs:851-870`).
  - `plot()` ignores `title` and only renders an ASCII sparkline, with no SVG or PGFPlots (`runner.rs:403-444`), and it silently filters non-numeric values (`runner.rs:410`).
  - `time` silently stops after 500 ms once 10 or more iterations have run (`runner.rs:215-245`).
- [x] **TOOL-17** `HIGH` — **`bigo()` fabricates data when the target can't be measured.** `measure_target_ops` returns `size as u64` when the call fails (`runner.rs:337-395`), so `bigo(nonexistent_fn, vary=(n:1..16))` reports `O(n)` and exits 0. It only probes the hardcoded helpers `caesar_enc`, `vigenere_enc`, `feistel_enc` and `shamir_reconstruct`. Only `vary.first()` is read, and the variable's name is ignored (`runner.rs:284-290`). *Fix:* return an error and measure real calls.
- [x] **TOOL-18** `MED` — **`cook --style algpseudocode` is rejected**, although the docs and config list it; only `cryptocode|algorithm2e|alg2e|tikz` are accepted (`cook.rs:855-864`), and the `alg2e` alias is missing from `--help`.
- [x] **TOOL-19** `MED` — **The LSP docs overclaim** (`docs/cli/editors-and-lsp.md`). They claim tower-lsp, salsa, <50 ms incremental analysis, quick-fixes, code actions and DAP pairing.
  - The server is a 691-line hand-rolled JSON-RPC loop with neither dependency.
  - Its capabilities are only sync, hover, inlay hints and code lens (`lsp.rs:478-495`), with no `codeAction` handler.
  - Inlay hints come from text scanning (`lsp.rs:308-401`), and the VS Code setting `proofoven.lsp.inlayMath` is never read.
  - The `--stdio` flag is dead (`lib.rs:548-552`, `cmd_lsp(_stdio)` at `lsp.rs:664`).
  - **Phase 11 blocker:** Step 1 needs `textDocument/documentSymbol` (methods nested under their scheme), and Step 2 needs `textDocument/codeAction` ("Group into `scheme X`"). The server provides neither, so add both capabilities first (§J.4 G06).
- [x] **TOOL-20** `MED` — **The editor highlighters don't match the parser.** This affects `editors/vscode/syntaxes/oven.tmLanguage.json:325, 361`, `editors/neovim/syntax/oven.vim:14, 53`, `editors/git/ProofOven.sublime-syntax:315, 337` and `website/src/lib/oven-highlight.ts:52, 241`.
  - Missing from all four: `cohort`, `on_heal`, `law`, `properties`, `view`, `forbid`, `min_bits`, `synthesize`, `realizing`, `network`, `forward`, `inject`, `when`, `vary`, `size`, `into`, `as`, `max`. Vim is also missing `threshold`.
  - Highlighted but not real: `oracle_model` as a declaration, and `proof` as a top-level declaration.

  *Fix:* generate the keyword lists from the lexer and parser, with a parity test. **Phase 11:** add `is` (scheme heads only), the kind names, and shorthand method heads **to the generated keyword/context table** (§J.7), not by hand to four files. The Step 1 editor checks then run against the generated output.
- [x] **TOOL-21** `MED` — **The diagnostics reference has drifted from the code.**
  - Documented but never emitted: `E_ADEQ_QROM_CLASSICAL_INSPECT`, `E_LEAN_TERMINATION_UNPROVED`.
  - Only static baseline rows in `tui_attack.rs:212-225`, never emitted by a detector: `E_ZK_MISSING_RANGE_CHECK`, `E_ZK_WEAK_NULLIFIER`, `E_ZK_MERKLE_UNCHECKED`.
  - Emitted but undocumented: `E_LEAN_LRAT_NO_CNF` (`lean-bridge/src/emit.rs:2081`).

  *Fix:* a central code registry, plus a parity test against the docs. **Phase 11** adds about 25 codes (`E_SCHEME_*`, `W_SCHEME_*`, `E_NOT_INVERTIBLE`, `E_INVERSE_NOT_FOUND`, `E_SCHEME_ROUNDTRIP_FAILED`, `W_SCHEME_ROUNDTRIP_UNTESTABLE`). Register them in the Wave 0 registry, which also generates `docs/reference/diagnostics.md`.
- [x] **TOOL-22** `MED` — **Smaller CLI/docs drift**: the plural `fmt` paths, the `workers` actions, the `init` templates, and whether `test` requires a file (all listed under TOOL-13). `oven lsp --stdio` has no negation.
- [ ] **TOOL-23** `MED` — **`oven test` doesn't run the documented suites.** The docs describe NIST/RFC/Wycheproof KATs, differential checks, CST and LaTeX round-trips, Tri-Spectrum suites, and `--tier`/`--filter`/`--junit`. `cmd_test` just runs `parse_file_only` and then `run_tests` (`roast.rs:1308-1437`).
- [x] **TOOL-24** `LOW` — **The shipped binaries are stale.** At audit time, `release/oven` and `debug/oven` were older than the working tree's `bake.rs` (which has claim-gating at `bake.rs:2577-2680`). Rebuild before re-verifying any finding.

---

## I. Consolidation lists

### RED — merge redundant forms (one canonical form; others removed, or turned into a warning with a fix-it)
- [ ] **RED-01** `field F = e` → `const` (identical AST, `parser.rs:779-792`); the `field x =` statement form → plain assignment (`parser.rs:4486-4501`)
- [ ] **RED-02** `contract` → `zk_tx` (`parser.rs:369`)
- [x] **RED-03** `on heal(...)` → `on_heal(...)` (`fmt.rs:246-265`)
- [ ] **RED-04** `let x` ≡ `let mut x` ≡ `x =`: pick one, or implement real mutability
- [ ] **RED-05** `T[]` ≡ `T[*]` (both `len: None`)
- [x] **RED-06** `xor` ≡ `^^` ≡ `⊕`: drop `^^`
- [ ] **RED-07** `<- recv ch` ≡ `<- ch` (`parser.rs:4679-4686`): drop `recv`, or give it real receive semantics (PRO-15)
- [ ] **RED-08** `send expr to P` ≡ `A -> B: expr` (`eval.rs:1364-1381, 2981-2998`)
- [x] **RED-09** `print` vs `log`: merge, or make the trace/suppression difference explicit
- [ ] **RED-10** Two comprehension filter syntaxes (SYN-19) and two `while @` syntaxes (SYN-21)
- [ ] **RED-11** `detector` ≡ `attack_model` (same parser, `parser.rs:3154-3194`; same executor; they differ only in code prefix and default severity): merge into one, with an explicit `kind`
- [x] **RED-12** `lemma` vs `theorem` (PRF-22). **Resolved: keep both** with distinct semantics. A `lemma` is an auxiliary obligation (no `claim:`/`bound:` required) that must be proved at L3, or it makes every dependent theorem Underbaked. Phase 11 Step 7 emits `lemma <Scheme>_correct`.
- [x] **RED-13** `stat_tvd` ≡ `renyi`; `rewrite` ≡ `egg`; `agm_extract` ≡ `agm`; `ggm_extract` ≡ `ggm`
- [ ] **RED-14** Stdlib aliases (STD-28), duplicate implementations (STD-27), duplicate registries (STD-29), global and namespace copies (STD-30)
- [x] **RED-15** `oven` and `proofoven` binaries (TOOL-10); `--json` vs `--format json` (TOOL-11)
- [ ] **RED-16** `oracle` vs `stub`: they differ only in resolver metadata. Fold `oracle` into `stub`, or make it callable (DCL-20)
- [ ] **RED-17** `sbox`. **Resolved: keep it and fix DCL-12/13/14.** Phase 11 Tier B (§7.2) and Tier C (`y = sbox(x)` rows) key off `sbox` domains, and the cryptanalysis hooks use it. Folding it into `fn` would break both.

### REM — remove (or reject with `E_UNIMPLEMENTED` until implemented)
- [ ] **REM-01** The `forall`/`exists`/`∀`/`∃` reservations (SYN-16)
- [x] **REM-02** `impl` (DCL-10). **Changed by decision:** not removed. It parses, its body is no longer lowered, and it emits `W_IMPL_IGNORED` (Phase 11 Step 0). Removal is revisited after Phase 11.
- [ ] **REM-03** Protocol `channels`, scenario `network:` (PRO-09/19)
- [ ] **REM-04** Scenario `attack`/`steps`/`parties`, until they execute (PRO-09)
- [ ] **REM-05** `simulator … by synthesize`, unless it's wired in (PRO-12)
- [x] **REM-06** The tactics `qrom_o2h`, `tree_forking`, `induct`, `lean`, from the docs and the dead code (PRF-12)
- [x] **REM-07** `oracle_model` from the spec and highlighters (SYN-10, TOOL-20)
- [ ] **REM-08** The dead fields `Param.is_secparam`/`is_const` (DCL-26), `TypeAlias.params` (DCL-25), `Value::ModuleRef` (EVL-23)
- [ ] **REM-09** `--pillar sym|nt|bv` and `--sym-mode` as file analyses; move the probes to `doctor` (TOOL-03)
- [x] **REM-10** The fabricated fallback in `bigo` (TOOL-17) and the `estimate` placeholder plot (TOOL-15)

### DEM — demote to library or proof-only
- [ ] **DEM-01** `Pr[...]`: proof and specification notation only, not a runtime Monte Carlo (EVL-12)
- [ ] **DEM-02** `realizes`, `indiff`, `tensor`, `after`, and the four `~=` operators become proof-layer only, and are a runtime error in executable code (EVL-13/25/26)
- [ ] **DEM-03** `time`/`bigo`/`plot`: bench-only intrinsics, and an error elsewhere (EVL-14), or library calls
- [ ] **DEM-04** Frontier, classical and legacy primitives move to opt-in packs (STD-31)
- [ ] **DEM-05** `zk_tx`: keep it first-class only if circuit lowering ships; otherwise make it an `@circuit fn` plus predicates (PRO-17)
- [ ] **DEM-06** `by sim_synth` becomes CLI tooling only (PRF-26)
- [ ] **DEM-07** `struct`/`enum`: finish typed constructors and patterns (DCL-05/06), or document them honestly as dynamic records

### KEEP — first-class features judged worthwhile (still subject to their FIX items above)
`^` exponentiation, `xor`, `||` concat, `<-$`, `~>` hop chains, `~=_c`/`~=_s`/`===` (as proof operators), `Bits(n)`/`Word(n)`/`Bits(*)`, comprehensions, `|>`, named arguments and `using`, `level`, `stub` with constraints and laws, `algebra`, `import`/`module` (after the fixes), `test`/`property`/`bench` (each has a distinct purpose), `assert` (tests) vs `verify` (protocol guards), `cohort`/`on_heal`, `admit`, `game`/`assumption`/`reduction`/`theorem`, `scheme` with `is Kind` contracts (Phase 11), `^-1` / `inv(f)` (Phase 11), `sbox` (RED-17), `lemma` (RED-12), the trace primitives (`SHA256_trace`, `AES128_trace`, `ChaCha20_trace`, `NTT_trace`), the dudect CT suite, and the estimators (LWE/SD/MQ/LPN).

---

## J. Integration with Phase 11 (`specs/13-phase11-first-class-schemes/plan.md`)

Phase 11 changes the surface syntax (`scheme … is Kind`, shorthand methods, `Ident = Expr` members, `f^-1`, new attributes). This audit also changes syntax and semantics, so the two plans are merged into one: shared decisions, shared infrastructure, and one execution order. Spec 13 §0 mirrors this section.

### J.1 Decisions (2026-12-28)

| # | Decision | Affects |
|---|---|---|
| D1 | `impl` keeps parsing, but its body is **no longer lowered or typechecked**, and it emits `W_IMPL_IGNORED` pointing to `scheme … is Kind`. This lands in Phase 11 Step 0. | DCL-10, REM-02, the spec 13 §1 non-goal |
| D2 | Stdlib API normalization (key-first argument order, `keygen -> (pk, sk)`) is a **new Phase 11 Step 8b**, *after* the bit-exact Step 8 migration. It uses deprecated compatibility shims and updates the parity baseline intentionally. **ElGamal migrates in 8b.** | STD-25, STD-26, STD-15, spec 13 Step 8 |
| D3 | Precedence: **the parser is right; fix the docs.** | SYN-08 |
| D4 | Both specs are amended. Spec 13 §0 lists its amendments and points here. | — |
| D5 | Follows from Phase 11's needs: **keep `lemma`** (Step 7) and **keep `sbox`** (Tier B/C), and **implement `type` aliases** rather than removing them (scheme `TypeDecl` members and contract type comparison need them). | RED-12, RED-17, DCL-25 |
| D6 | Follows from Phase 11's needs: `0^lambda` is not implemented. `^` means exponentiation, or `^-1` inversion. | SYN-10 |
| D7 | Follows from Phase 11's needs: `^-1` becomes a **postfix inverse operator**, so `f^-1(x)` = `(f^-1)(x)`. | SYN-23 |

### J.2 Audit findings absorbed by Phase 11

| Audit finding | Absorbed by | Remaining audit-only scope |
|---|---|---|
| DCL-07 flat scheme namespace | Step 0.1–0.4 | Extend to `module`s using the shared mangler (J.7-1) |
| DCL-08 namespace maps miss member kinds | Step 0 (scheme `Map`) | Same map builder for modules (J.7-2) |
| DCL-09 scheme params unbound | Step 0.5, `E_SCHEME_INSTANTIATION_UNSUPPORTED` | Module params get the same treatment (`E_MODULE_INSTANTIATION_UNSUPPORTED`) |
| DCL-10 `impl` inert but lowered | Step 0 (D1) | — |
| DCL-11 scheme bounds are raw strings | Steps 1–2 (`is` kinds, contracts) | `E_SCHEME_UNKNOWN_KIND` (G02); algebra bounds (DCL-15) stay audit-only |
| DCL-04 duplicates | Step 0.7 `E_SCHEME_DUPLICATE_METHOD` | That code is a specialization of the general `E_DUPLICATE_DECL` pass (one implementation) |
| DCL-02 attribute registry | §3.3 attributes | The registry ships in Wave 0; Phase 11 attributes are *reserved* until their step lands |
| STD-27 / STD-28 / STD-29 | Step 8 | Layer-1 behaviour fixes run after Step 8, on the single implementation |
| STD-25 / STD-26 / STD-15 | Step 8b (D2) | — |
| TOOL-20 highlighter drift | Step 1 editor work | Done through the generated keyword table (J.7-6), not by hand |
| TOOL-21 diagnostics registry | Steps 2 and 9 (≈25 new codes) | The registry is built in Wave 0 |
| TOOL-19 LSP | Steps 1–2 (symbols, code action) | `documentSymbol` and `codeAction` must be built first (G06) |
| SYN-12 fmt | Step 1 legacy-bound rewrite | Token-based rewrite now; real CST formatter later |
| PRF-22 lemma semantics | Step 7 (`lemma <Scheme>_correct`) | — |
| CHK-03 annotations ignored | §1 headline example (`Z_26`) | G03 |

### J.3 Prerequisites for each Phase 11 step

| Phase 11 step | Must land first | Why |
|---|---|---|
| **Step 0** scoping | J.7-1 mangler, J.7-2 map builder, STD-29 single registry (or `primitives.rs` only), DCL-04 duplicate pass, TOOL-24 rebuild | One mangling scheme for modules, schemes and imports; Step 0.6 shadowing needs one registry |
| **Step 1** parser | SYN-01 terminator / no-statement-fallback rule (at least inside scheme bodies), SYN-04 attribute grammar (named args with list and arithmetic values), J.7-6 keyword table, SYN-23 postfix `^-1`, TOOL-19 `documentSymbol` | Shorthand members and `@roles(ct = ["c1","c2"])` need a strict grammar; `is` goes into the generated tables |
| **Step 2** kinds and contracts | J.7-3 signature table + TypeExpr canonicalizer (CHK-01 core, CHK-03, DCL-25), J.7-5 diagnostic registry, TOOL-19 `codeAction`, J.7-8 randomness detector | "Same-typed partner parameter" needs type equivalence (`Z_26`≡`Z(26)`, alias expansion) |
| **Step 3** auto-properties | CHK-06 (`oven test` lowers), CHK-02 strict call binding, EVL-04/EVL-05 strict equality, EVL-17, EVL-07 sampler contract, CHK-03 `Z_n` coercion, TOOL-01 `property_trials`, TOOL-04/EVL-20 trial validation | Otherwise properties pass vacuously: Unit-filled args, lax `==`, re-evaluated counterexamples |
| **Step 4** analyzers | — (coordinate fixtures with PRO-07 party isolation, which changes info-flow facts) | — |
| **Step 5** inverses A+B | STD-07 (`inv(M,0)` panic; fix in the same change), EVL-04 (inverse values need distinct keys), SYN-23, DCL-12/DCL-13 (sbox tables and arity) | Tier B tabulates sbox tables, which currently drop entries silently |
| **Step 6** Tier C | EVL-09 div/mod, EVL-10 explicit bit/byte slicing, EVL-15 width-bounded shift/rotate, EVL-16 lazy ranges, STD-10 `chunks`, STD-11 `GF`, a `reversed` builtin (G08), CHK-03 typed `Z(n)`/`Word(w)` arithmetic | The inversion rules assume well-defined word, ring and slice semantics |
| **Step 7** L3 certificates | PRF-01, PRF-16, PRF-17, PRF-18, PRF-19, PRF-22 closed (interim fail-closed, Wave 1'), **and spec 15 G-S1** (V3 certificate, Core uniform-translation/bijection lemmas) | Today an unproved lemma or theorem is trusted, the V2 bridge fabricates evidence, and `LeanWitnessV2` is accepted offline, so Step 7 would certify nothing |
| **Step 8** stdlib migration | STD-29, the parity harness | Bit-exact refactor; no behaviour change |
| **Step 8b** (new) | Step 8 | D2 |
| **Step 9** docs | J.7-5 and J.7-6 generators, TOOL-13 clap-generated CLI docs, SYN-08 (D3) | Docs are generated, not hand-maintained |

### J.4 Gaps in Phase 11 that the audit found

- [ ] **G01** `HIGH` — **`oven test` doesn't lower** (CHK-06), so Step 3's runner can't see `SchemeInfo` from `TypedIr`. *Fix:* make `analyze_scheme` a pure function over the AST **and** make `oven test`/`roast` lower and typecheck.
- [ ] **G02** `MED` — **There's no code for an unknown kind name.** `is Foo` or the legacy `scheme X: PrimeOrderGroup(lambda)` (accepted today, per the audit's `t19`) would be treated as a declared kind with no contract. *Fix:* `E_SCHEME_UNKNOWN_KIND` with did-you-mean suggestions. Also correct spec 13 §2/§3.1: `docs/guide/04-zkp-and-contracts.md:13` mentions `scheme Relation` **only in prose**. No code example and no legacy bound exist in the repo, so the legacy form has no in-repo users.
- [ ] **G03** `HIGH` ✅ — **`Z_n` annotations are ignored.** `fn e(c: Z_26, k: Z_26) -> Z_26: return c + k` gives `e(20,10) = 30`, and `uniform(Z_26)` gives a plain `Int`. Only `Z(26)` values wrap. The §1 headline example therefore isn't a cipher, and `decrypt = encrypt^-1` (Tier C) would have to reason over unbounded `Int`. *Fix:* type-directed coercion for `Z_n`/`Z(n)`/`F_p`/`Word(w)` parameters, returns and `uniform(...)` (CHK-03).
- [ ] **G04** `HIGH` — **The generated properties compare with lax `==`.** `hex"01" == 1` is true (EVL-05), so a `decrypt` that returns the wrong type can pass. *Fix:* generated asserts use a strict, type-and-value equality (J.7-7) until EVL-05 makes `==` strict.
- [ ] **G05** `MED` — **The generated property's shape must bind intermediates.** `assert` re-evaluates its operands on failure (EVL-17), so a probabilistic `encrypt` would report a *different* `ct` from the one that failed. *Fix:* use the shape `ct = S.encrypt(pt, k); out = S.decrypt(ct, k); assert(out == pt, …)`, and report the bound values (spec 13 §6.1 is amended).
- [ ] **G06** `MED` — **The LSP has neither `textDocument/documentSymbol` nor `textDocument/codeAction`** (`lsp.rs:478-495`), but Steps 1 and 2 rely on both.
- [ ] **G07** `LOW` — **`oven fmt` isn't CST-based** (SYN-12). *Fix:* implement the `: Bound` → `is Bound` rewrite as a token/span edit.
- [ ] **G08** `MED` — **`reversed(...)` doesn't exist** (no builtin found), but the §7.3 loop-inversion rule uses it. *Fix:* add a lazy `reversed(range)` builtin, with VM support, before Step 6.
- [ ] **G09** `HIGH` ✅ — **`f^-1(x)` misparses** (SYN-23).
- [ ] **G10** `HIGH` — **Missing arguments silently become `Unit`** (CHK-02). Then `decrypt(ct)` without `k` "works" until `k` is used. *Fix:* strict binding before Step 3, so the contract checks agree with runtime behaviour.
- [ ] **G11** `MED` — **The Phase 11 attributes are silently accepted today.** `@one_way`, `@inverse` and `@allow(<anything>)` all pass (audit `t15`). *Fix:* in the Wave 0 registry, give each a typed schema with status `reserved` (`E_UNIMPLEMENTED_ATTR` until its step lands). `@correctness(delta = 2^-128)` is evaluated as an **exact rational** (cf. PRF-19), and `@auto_test(trials)` must be an `Int > 0`.
- [ ] **G12** `MED` — **Type equivalence for the contract checks is undefined.** *Fix:* the canonicalizer (J.7-3) decides `Z_26`≡`Z(26)`, alias expansion, `Byte`≡`Bits(8)`?, and `Byte[*]` vs `Bytes`. Settle each `?` in Wave 2 and document it in the guide.
- [ ] **G13** `MED` — **Step 0 touches the same code as the import rework.** The Step 0 mangling interacts with `prefix_module_defs`/`rewrite_def_refs` (which skip `__m`-prefixed names) and with the DCL-16 import rework. *Fix:* one mangler (J.7-1), with DCL-16's static part done together with Step 0.
- [ ] **G14** `MED` — **Scheme bodies must not fall back to statement parsing** (SYN-01). *Fix:* an unknown member is `E_SCHEME_INVALID_MEMBER`, and an `Ident = Expr` member's LHS must be a bare identifier (SYN-02). A misspelled member (`encrpyt`) gets did-you-mean suggestions from the synonym table, both in `W_SCHEME_MISSING_*` and in `E_SCHEME_KIND_MISMATCH`.
- [ ] **G15** `HIGH` — **Step 7's soundness depends on prover fixes** PRF-01, PRF-16, PRF-17, PRF-18 and PRF-22. *Fix:* Step 7's `BijectiveSample` evidence must come **only from the deriver's output**, never from V2-bridge synthesis.
- [ ] **G16** `MED` — **ElGamal's `keygen -> (sk, pk)` violates the PKE contract** (STD-26), so it migrates in Step 8b (D2).
- [ ] **G17** `LOW` — **`inv` is overloaded four ways**: `inv(M, p)` (matrix), `inv(f)` (function), `x^-1`, and `mod_inv(a, p)`. *Fix:* keep dispatch by argument type, document it in one table, and fix the `p = 0` panic (STD-07) in Step 5.
- [ ] **G18** `LOW` — **Probabilistic detection uses a hardcoded list** (`<-$`, `uniform`, `__l0_rand_bytes`), which misses `bernoulli`, `cbd`, `discrete_gauss`, `laplace`, `choose` and RNG-consuming stdlib calls. *Fix:* the registry-driven randomness detector (J.7-8).
- [ ] **G19** `LOW` — **The Hash kind's "fixed output width" check must use the canonical declared type**, not the runtime value kind. Bits literals change representation at width 8 vs ≥16 (SYN-03).
- [ ] **G20** `LOW` — **Step 0's acceptance criterion ("bare `encrypt(...)` gives an unresolved-name error") needs a qualifier.** It is a *runtime* error until CHK-04 lands in Wave 2, and a static error after that.

### J.5 Do the audit's syntax changes fit Phase 11's grammar?

| Audit change | Phase 11 construct affected | Resolution |
|---|---|---|
| SYN-01 statement terminators | One-line shorthand bodies (`keygen() -> Z_26: <-$ uniform(Z_26)`) | A newline terminates. Single-line `:` bodies stay valid. Two members on one line is an error. |
| SYN-01 no statement fallback | Scheme body | `E_SCHEME_INVALID_MEMBER` (G14) |
| SYN-02 assignment targets | `decrypt = encrypt^-1` | Compatible: the LHS must be a bare identifier |
| SYN-04 attribute grammar | `@roles(msg = "pt", ct = ["c1","c2"])`, `@correctness(delta = 2^-128)` | The grammar must allow named arguments with constant expressions: strings, lists, arithmetic |
| SYN-08 precedence (D3) | `f^-1`, `x^-1` | Unaffected; plus postfix `^-1` (D7) |
| SYN-10 remove `0^lambda` (D6) | `^` | Compatible |
| SYN-11 fewer contextual keywords | New `is` | `is` stays contextual: valid only after the scheme name or params, an identifier everywhere else. It goes into the keyword table with that position rule |
| SYN-16 remove `forall`/`exists` | — | Compatible |
| RED-01 `field` → `const` | `ConstDecl` members | Use `const` only |
| RED-04 `let` / `let mut` | Tier C "straight-line `let` sequences" | Tier C works on assignments, whichever form survives |
| RED-05 `T[]` → `T[*]` | `Z_26[*]`, `Byte[*]` | Compatible |
| RED-06 drop `^^` | The Tier C `xor` row | Compatible |
| RED-12 / RED-17 (D5) | Step 7 `lemma`; Tier B `sbox` | Both kept |
| DCL-25 `type` aliases (D5) | `TypeDecl` members | Implemented |
| DCL-17 single `level` | Step 7 L3 gate | Compatible |
| DCL-10 `impl` (D1) | Non-goal | Amended |
| DEM-02 proof-only operators | `^-1` stays a runtime operator; generated properties must not use `===` | Compatible (G04 uses strict equality, not `===`) |
| EVL-05 strict `==` | Generated properties | Desirable (G04) |
| EVL-09 div/mod pairing | Tier C rejects `%` on `Int` | Compatible; the `Z(n)` path is unaffected |
| EVL-10 / EVL-15 | Tier C slicing and rotation inverses | Must land before Step 6 |
| STD-25 key-first order (D2) | §6.2 role inference | Unchanged; update the §6.2 example text after 8b |

### J.6 Unified execution order

Track A is the critical path; Track B runs in parallel from Wave 2 onward.

> **Amended for spec 15 (2026-12-28).** Spec 15 §8 inserts its fail-closed step (F1–F6) as **Wave 1'** and its proof slices as gated steps. The changes here:
> - **Dependency fixes**, found while reviewing this order:
>   - PRF-05, PRF-06 and PRO-05 need CHK-04 name resolution, so they move to Wave 2.
>   - The real fixes for PRF-14 and PRO-12 need PRO-07, PRO-13 and PRO-15, which were on Track B. They move into spec 15 slice 3, and those three PRO items move onto the critical path ahead of it.
>   - PRF-18's fix is insufficient (see its note).
> - **Superseded by spec 15:**
>   - PRF-01, -02, -14, -16, -17, -18, -21 and -22 are replaced by the V3 semantic certificate and linkage. Their regression fixtures stay.
>   - PRF-11a–k become tactic ports (spec 15 §5).
>   - PRO-12 and PRO-14 are absorbed into slice 3. PRO-07, PRO-13 and PRO-15 move off Track B as slice 3 prerequisites.

**Wave 0 — Foundations (no user-visible syntax change)**
- [x] J.7-5 diagnostic registry, plus the generated `docs/reference/diagnostics.md` (TOOL-21)
- [x] J.7-4 attribute registry and attribute grammar (DCL-02, DCL-03, SYN-04), with the Phase 11 attributes reserved (G11)
- [x] J.7-6 keyword/context table and generated highlighters (TOOL-20, SYN-16), with `is` reserved for scheme heads
- [x] J.7-1 qualified-name mangler and J.7-2 namespace-map builder
- [x] A single primitive registry (STD-29)
- [x] Rebuild the binaries, and copy the `/tmp/opencode/audit-*` and `/tmp/opencode/verify` repros into `tests/audit/` as fixtures (TOOL-24)
- [ ] **§K sweep tooling** (K.3): corpus harness and committed baseline, snippet tags, `@expect` manifests, codemod framework, `ci.yml`, and inline Rust programs moved into fixtures

**Wave 1' — Fail closed (spec 15 §6), P0 items that need no name resolution, stdlib security** (independent of syntax; may overlap Waves 0 and 2)
- [x] Spec 15 F1–F6:
  - F1: `BAKED` is reserved for V3 certificates; the interim best L3 verdict is PROOFED.
  - F2: adversary and oracle calls are effects in `game_lower`.
  - F3: tactics and claims without a checked precondition are `admit`. This covers PRF-11a–k, and PRF-14/PRO-12 for now.
  - F4: the linkage label.
  - F5: corruption coverage is derived from `threat`.
  - F6: `--level` applies the full rule set.
- [x] PRF-03, PRF-04, PRF-12, PRF-13, PRF-15, PRF-19, PRO-01 + PRF-09 (the structured threat grammar, needed by F5 and F6), DCL-22, TOOL-02, TOOL-03
- [x] Interim fail-closed for PRF-01, PRF-02, PRF-16, PRF-17, PRF-18 and PRF-22: no zero-hop or synthesized certificates, no fabricated V2 evidence, no offline `LeanWitnessV2`, and an unproved lemma makes its theorem Underbaked. Their full fix is spec 15 V3.
- [x] Rust-core stdlib items: STD-01, -02, -03, -04, -05, -06, -07, -13, -20, -21. *Layer-1 `.oven` behaviour fixes wait until after Step 8.*
- [ ] **§K:** a verdict re-baseline after F1–F6 (K.4-1; every BAKED → PROOFED change gets a reason), correctness-suite Category F green, the threat-v2 grammar designed from the corpus and codemodded (K.2), and `specs/15-…/tools/run_must_fail.sh` in CI.

**Wave 2 — Static-check core**
- [x] J.7-3 signature table and TypeExpr canonicalizer: CHK-01 core, CHK-03 (including `Z_n` coercion, G03), DCL-25, DCL-28, G12
- [x] CHK-02 strict binding · CHK-04 name and import resolution (static part of DCL-16) · DCL-04 duplicates · DCL-17 `level`
- [x] SYN-01/02/03 (terminators, declaration heads, assignment targets, literals)
- [x] CHK-06 `oven test`/`roast` lower and typecheck (G01)
- [x] EVL-04 canonical set keys · EVL-05 strict `==` / J.7-7 · EVL-01 · EVL-02 · EVL-03 · EVL-17 · EVL-28, EVL-29 (`Z_q`, `<-$ Z(n)`)
- [x] **After CHK-04:** PRF-05 (name-resolve and typecheck proof-body statements), PRF-06 (resolve assumptions, including parameters), PRO-05 (the `realizes` target must be a declared functionality)
- [x] **§K:** the `std.assump`/`std.pk`/`std.oracle` namespaces *before* CHK-04; the strictness checkpoint sweep across all corpora (K.6)

**Spec 15 slice 1** (after Wave 2 and Phase 11 Steps 0–1, gated by G-S1): Core IR, lowering and executor; fixed Lean semantics; ElGamal IND-CPA end to end. This is the go/no-go point for L3 certification (spec 15 §4.1, D13).

**Wave 3 — Phase 11 Steps 0 and 1**
- [x] Step 0, plus DCL-07/08/09 for modules, D1 (`impl`), and Step 0.6 against the unified registry
- [x] Step 1, plus SYN-23 postfix `^-1`, `E_SCHEME_INVALID_MEMBER`, `E_SCHEME_UNKNOWN_KIND` (parse side), the token-based fmt rewrite, and LSP `documentSymbol`

**Wave 4 — Phase 11 Steps 2 and 3**
- [x] Step 2 on the Wave 2 signature table, plus LSP `codeAction` and J.7-8. Each kind also lists its applicable notions (spec 15 §3.3).
- [x] Step 3 with the amended property shape (G04, G05), the trials precedence (TOOL-01), and the EVL-07 sampler contract
- [x] Spec 15: the `std.notions`/`std.assump` v1 library, and `claim: S is N` (D12, extending the `is` position rule)

**Spec 15 slices 2 → 3 → 4** (after Wave 4), with the tactic ports in spec 15 §5. **PRO-07** (party isolation), **PRO-13** (executable functionalities) and **PRO-15** (`send`/`recv` semantics) move off Track B and must land before slice 3. Slice 4 brings forward generic scheme instantiation (`HybridPKE(K: KEM, D: SymEnc)`), which ends `E_SCHEME_INSTANTIATION_UNSUPPORTED` for scheme-typed parameters.

**Wave 5 — Phase 11 Steps 4 and 5**
- [x] Step 4
- [x] Step 5, plus DCL-12/13 (sbox).

**Wave 6 — Tier C prerequisites, then Step 6**
- [x] EVL-09, EVL-10, EVL-15, EVL-16, STD-10, STD-11, the `reversed` builtin (G08)
- [x] Step 6

**Wave 7 — Phase 11 Step 7** (gated on Wave 1' PRF items, G15, **and on spec 15 G-S1**). Step 7's inverse lemmas are emitted as Core steps with Lean soundness lemmas (uniform translation / bijection) in the V3 certificate, not as V2 `BijectiveSample` chains.

> **Status (2026-12-29):** supported hand-written `SymEnc`/`BlockCipher`/`Codec` correctness obligations are discharged by `CoreV3Correct` certificates (`tests/phase11_wave7`, `verify-cert --both`); PKE/KEM/MAC/Sig lowering and per-step derived-inverse L3 lemmas remain explicit extension points (G15 stays open).

**Wave 8 — Stdlib**
- [x] Step 8 (bit-exact, no behaviour change)
- [x] Layer-1 behaviour fixes on the single implementation: STD-08, -09, -15, -18, -19, -24
- [x] Step 8b (D2): STD-25, STD-26, ElGamal migration, alias deprecations, plus the **8b codemods over every corpus** (K.6)

**Wave 9 — Docs and pruning**
- [x] Step 9 (docs generated from the registries; precedence docs per D3)
- [ ] **§K final content sweep:** the K.5 docs and website checklists to 100%; all generated artifacts on; published results regenerated
- [ ] The rest of P3: RED-*, REM-*, DEM-*, SYN-09/11/13–15/19–22, STD-22/23/30–34, TOOL-06–13/18/22

**Track B — independent of Phase 11** (parallel from Wave 2): the protocol/scenario/ZK DSL (PRO-02–04, PRO-06, PRO-08–11, PRO-16–26), tooling (TOOL-04/05/14–17/19/23), proof-DSL P2/P3 items (PRF-07, -08, -10, -20, -23–27), the remaining evaluator items (EVL-06, -08, -11–14, -18–27), and declarations (DCL-05, -06, -14–16, -18–21, -23, -24, -26, -27).

### J.7 Shared infrastructure (built once, used by both plans)

1. **Qualified-name mangler** (suggested `proofoven-ir/src/names.rs`). One function maps `(module path, scheme?, member)` to an internal name plus a display name (`MyShift.encrypt`). It replaces ad-hoc prefixes: the existing `__m<hash>_` import prefix and Phase 11's `__s<Scheme>__<method>` both become outputs of this function. eval `register_decls`, the VM function IDs, `lower.rs` and the import prefixer all use it, and diagnostics and LaTeX only ever show display names.
2. **Namespace-map builder.** One helper builds the runtime `Map` for modules and schemes, exporting every member kind: fn, const, type, sbox, stub, nested module or scheme, and alias members.
3. **Signature table and TypeExpr canonicalizer** (`proofoven-ir/src/types.rs`). It holds the canonical types: alias expansion, `Z_n`≡`Z(n)`, `F_p`, `Word(w)`, `Bits(n)`, arrays. The CHK-01 typechecker, the Phase 11 contract checks (Step 2), input generation (Step 3), inverse signatures (Step 5) and coercion (CHK-03) all use it. Scheme values are typed as records of method signatures, so `fn roundtrip(S, m, k)` can be typechecked later.
4. **Attribute registry.** Per attribute: name, valid targets, argument schema, and status (`active` / `reserved-until:<step>` / `deprecated`). Unknown attributes are errors.
5. **Diagnostic registry.** Per code: severity, category, emitting crate, and doc text. It generates `docs/reference/diagnostics.md`, and a parity test runs in CI.
6. **Keyword/context table.** Hard keywords, plus contextual keywords with their position rules (e.g. `is` → after a scheme head). It drives the lexer and parser helpers, all four highlighters, and guide 01 §2.
7. **Strict equality primitive** (type and value). Generated properties use it now; `==` becomes this after EVL-05.
8. **Randomness detector.** It is registry-driven: every builtin that consumes the RNG is tagged. Phase 11's probabilistic detection, the Hash-kind check, and info-flow all share it.

### J.8 Open decisions (2026-12-29)

The following items remain uncheckmarked in §A–I pending a user/product decision; none is silently accepted as done.

**Decided 2026-12-29 (user).** Each syntax change ships with a re-runnable codemod and a reviewed corpus-baseline diff (§K rule). Items stay unchecked until implemented.

| Item | Decision |
|---|---|
| SYN-11 | Small truly-reserved keyword set; all other heads are contextual and grammar-validated (usable as identifiers elsewhere). |
| SYN-15 | `{:}` is the empty Map literal; `{}` stays the empty Set. |
| SYN-21, RED-10 | Canonical `while c @ expected_iters(e)` and `[x \| x in xs if cond]`; the other spellings are errors with a codemod. |
| RED-01 | Top-level `field F = …` only declares a finite field; scalar constants use `const`; statement-level `field x =` removed. |
| RED-02 | `zk_tx` canonical; `contract` is a deprecated alias (warning), removed later. |
| RED-04 | Bare `x =` is the only binding form; `let`/`let mut` removed. |
| RED-05 | `T[*]` only; `T[]` is an error. |
| RED-07, RED-08 | `A -> B: e` and `<- ch` canonical; `recv` and `send … to` removed. |
| RED-11 | `detector` merged into `attack_model` with explicit `kind:`; `detector` is a deprecated alias. |
| RED-16 | `oracle` is a distinct, callable, query-counted declaration (counts feed `q_H`); `stub` stays uninterpreted-with-laws (DCL-20). |
| REM-01 | **Implement** bounded quantifiers `forall x in S: p` / `exists x in S: p` (and `∀`/`∃`) in predicates, `where` clauses and laws. |
| REM-03 | Scenario `network:` rejected (done, PRO-09 branch); protocol `channels` follow PRO-19. |
| REM-04 | Scenario `attack`/`steps`/`parties` execute (PRO-09). |
| REM-05, DEM-06 | **Wire** CEGIS simulator synthesis into proofs: `simulator … by synthesize` / `by sim_synth` synthesise a simulator during bake and the result is checked like a hand-written one (never trusted unchecked). |
| REM-09 | Backend probes (`--pillar sym\|nt\|bv`, `--sym-mode`) move to `oven doctor`; file commands deprecate the flags. |
| DEM-01 | Keep runtime Monte Carlo `Pr[...]` with a Bool event (done); confidence bounds/trial count under spec 16 EV-01. |
| DEM-02, DEM-03 | Keep as implemented: proof-only operators are runtime errors; `time`/`bigo`/`plot` are `bench`-only. |
| DEM-04 | Opt-in packs: frontier done (`import std.adv.<Name>`, STD-31); legacy and classical primitives move to `std.legacy.*` / `std.classical.*` imports likewise. |
| DEM-05 | `zk_tx` stays first-class; circuit lowering remains on the roadmap. |
| DEM-07 | Finish typed `struct`/`enum` constructors, field type checks and exhaustive patterns (DCL-05/06). |

- **SYN-11** — Contextual-keyword leakage into ordinary positions: adopt a smaller reserved-keyword set and grammar-validated contextual heads, or keep the current lenient contextual parsing.
- **SYN-15** — `{}` and lambda-body ambiguity (`{}` is always an empty Set; lambda block-vs-map heuristic): keep the heuristic, introduce an explicit empty-map literal, or restrict empty `{}` contexts.
- **SYN-21** — Two accepted `while` annotation spellings (`while c @ expected_iters(e)` vs `while c (@ expected_iters(e))`): pick one canonical spelling and migrate or reject the other.
- **RED-01** — `field F = e` vs `const`, and statement-level `field x =` vs assignment: deprecate/remove one form (codemod) or keep both.
- **RED-02** — `contract` vs `zk_tx`: merge to one keyword or keep `contract` as a deprecated alias.
- **RED-04** — `let x`, `let mut x`, and bare `x =` bindings: choose one canonical binding form and decide whether `mut` has real mutability semantics.
- **RED-05** — `T[]` vs `T[*]`: keep one array-star spelling or retain both as synonyms.
- **RED-07** — `<- recv ch` vs `<- ch`: drop `recv` or give receive explicit distinct semantics (ties into PRO-15).
- **RED-08** — `send expr to P` vs `A -> B: expr`: merge syntaxes or define distinct semantics.
- **RED-10** — Duplicate comprehension filters (`…, cond` vs `… if cond`) and duplicate `while @` syntaxes (SYN-21): pick canonical forms and codemod.
- **RED-11** — `detector` vs `attack_model`: merge into one declaration with an explicit `kind`, or define distinct execution roles.
- **RED-16** — `oracle` vs `stub`: fold `oracle` into `stub`, or make `oracle` callable and semantically distinct (ties into DCL-20).
- **REM-01** — Hard-keyword reservations `forall`/`exists`/`∀`/`∃` (SYN-16): remove the reservations or implement quantifiers.
- **REM-03** — Protocol `channels` and scenario `network:` (PRO-09/19): remove/reject or implement channel/network semantics.
- **REM-04** — Scenario `attack`/`steps`/`parties` until they execute (PRO-09): remove or implement scenario attack/step execution.
- **REM-05** — `simulator … by synthesize` unless wired in (PRO-12): remove the surface clause or wire CEGIS synthesis into proofs.
- **REM-09** — `--pillar sym|nt|bv` and `--sym-mode` as file analyses (TOOL-03): keep file-driven analyses or move the probes to `oven doctor`.
- **DEM-01** — `Pr[...]`: demote to proof/specification notation only rather than runtime Monte Carlo (EVL-12).
- **DEM-02** — `realizes`, `indiff`, `tensor`, `after`, and the four `~=` operators: make proof-layer only and a runtime error in executable code (EVL-13/25/26).
- **DEM-03** — `time`/`bigo`/`plot`: bench-only intrinsics (error elsewhere) or library calls (EVL-14).
- **DEM-04** — Frontier, classical, and legacy primitives: move to opt-in packs (STD-31).
- **DEM-05** — `zk_tx`: keep first-class only if circuit lowering ships; otherwise demote to `@circuit fn` plus predicates (PRO-17).
- **DEM-06** — `by sim_synth`: demote to CLI tooling only (PRF-26).
- **DEM-07** — `struct`/`enum`: finish typed constructors and patterns (DCL-05/06), or document them honestly as dynamic records.

## K. Sync sweeps: docs, website, test suite, benchmarks

Both plans change syntax, semantics, stdlib APIs and verdicts. This section makes sure every corpus that *shows* or *exercises* the language moves with those changes, and that it can't drift again.

**Rule (applies to every wave):** a change that alters syntax, semantics, a stdlib signature, or a verdict lands in **one change** together with:
1. Its codemod, if the rewrite is mechanical (K.3-4).
2. The migrated corpora: tests, benchmarks, stdlib `.oven`, Rust inline sources, docs, specs, website, editors.
3. The reviewed corpus-baseline diff (K.3-1).

Nothing ships with "docs to follow".

### K.1 Corpus inventory and baseline (2026-12-28, `release/oven` 11:20 build)

| Corpus | Location | Size | `oven check` baseline |
|---|---|---|---|
| Test programs | `tests/` (phase01 17, phase02_ergonomics 4, phase03a 4, phase03b 3, phase04 4, phase05 30, phase06 12, phase08 6, phase09 2, phase10_v2 12, lattice 9) | 103 `.oven` | 100 ok. Not ok: `phase05/ex04_bb84_qkd_mutant` and `ex17_signal_double_ratchet_mutant` (intentional mutants); `phase01/large_cases/lc02_psi_suite.oven` (`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`, **verify it's intentional**) |
| Benchmarks | `benchmarks/v2` (66, incl. `correctness_suite/cases/{strong,weak,broken,exotic,perturbations}`), `phase01_cross_tool` 5, `psi` 3, `symmetric` 1 | 75 `.oven` | 69 ok. Not ok: 5 intentional mutants (b13, d02, d04, e01, e02), plus `broken/b02b_vigenere_ind_eav_claim.oven`, which **fails to parse** at line 23 (`expected expression, found '*'`) although its header expects `bake -> BURNT` |
| Self-hosted stdlib | `compiler/crates/proofoven-eval/stdlib/*.oven` | 13 | 13 ok |
| Rust inline sources | `compiler/crates/*/tests/*.rs` with embedded `.oven` programs (raw strings) | 83 test files, 82 of them embedding `.oven` source | Not separately checked; extracted by the K.3-1 harness |
| Docs | `docs/` (README 3, guide 43, reference 1, stdlib 80 fenced `oven` blocks) | 29 `.md`, 127 blocks | 124 ok. Failing: `stdlib/assumptions.md:27` (`E_ADEQ_UNDECLARED_ASSUMPTION`), `stdlib/mpc-2pc-and-garbling.md:76, :113` (parse errors). Running every block: 11 runtime failures (undefined identifiers such as `mix_cols`, `SchnorrID`, `MultiRound_PSICA`, and fragments) |
| Specs | `specs/**/*.md` | 25 `.md`, ~32 blocks | 13 parse failures, mostly *planned* syntax (spec 01 ×6, 02 ×2, 03 ×2, 05 ×1, 13 ×2) |
| Website | `website/src`. Docs pages are rendered from `docs/` by `lib/content-plugin.ts`. Hand-maintained: `lib/keyword-reference.ts` (71 entries, 60 snippets), `lib/playground-presets.ts` (10 presets), `lib/stdlib-sources.ts` (embeds Layer-1 files), `lib/oven-highlight.ts`, `routes/index.tsx`, `components/{ToolsShowcase,AttackReportCards,TerminalOutputView,DiagnosticsTable,SecurityMatrixTable,SecurityBadge,SecurityProfileCard,KeywordModal,StdlibImplModal}.tsx`, `tests/oven-highlight.test.ts`, the WASM playground (built in `deploy-docs.yml`) | 40 ts/tsx | All 74 extracted snippets check, except `content-plugin.ts:797` (parse error) |
| Editors | 4 grammars + `editors/test/highlight.test.oven` | 5 | `highlight.test.oven` fails to parse (lines 38, 43). Tag it as `planned` if intentional |
| Published results | `benchmarks/v2/{RESULTS.md,results.json}`, `correctness_suite/{CORRECTNESS_REPORT.md,correctness_results.json}`, plus numbers quoted in website components | — | Regenerated, never hand-edited (K.4) |
| CI | `.github/workflows/` | 1 workflow | Only `deploy-docs.yml`. **No workflow runs `cargo test`, the corpus or the doctests**, so nothing gates merges (K.3-7) |

**Caveat:** "`check` ok" is weak evidence today, because the parser accepts almost anything (SYN-01/02/03) and there's no typechecker (CHK-01). Expect the failure count to **rise sharply in Wave 2**. That is intended, and the K.6 checkpoint sweeps absorb it.

### K.2 Which planned changes hit which corpora

The counts below are regex-based approximations from the audit scan. "n/f" means occurrences/files. The K.3-1 harness recomputes exact numbers from the AST.

| Planned change (ID) | tests | benchmarks | stdlib | Rust inline | docs | website | Migration |
|---|---|---|---|---|---|---|---|
| Strict imports (CHK-04): **missing `std.assump.*`** | 28 files | 38 files | — | 5 files | 4 files | 2 files | **Don't migrate the files. Implement `std.assump`** as the stdlib assumption registry (also satisfies PRF-06 and STD-22) **before** CHK-04. Same for `std.pk.ElGamal` (2/7/–/3/2/–), `std.oracle.ROM` (–/2/–/–/1/–), `std.cipher.AES128` (crate tests, 1) and `std.zk.PLONK` (docs, 1) |
| Structured threat grammar (PRO-01, PRF-09) | ~54 files | ~52 files | — | 21 files | 3 files | 5 files | **Design the grammar from the corpus:** there are 61 distinct strings, e.g. `chosen-plaintext adversary (PPT)` ×25, `malicious static (1-of-2, PPT)` ×20, `Mobile(threshold: 1)` ×14, `malicious static (1-of-2, PPT) in ROM(H)` ×8, `quantum pirate splitter (QPT, 1-to-2 piracy game)`. The grammar is a structured core (mode, adaptivity, class, t-of-n, idealized models) plus an optional free `label "…"`, with a table-driven codemod covering all 61 |
| Attribute registry (DCL-02) | expected_iters 144, latex 35, constant_time 14, allow 9, device 5, max_concurrency 3, circuit 2, concurrent 1, secret 1 (all corpora) | | | | | | Register every attribute in use. **Correction to DCL-02:** `@latex` *is* consumed (`proofoven-cli/src/cook.rs`), and `max_concurrency`/`concurrent`/`circuit` by `zk_detectors.rs`/`bake.rs`. `expected_iters` is consumed only by the parser; verify downstream use |
| Tactic tightening (PRF-11) | ~100/28 | 32/13 | — | 43/11 | 12/1 (guide 05) | — | **Re-baseline verdicts** (K.4-1) |
| `check_bound` (PRF-04) | 7/6 | 10/10 | — | 2/1 | 3/1 | 1/1 | Re-baseline |
| Game patches applied (PRF-13) | 13/3 | 16/4 | — | 1/1 | 5/1 | — | Re-baseline |
| Structured `refine` (PRF-07) | 21/21 | 22/22 | 11/11 | 35/9 | 5/1 | 2/2 | Codemod: key validation |
| Unproved `lemma` → Underbaked (PRF-22) | 67/12 | 10/6 | — | 14/6 | 5/1 | — | Re-baseline; add the missing lemma proofs |
| `realizes`/`indiff` obligations (PRF-14, DEM-02) | 27/12 | 23/12 | — | 26/11 | 7/3 | 4/2 | Re-baseline; add simulator proofs, or downgrade the expectation |
| `Pr[...]` proof-only (DEM-01) | 58/8 | 4/4 | — | — | 1/1 | — | Audit each use (executable vs proof context) |
| `time`/`bigo`/`plot` bench-only (DEM-03, EVL-14) | 25/11 | 9/4 | — | — | 5/1 | — | Move into `bench` blocks |
| `field` → `const` (RED-01) | 7/2 | 1/1 | — | 12/2 | 6/3 | — | Codemod |
| `print`/`log` (RED-09) | 30/9 (log) | — | — | 2/2 | 3/1 | 2/1 | Codemod after the RED-09 decision |
| `let mut` (RED-04) | — | — | — | 18/8 | — | — | Codemod after the RED-04 decision |
| Comprehension comma filter (RED-10) | 2/2 | — | — | — | 2/2 | — | Codemod → `if` |
| `on heal` → `on_heal`, `<- recv`, `send…to`, `while (@…)` (RED-03/07/08/10) | — | — | — | 1–3 each | — | 2/1 | Codemod |
| `impl` → `W_IMPL_IGNORED` (D1) | — | — | — | 6/6 | — | — | Update the Rust test expectations |
| Scenario `attack`/`steps` (REM-04, PRO-09) | 3/2 | 2/2 | — | 3/2 | 1/1 | 4/1 | Implement, or rewrite as `test` blocks |
| `expect:` evaluated (PRO-08) | 13/5 | 3/3 | — | — | 1/1 | — | Non-`no_abort` expects will start being evaluated, so re-run and fix |
| `output (…)` (PRO-11) | 2/2 | 1/1 (`a11`) | — | — | 1/1 (guide 03:155) | — | Re-check once fixed |
| `forall`/`exists` (REM-01) | — | 1/1 | — | — | — | — | Rename identifiers |
| `oracle_model` (REM-07) | — | — | — | — | — | 2/1 (keyword-reference) | Remove (editors: generated) |
| `decreases` (DCL-22) | 4/1 | — | — | 1/1 | 2/1 | 1/1 | Real measures now checked |
| Width-suffix overflow (SYN-03) | 262/9 | 36/4 | — | 2/1 | 1/1 | 5/1 | Error on overflow; fix the offenders |
| `^-1` postfix (SYN-23) | 28/6 | 1/1 | — | 3/1 | 5/4 | — | Golden test: semantics unchanged for field elements |
| `zk_tx` (PRO-02/17) | 4/3 | 1/1 | — | 17/5 | 4/2 | 1/1 | Predicate-only `require` |
| `struct`/`enum` (DCL-05/06) | 12/7 | — | — | 7/6 | 4/2 | — | Strict constructors |
| `type` aliases (DCL-25) | 4/4 | 6/6 | — | 5/3 | 3/2 | — | Now substituted |
| `sbox` tables (DCL-12) | 4/2 | 2/1 | — | 1/1 | — | — | Re-check KATs |
| `Curve.P384` becomes real (STD-01) | 12/12 | 11/11 | 5/5 | 4/2 | 2/1 | — | Expected values and bit levels change |
| `gf_mul` signature (STD-12) | 50/2 | 36/2 | — | 22/2 | — | — | Codemod |
| `xor_bytes` length-strict (STD-09) | 16/3 | 15/3 | 54/7 | 2/1 | 5/2 | — | Fix the unequal-length callers |
| `to_bytes_be/le` validation (STD-08) | 19/8 | 3/2 | 76/6 | — | 3/2 | — | Fix negative or overflowing callers |
| Key-first argument order (STD-25, Step 8b) | `AES_CTR/CFB/OFB` 3/1 | 3/2 | `AES128.encrypt` 14/2 | 14/6 | 16/5 | 3/2 | Codemod (Step 8b) |
| `ElGamal.keygen -> (pk, sk)` (STD-26, Step 8b) | 3/2 | 5/4 | — | 1/1 | 2/1 | — | Codemod: swap the destructuring |
| Alias removals (STD-28) | 193/32 | 33/15 | 114/7 | 18/13 | 6/3 | 112/7 | Deprecate first; codemod in Step 8b |
| `ZKP.extract`/`sim_prove` (STD-05), `ThresholdExp` (STD-06) | 4/2, 5/2 | 8/4, 6/6 | — | — | 2/1, 1/1 | 1/1 | Behaviour change |
| `<-$ bernoulli/cbd/…` (EVL-07) | — | — | — | — | 3/2 | — | Fix the docs examples (`distributions-and-rng.md:40`) |
| `scheme` / `is` (Phase 11) | — | 2/2 | — | 2/2 | 2/1 | — | Add docs, presets, fixtures (K.5) |
| `level` single per file (DCL-17) | 102/102 | 61/61 | 13/13 | 166/33 | 15/4 | — | Check for duplicates |

### K.3 Sweep tooling (built in Wave 0)

1. **Corpus harness** (`scripts/corpus_sweep` plus a `cargo test` wrapper).
   - Enumerates every corpus in K.1, including the `.oven` programs embedded in Rust tests, fenced blocks in `docs/` and `specs/`, and website snippets and presets.
   - Runs `check`, `test`, `roast` or `bake` according to each item's manifest (K.3-3).
   - Writes a JSON report and diffs it against a committed baseline (`tests/corpus/baseline.json`). Any unreviewed diff fails CI.
   - Also emits the exact version of the K.2 usage table, computed from the AST rather than regexes.
2. **Snippet tags** for docs, website and specs, as fence info strings:
   - ```` ```oven ```` must `check` and `roast` cleanly.
   - ```` ```oven fragment ```` only needs to parse as a statement or expression sequence.
   - ```` ```oven expect-error=E_CODE ````
   - ```` ```oven output ```` is followed by an expected-output block.
   - ```` ```oven planned ```` is not yet implemented: excluded from runs, but listed in the report and must reference a spec item.

   The default in `docs/` is the strict form; the default in `specs/` is `planned`. Website presets and keyword snippets use the same tags in their data files.
3. **Machine-readable expectations.** Each test or benchmark `.oven` gets a manifest header, e.g. `// @expect check=ok test=pass bake=BAKED codes=[BRK-19]`, or a sidecar `expect.toml`. This replaces the free-text `// Expected: …` comments and the hardcoded tables in `benchmarks/v2/correctness_suite/run_correctness_suite.py` (`:315-350`), which then reads the manifests.
4. **Codemods**, as `oven fmt --migrate <rule>`: token/span-based (not string heuristics; SYN-12), idempotent, each with golden tests. They run over **all** corpora, including the Rust raw-string sources and the docs and website snippets.
   - Planned rules: `field→const`, `contract→zk_tx`, `on-heal`, `xor-caret`, `array-star`, `recv-arrow`, `send-arrow`, `comp-if`, `while-annot`, `scheme-is` (legacy bound → `is`), `threat-v2` (table-driven from K.2), `arg-order-8b`, `elgamal-keygen-8b`, `alias-8b`, `gf_mul-3arg`.
5. **Move large inline Rust test programs into fixture files** (`compiler/crates/*/tests/fixtures/*.oven`) wherever a test embeds more than ~20 lines of `.oven`. That makes them visible to the harness, `fmt` and codemods, and cuts the drift surface across the 83 files.
6. **Generated website and docs artifacts** (no hand maintenance):
   - `keyword-reference.ts` keyword data, from the J.7-6 table, with curated prose kept in a separate data file.
   - `oven-highlight.ts` and the editor grammars (J.7-6).
   - The `DiagnosticsTable` data and `docs/reference/diagnostics.md`, from J.7-5.
   - `docs/cli/commands.md`, from clap (TOOL-13).
   - The stdlib API tables and namespace map in `docs/stdlib/*`, from the registry (STD-21/22/29).
   - `SecurityMatrixTable`/`SecurityBadge`/`SecurityProfileCard` data and the README security matrix, from the primitive registry (security level, `runtime_backed`, toy/legacy status).
   - The canned CLI outputs in `ToolsShowcase.tsx`, `AttackReportCards.tsx`, `TerminalOutputView`, `routes/index.tsx` and `docs/guide/*`: **produced by running the real CLI** (a script that records them), never typed by hand.
7. **CI workflow** (new `.github/workflows/ci.yml`):
   - `cargo test --workspace`
   - The corpus harness against its baseline
   - Docs and website snippet doctests
   - The three editor grammar checks
   - `website: bun run test`
   - A WASM-playground smoke test that runs all 10 presets on the `proofoven-wasm` build
   - The J.7 parity tests

### K.4 Test-suite and benchmark sweep

1. **Verdict re-baseline after each Wave 1' prover fix**, and once more when spec 15 F1 turns every remaining BAKED into PROOFED until V3 lands. Many fixtures that expect `BAKED` rely on label-only tactics (K.2). This includes the whole `correctness_suite` Category A ("test PASS + bake BAKED"). For **each** fixture whose verdict changes, record one of three classifications in `CORRECTNESS_REPORT.md`:
   - **(a)** The proof is sound but under-specified: add the game bodies, reduction or lemma proofs so it bakes again.
   - **(b)** The fixture asserted something the tool can't justify: change the expectation (`UNDERBAKED`/`BURNT`) and explain why.
   - **(c)** The new check has a bug: fix the compiler.

   Never flip an expectation without a classification.
2. **Known fixture defects to fix during the sweep:**
   - `strong/a06_elgamal_ddh.oven` (and every case doing the same): `import std.assump.DDH` points at a missing namespace (K.2), and `algebra G : PrimeOrderGroup(lambda)` is a raw bound (DCL-15).
   - `strong/a11_traitor_tracing_broadcast.oven:37`: `output (…)` misparses (PRO-11).
   - `benchmarks/psi/psi_ca.oven`: the scenario fails at runtime with "rejection sampling timed out for L.RoundUpdate" (PRO-10).
   - `broken/b02b_vigenere_ind_eav_claim.oven`: parse error at line 23.
   - `tests/phase01/large_cases/lc02_psi_suite.oven`: `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`; confirm it is intended.
   - `editors/test/highlight.test.oven`: parse errors at lines 38 and 43; tag as `planned` or fix.
3. **Add a "Category F: Must Not Bake" set** to the correctness suite, built from the audit's red-team fixtures (`t_no_proof`, `np2`, `t_realizes_indiff`, `t_badevent`, `t_hcoeff`, `t_agm`, `t_indiff_fakesim`, `t_sloppy`, `t_stat_bypass`, `t_perf_bypass`, `t_cb_max`, …). Expected: never `BAKED`.
4. **Stdlib behaviour changes** (STD-01 P-384, STD-02 `is_prime`, STD-05, STD-06, STD-08, STD-09, STD-12, STD-13, Step 8b): update the affected fixtures, and **recompute expected values from official test vectors or independent references**. Never re-snapshot from the new output.
5. **Rust tests that assert a bug.** The harness flags tests whose assertions encode lenient behaviour: `impl` lowering, `Unit` argument binding, lax `==`, alias equivalence (`set_ops_and_legacy_tests.rs`), `0^…` parsing, `Pr[...]` swallowing errors, and fabricated `bigo` data. Rewrite each to assert the new behaviour. Extend `vm_differential_tests.rs` with the EVL-19 divergences.
6. **Coverage matrix.** Generated from the J.7-6 keyword table and the stdlib registry: every keyword, contextual keyword, operator, attribute, tactic and builtin needs ≥1 positive fixture and ≥1 negative fixture (an expected diagnostic). Anything that is documented but has zero corpus uses (e.g. `contract`, the unimplemented tactics) is a candidate for REM/DEM.
7. **Regenerate the published results** after Waves 1, 4, 8 and 9: `RESULTS.md`, `results.json`, `CORRECTNESS_REPORT.md`, `correctness_results.json`. Website and docs pages that quote numbers read them from these files.

### K.5 Docs and website sweep

**Docs: per-file checklist.** This covers guide 01–06, the 14 `docs/stdlib/*` files, `docs/reference/*` (5), `docs/cli/*` (3), `docs/README.md` and the root `README.md`.

- [ ] Every `oven` block is tagged (K.3-2) and passes the doctest.
- [ ] Every syntax statement matches the parser: keyword and contextual-keyword lists (including `is`), the precedence table (D3, with the postfix `^-1` row), literal forms (SYN-03), attributes (registry), and statement and member grammar (SYN-01, G14).
- [ ] Every builtin, signature, CLI flag and diagnostic code mentioned exists. Generated tables replace prose lists.
- [ ] Every **capability or verification claim** matches the implementation. Known mismatches:
  - "strictly typed" / "dependent-lite … typechecker" (CHK-05).
  - "decreases-checked recursion" (DCL-22).
  - "lossless formatter" (SYN-12).
  - "tower-lsp + salsa, quick-fixes" (TOOL-19).
  - "zero symbolic mocks" (STD-21).
  - "R1CS/PLONKish lowering" (PRO-17).
  - "Baillie-PSW" (STD-02).
  - "RFC 9380" (STD-20).
  - "P-384 → 192 bits" (STD-01).
  - "RSA SECURE ≥3072b" (STD-13).
  - Guide 05:593 defines `BAKED` as "zero `admit`, Lean 4 kernel verified, `#print axioms` clean, Gate 5 non-vacuity passed", but `✓ BAKED` is currently produced for a theorem with no proof (PRF-01). Either the definition becomes true (P0) or the text changes.
- [ ] Known per-file defects:
  - **Guide 01:** the precedence table (`:99-116`), §2 keyword list, §5 type inference, `///` doc comments.
  - **Guide 02:** the Phase 11 "Schemes" section; the `aes128_encrypt` acceptance example.
  - **Guide 03:** §5 scenario features, `output (a, b)` (`:155`), the `where` example (`:334-341`), `--seed` precedence.
  - **Guide 04:** the R1CS lowering claim (`:83-87`); PLONK/Groth16/FRI (`:13-17`, STD-34); the `scheme Relation` prose.
  - **Guide 05:** the tactic list (`:42-47, 277, 428`), P-384 (`:166, 169`), `bad_event using`, the `BAKED` definition (`:593`).
  - **Guide 06:** the pillar table, repeated `--plugin`, bench `p50`/`p95`, `--break-on`, the scenario-in-trace example.
  - **`stdlib/README.md`:** the import map (`:68`, `:139`) and the security matrix (`:73-74`).
  - **`distributions-and-rng.md`:** `:31` (`hist` bins), `:40` (the `cbd` example).
  - **`math-and-algebra.md`:** `:26` (`is_prime`), `:85` (`gf_mul`).
  - **`public-key-and-ec.md`:** `:110, 129-131` (BLS), `:236` (`ThresholdExp`), `:241` (ElGamal order).
  - **`symmetric-encryption.md`:** `:298` (argument order).
  - **`classical-and-legacy.md`:** `:313`.
  - **`advanced-encryption-and-obfuscation.md`:** `:187, 203-209` (iO PKE).
  - **`zkp-and-commitments.md`:** `:31` (`extract`).
  - **`assumptions.md`:** `:27` (failing block; also document `std.assump`).
  - **`mpc-2pc-and-garbling.md`:** `:76, 113` (parse errors).
  - **`reference/diagnostics.md`:** TOOL-21 and `:117`.
  - **`cli/commands.md`:** TOOL-13. **`cli/editors-and-lsp.md`:** TOOL-19. **`cli/pantry-and-kitchen.md`:** the TOOL-01 dead keys.
- [ ] Specs:
  - `specs/01-language-and-ir/grammar-and-proof-dsl.md` (precedence `:54-71`, keyword list, `oracle_model`).
  - `specs/SPEC.md` ("dependent-lite …" claim).
  - Tag the 13 failing spec blocks as `planned`, with their spec item, or update them.
  - `specs/ROADMAP.md`: add Phase 11 and this plan (spec 14).

**Website checklist:**

- [ ] `lib/content-plugin.ts`: confirm the route and slug mapping picks up new or renamed docs pages (the Schemes section, the `std.assump` page), and fix its embedded snippet at `:797` (parse error).
- [ ] `lib/keyword-reference.ts` (71 entries): switch to data generated from J.7-6. Remove `oracle_model`, and add `is`, the kind names and the missing contextual keywords (TOOL-20). `KeywordModal.tsx` then reads the generated data.
- [ ] `lib/playground-presets.ts` (10 presets): doctest them in CI against the WASM build. Update them for every syntax and API change (Step 8b argument order, ElGamal keygen, threat-v2, `std.assump`). Re-verify the verdict each preset shows, e.g. `elgamal-proof` "Bake L2 + Lean", after the PRF fixes. Add a `scheme` preset (Phase 11).
- [ ] `components/ToolsShowcase.tsx`, `AttackReportCards.tsx`, `TerminalOutputView.tsx`, `routes/index.tsx`: replace the canned output with recorded real runs (K.3-6). Verify or remove the marketing claims:
  - `ToolsShowcase.tsx:122`: "L3 certified proofs … 152/152 verified rewrite rules … 20/20 soundness mutants".
  - Static plugin findings labelled "RE-EXECUTED" (TOOL-02).
- [ ] `lib/stdlib-sources.ts` (`:24, :29`): the label "Layer 1 · Self-Hosted .oven (**L3 Certified**)". Verify that the Layer-1 modules are actually L3-certified, or relabel them. After Step 8 this file embeds the canonical scheme sources.
- [ ] `components/DiagnosticsTable.tsx`, `SecurityMatrixTable.tsx`, `SecurityBadge.tsx`, `SecurityProfileCard.tsx`, `StdlibImplModal.tsx`: switch to generated data (K.3-6).
- [ ] `lib/oven-highlight.ts` and `tests/oven-highlight.test.ts`: generated grammar, plus a parity test.
- [ ] `SearchModal` index and `lib/navigation.ts`: rebuild them and update entries for added or removed pages.
- [ ] `deploy-docs.yml`: deploy only after `ci.yml` passes on the same commit.

**Editors:** generated grammars (J.7-6); `editors/test/highlight.test.oven` tagged; the three checks run in CI.

### K.6 Placement in the unified waves (§J.6)

| Wave | Sweep work |
|---|---|
| 0 | Build K.3 (harness, tags, manifests, codemod framework, `ci.yml`). Commit the K.1 baseline. Tag all existing snippets. Move the large inline Rust programs into fixtures. Copy the audit repros into `tests/audit/` and Category F |
| 1' | After spec 15 F1–F6 and each PRF fix: verdict re-baseline (K.4-1); `specs/15-…/tools/run_must_fail.sh` in CI. Category F goes green. Design the threat-v2 grammar from the 61-string inventory and run its codemod over all corpora. Regenerate results |
| 2 | Implement the `std.assump` / `std.pk` / `std.oracle` namespaces **before** CHK-04. **Strictness checkpoint sweep:** fix or tag every new `check` failure across all corpora (expect a large jump). Run the `field→const`, `comp-if` and `on-heal` codemods. Fix the width-suffix offenders |
| 3–4 | Phase 11 syntax: `scheme-is` codemod; the Schemes docs section; a scheme preset; the `is` keyword added to the generated keyword and highlight data; fixtures for every new diagnostic (spec 13 §8) |
| 5–6 | Inverse and Tier C docs examples tagged and doctested; the acceptance corpus as fixtures |
| 7 | Step 7 fixtures. Re-baseline the L3 verdicts of every scheme fixture |
| 8 | Step 8 parity fixtures. Layer-1 behaviour-fix re-baseline (K.4-4). **Step 8b codemods** (`arg-order-8b`, `elgamal-keygen-8b`, `alias-8b`, `gf_mul-3arg`) over all corpora, including Rust inline sources, docs and website. Regenerate results |
| Spec 15 slices | Each slice adds its must-pass program and must-fail mutants as fixtures. Re-baseline the L3 files whose tactics were just ported (spec 15 §5) from PROOFED back to BAKED, with reasons |
| 9 | **Final content sweep:** the K.5 checklists to 100%; all generated artifacts switched on; zero hand-written verdict output on the website; regenerate all published results; `ROADMAP.md` updated |

**Exit criteria for the sweeps:**
- The corpus report has 0 unclassified failures and 0 untagged snippets.
- Every `planned` snippet references a spec item.
- Every K.5 checkbox is ticked.
- The K.4-6 coverage matrix is complete.
- `ci.yml` is required for merges and for `deploy-docs.yml`.

---

## Exit criteria for Phase 12

1. Every P0 item is closed, each with a regression fixture under `tests/` or `benchmarks/v2/correctness_suite/cases/` that previously reproduced the bug.
2. A "soundness red-team" suite, built from every BAKED-but-false fixture in section A **plus spec 15 `fixtures/must_fail/`**, runs in CI and expects no `BAKED` verdicts. A 100% `oven mutate` kill rate on the built-in suites does not count toward this; today it is 100% while all nine spec 15 fixtures bake.
3. `oven check` rejects every program listed in CHK-01, DCL-01/04/05/28, SYN-01/02/03 and PRO-02/03.
4. These parity tests are in CI: docs↔clap flags, docs↔diagnostic registry, highlighters↔lexer/parser keywords, stdlib docs↔registry, AST walker↔VM differential tests (EVL-19).
5. No parsed field is left without a consumer: write a lint or test that walks the AST types and asserts every field is read downstream, or annotate the field as intentionally metadata-only.
6. The Phase 11 acceptance criteria (spec 13 §5, §8) pass, with every J.4 gap closed and every J.3 prerequisite landed before the step that needs it.
7. The §K sweep exit criteria hold: corpus report clean and classified, every snippet tagged, K.5 checklists complete, `ci.yml` gating merges and deploys.
