# Reference Tool Study: Tamarin Prover (including SAPIC+)

- **Pinned / target reference version:** Tamarin Prover `1.12.0` (with Maude up to `3.5.1`; prior stable milestones `1.8.0` and `1.10.0` noted where features landed).
- **Upstream repository:** `https://github.com/tamarin-prover/tamarin-prover`
- **License:** GNU General Public License v3.0 (`GPL-3.0`). Must be invoked strictly as an external subprocess; never vendor, link, or copy upstream Haskell/Maude source into MIT-licensed ProofOven.
- **Primary references verified:**
  - Simon Meier, *Advancing Automated Security Protocol Verification*, Doctoral Thesis, ETH Zurich, Diss. ETH No. 20742, 2013 (`research/meier2013_advancing_automated_security_protocol_verification.pdf`, DOI: `10.3929/ethz-a-009790675`), Part II (Chapters 7–9).
  - Simon Meier, Benedikt Schmidt, Cas Cremers, David Basin, *The TAMARIN Prover for the Symbolic Analysis of Security Protocols*, CAV 2013.
  - Benedikt Schmidt, Simon Meier, Cas Cremers, David Basin, *Automated Analysis of Diffie-Hellman Protocols and Advanced Security Properties*, IEEE CSF 2012.
  - David Basin, Jannik Dreier, Ralf Sasse, *Automated Symbolic Proofs of Observational Equivalence*, ACM CCS 2015.
  - Jannik Dreier, Lucca Hirschi, Saša Radomirović, Ralf Sasse, *Automated Unbounded Verification of Stateful Cryptographic Protocols with Exclusive OR*, IEEE CSF 2018.
  - Vincent Cheval, Charlie Jacomme, Steve Kremer, Robert Künnemann, *SAPIC+: Protocol Verifiers of the World, Unite!*, USENIX Security 2022.
  - Nadim Kobeissi, *Stop Calling Them Provers: The Case for Calling ProVerif and Tamarin Symbolic Protocol Analyzers*, IACR ePrint 2026/2683; `tamarin-prover` issues/PRs `#915`, `#917`, `#932`, `#944`, `#961`, `#974`, `#984`, `#788`, `#324`.

---

## 1. Semantics

In Tamarin (`research/meier2013_advancing_automated_security_protocol_verification.pdf`, Chapter 7), a security protocol and its execution environment are defined over an order-sorted term algebra and a labeled multiset rewriting (MSR) transition system:

- **Messages & term algebra:** Order-sorted terms $T_\Sigma(\mathit{FN} \cup \mathit{PN} \cup V)$ over top sort `msg` with two incomparable subsorts `fresh` ($\mathit{FN}$, freshly generated nonces/keys, denoted `~x`) and `pub` ($\mathit{PN}$, public names/constants, denoted `$x`), plus temporal sort `temp` (`#i`, domain $\mathbb{Q}$ in the thesis / discrete indices of trace positions). Function symbols $\Sigma$ are interpreted modulo an equational theory $E$ (decomposed into convergent rewrite rules $R$ modulo AC axioms $\mathit{AX}$).
- **State:** A finite multiset $S \in G^\sharp$ of ground facts partitioned into **linear facts** (consumed once per rule application, enabling faithful non-monotonic mutable state) and **persistent facts** (prefixed `!`, never removed once produced).
- **Protocol:** A finite set $P$ of labeled multiset rewriting rules $l \xrightarrow{[a]} r$, where $l$ (premises), $a$ (action facts), and $r$ (conclusions) are lists of facts satisfying freshness/well-formedness invariants (`MSR1`–`MSR3`, `P1`–`P2`: no `Fr` in conclusions, no fresh names not originating from `Fr` or premises, no `K`/`Out` in protocol premises, no `K`/`In` in protocol conclusions). Built-in rule $\mathsf{Fresh} := [] \xrightarrow{[]} [\mathsf{Fr}(x{:}\mathit{fresh})]$ generates globally unique fresh values (each $\mathsf{Fr}(n)$ instance fires at most once per trace).
- **Adversary (Dolev–Yao):** Modeled uniformly as a fixed set of message-deduction MSR rules $\mathit{MD}_\Sigma$ over the special facts `Out(x)` (linear, protocol sends), `In(x)` (linear, protocol receives), and `!K(x)` (persistent adversary knowledge), with action `K(x)` logged on adversary sends (`K(x) --[K(x)]-> In(x)`): the adversary intercepts all `Out`, synthesizes arbitrary `pub` constants and fresh `Fr` nonces, applies any public function $f \in \Sigma$ to known terms, and injects any known term via `In`. Active compromise capabilities (long-term key reveal, ephemeral key reveal, session key reveal, eCK corruptions) are encoded explicitly as additional protocol rules logging reveal action facts.
- **Trace:** A finite sequence $[A_1, \dots, A_n]$ of sets of ground action facts emitted along a valid rewriting path $\emptyset^\sharp \xRightarrow{A_1}_{P \cup \mathit{MD}_\Sigma, E} S_1 \dots \xRightarrow{A_n} S_n$ where each `Fr(x)` is instantiated uniquely.
- **Properties:** Closed two-sorted first-order trace formulas over action atoms `F(t)@i`, timepoint ordering `i < j`, timepoint equality `i = j`, and term equality `t1 = t2` (modulo $E$), evaluated under:
  - **Validity (`all-traces`):** $P \cup \mathit{MD}_\Sigma \models^\forall_E (\bigwedge \alpha_i) \Rightarrow \phi$ (every trace satisfying all restrictions $\alpha_i$ satisfies $\phi$).
  - **Satisfiability (`exists-trace`):** $P \cup \mathit{MD}_\Sigma \models^\exists_E (\bigwedge \alpha_i) \wedge \chi$ (there exists a trace satisfying all restrictions and $\chi$; used for reachability/executability sanity checks).
  - **Observational equivalence (`--diff`):** Biprocess/bi-system equivalence between LHS and RHS projections of `diff(t1, t2)` terms via dependency-graph isomorphism (Basin–Dreier–Sasse, CCS 2015), a sound over-approximation of trace equivalence.
- **SAPIC+ frontend semantics:** Stateful applied $\pi$-calculus (processes with parallel composition `!P`, `in`/`out`, `new`, `if`/`then`/`else`, `event`, mutable state cells `insert`/`lookup`/`delete`, `lock`/`unlock`, `diff(M, N)`). Compiled by Tamarin's integrated SAPIC+ frontend into Tamarin MSR rules, ProVerif `.pv`, or DeepSec input (Cheval–Jacomme–Kremer–Künnemann, USENIX Security 2022).

---

## 2. Logic and Verification Algorithm

- **Dependency graphs & normal forms (`meier2013`, Ch. 8):** Executions are represented as **dependency graphs** (generalizing strand spaces to MSR), restricted to *normal-form* dependency graphs where the adversary performs no redundant deductions and message-deduction rules are split into construction (`KU` / $K^\uparrow$) and deconstruction (`KD` / $K^\downarrow$) rules exploiting the **Finite Variant Property (FVP)** of $R$ modulo $\mathit{AX}$ (computed via Maude).
- **Goal-directed backwards constraint solving:** To prove validity (`all-traces`) of $\phi$, Tamarin negates $\phi$ and searches for a normal-form dependency graph solving the constraint system $\{\alpha_1, \dots, \alpha_n, \lambda_1, \dots, \lambda_l, \neg\phi\}$. To prove `exists-trace` of $\chi$, it searches for a solution to $\{\alpha_1, \dots, \alpha_n, \lambda_1, \dots, \lambda_l, \chi\}$.
  - **Constraint-reduction rules:** Partitioned into *contradiction rules* (close branch), *simplification rules* (eagerly saturated, including $E$-unification via Maude), and *case-distinction rules* (branch on rule origin of premises, deconstruction chains, `KU` origins, disjunctions).
  - **Precomputed case distinctions ("raw sources" and "refined sources"):** Up-front backwards partial evaluation computes all finite source cases for every protocol premise and every constructor `KU(f(...))`, using a greedy feedback-vertex set ("loop breakers") on the fact-flow graph to guarantee precomputation terminates. When deconstruction chains cannot be resolved in precomputation, Tamarin reports **partial deconstructions**, which the user resolves via `[sources]` lemmas (inductive typing invariants) or `--auto-sources`.
  - **Trace induction (`use_induction`):** Induction over trace length using the `last(#i)` atom to designate the final timepoint of a minimal counterexample, assuming the induction hypothesis holds on the strict prefix. Safety restrictions do not need to weaken the induction hypothesis (see §6 for the 2026 soundness defect here).
  - **Search strategy & heuristics / tactics:** Iterative deepening / priority-ranked goal selection (`--heuristic=S|s|C|c|I|i|O|o`), external Python oracle scripts (`--oraclename`), or the built-in declarative **tactics** DSL (added in `1.8.0`). An interactive web GUI allows manual proof construction and inspection of non-terminating search trees.
  - **Diff-mode (`--diff`):** Generates a mirror-system constraint problem (`Observational_equivalence`) proving that every normal-form dependency graph on LHS has a mirrored graph on RHS (and vice versa) with indistinguishable observable actions.

---

## 3. Trusted Base and Soundness

- **What is in Tamarin's trusted computing base (TCB):**
  1. **Haskell implementation of Tamarin** (~tens of thousands of LoC): parser, wellformedness checker, variant precomputation, constraint solver, induction-hypothesis generator, diff-mode mirror generator, and reuse-lemma dependency tracker.
  2. **Maude rewriting engine** (external binary, up to `3.5.1` in Tamarin `1.12.0`): performs $E$-unification, AC matching, and finite-variant computation. Bugs or version mismatches in Maude directly affect soundness.
  3. **SAPIC+ translation pipeline** (when `.spthy` uses `process:` / `export:`): translation from stateful applied $\pi$-calculus to MSR rules (and export to ProVerif / DeepSec).
  4. **User-supplied `restriction`s (formerly `axiom`s):** Unverified assumptions that filter traces. An inconsistent or overly strong restriction makes every `all-traces` lemma vacuously verified.
  5. **ProofOven's `.oven` → `.spthy` translator** (when ProofOven invokes Tamarin as a reference engine).
- **How soundness is argued (and NOT mechanized):**
  - Core MSR constraint-solving theory, DH normal forms, diff-mode, XOR, and SAPIC+ translations have **pen-and-paper soundness proofs** in peer-reviewed venues (Meier's 2013 thesis, CSF 2012, CCS 2015, CSF 2018, USENIX 2022).
  - **Not machine-checked:** Unlike `scyther-proof` (Part I of Meier's thesis, which generated Isabelle/HOL proof scripts), **Tamarin does not emit independently checkable proof certificates**. Checking a saved proof replays the same internal Haskell constraint solver (highlighted in `tamarin-prover` issue `#984` and Kobeissi's ePrint 2026/2683).
  - **Soundness of counterexamples:** Every solved constraint system in trace mode corresponds to a concrete dependency graph / trace modulo $E$ (barring bugs in Maude/constraints/restrictions). In `--diff` mode, however, diff-equivalence is strictly stronger than observational equivalence, so a `falsified` diff trace can be a *false attack* (the two sides may still be observationally equivalent via a non-mirrored execution).

---

## 4. Expressibility and Limits

| Capability | Tamarin Support | Limits / Caveats |
|---|---|---|
| **Equational theories** | Arbitrary user-defined **subterm-convergent** rewrite rules; built-ins: `diffie-hellman` (abelian exponent group + inverse), `bilinear-pairing`, `multiset`, `xor` (AC + cancellation, CSF 2018), `natural-numbers` (since `1.8.0`), `symmetric-encryption`, `asymmetric-encryption`, `signing`, `revealing-signing`, `hashing`, `locations-report`, `reliable-channel`, `dest-pairing`, `dest-symmetric-encryption`, etc. | Non-subterm-convergent user equations break FVP / completeness and trigger warnings (added in `1.10.0`). Built-in DH models exponent multiplication (`*`, `inv`, `1`) but **not** DH group multiplication ($\circledast$) or exponent addition ($+$) simultaneously (`meier2013`, p. 84). Combining `xor` + `diffie-hellman` + complex state frequently causes variant blow-up or non-termination. |
| **Mutable state & loops** | **First-class** via linear facts (`St(...)`) and trace induction (`use_induction`). Supports unbounded sessions, unbounded loops, non-monotonic state (revocation, TPM/HSM registers, ratchets, keyservers). | Loops often require manual inductive invariants (`[reuse]`, `[use_induction]`) or custom tactics/oracles to terminate; iterated hash chains of arbitrary jump length $n$ (e.g., lossy TESLA Scheme 2, `meier2013` §9.3.2) can still fail to terminate. |
| **Trace vs. observational equivalence** | Full two-sorted FO trace properties (`all-traces`, `exists-trace`, guarded formulas). Observational equivalence via `--diff` (`diff(L, R)` biprocesses). | `--diff` checks **diff-equivalence** (isomorphic rule traces), which is sound for observational equivalence but incomplete (cannot prove equivalences requiring different control flow on LHS vs RHS, and false attacks can arise). |
| **Probabilities & computational bounds** | **None.** Purely symbolic Dolev–Yao model; no probabilities, bit-lengths, query budgets, concrete advantage, or IND-CPA/PRF reductions. | Cannot model birthday bounds, guessing probability, small-subgroup bias (except symbolically modeled), or timing side channels. |
| **Quantum / post-quantum** | **No native quantum model.** Post-quantum primitives (KEMs, signatures) can only be modeled symbolically as black-box constructors/destructors (no QROM, superposition queries, or quantum states). | Model gap for any quantum-specific security notion; must map to `MODEL-GAP` in ProofOven. |

---

## 5. Exact Verbatim Status Strings & Exit / Reporting Semantics

From Tamarin's CLI (`tamarin-prover --prove <file>.spthy`, `research/meier2013_advancing_automated_security_protocol_verification.pdf` Fig. 9.1, official Tamarin manual, and `tamarin-prover` v1.8–1.12 output):

### 5.1 Per-lemma Summary Block

Tamarin prints a final block introduced by:
```text
==============================================================================
summary of summaries:

analyzed: <path/to/file.spthy>

  processing time: <N.NN>s
```
*(In older versions like 0.8.x in Meier's thesis Fig. 9.1, the header was `summary of the analysis:`; in modern Tamarin 1.8–1.12, it is `summary of summaries:`.)*

Each lemma line has the exact verbatim form:

| Verbatim Output Pattern | Quantifier / Mode | Meaning | ProofOven §1.1 Mapping |
|---|---|---|---|
| `<lemma> (all-traces): verified (<N> steps)` | `all-traces` | Complete closed proof tree; property holds on all traces (modulo restrictions, wellformedness, TCB). | `PROVED` (only if zero wellformedness warnings AND sanity/reachability lemmas pass) |
| `<lemma> (exists-trace): verified (<N> steps)` | `exists-trace` | Found concrete trace witnessing the existential formula. | Sanity/executability check PASS (not a security proof on its own) |
| `<lemma> (all-traces): falsified - found trace (<N> steps)` | `all-traces` | Concrete counterexample trace found violating the property. | Candidate `BURNT` → **must pass ProofOven native replay**; if replay fails → `REPLAY-FAILED` |
| `<lemma> (exists-trace): falsified - no trace found (<N> steps)` | `exists-trace` | Proof tree closed with no trace satisfying the existential claim (protocol/event unreachable!). | `MODEL-ILLFORMED` (vacuity / unexecutability failure) |
| `<lemma> (<quant>): analysis incomplete (<N> steps)` | either | Proof search hit bound (`--stop-on-trace`, interactive `sorry`, step/depth limit, or incomplete proof script). | `UNKNOWN(INCONCLUSIVE(analysis incomplete))` |
| `Observational_equivalence : verified (<N> steps)` | `--diff` | Diff-equivalence proved between LHS and RHS (`RHS`/`LHS` lemmas also appear in `--diff` summaries). | `PROVED` (for observational equivalence, subject to zero warnings & symmetry check) |
| `Observational_equivalence : falsified - found trace (<N> steps)` | `--diff` | Distinguishing diff trace found. **Caution:** may be a diff-equivalence false attack! | Candidate `BURNT` only after independent observational-distinguishability replay; else `UNKNOWN(NO-PROOF)` |
| `Observational_equivalence : analysis incomplete (<N> steps)` | `--diff` | Incomplete diff-equivalence proof. | `UNKNOWN(INCONCLUSIVE(analysis incomplete))` |

*(Note: Exact spacing around `:` in `Observational_equivalence` in v1.12.0 should be verified against a captured real run of pinned `tamarin-prover 1.12.0` in Phase C unit tests — exact whitespace marked `UNVERIFIED` until captured locally.)*

### 5.2 Warnings, Precomputation, Errors & Exit Codes

- **Wellformedness failure banner (verbatim):**
  ```text
  WARNING: the following wellformedness checks failed!
  ```
  and in the summary block:
  ```text
  WARNING: <K> wellformedness check failed!
           The analysis results might be wrong!
  ```
  (Triggers on fact arity/case mismatch, unbound variables, disallowed `In`/`Out`/`K`/`Fr` positions, guardedness errors, non-subterm-convergent equations, or **derivation-check timeouts** — default 5s via `--derivcheck-timeout=5`).
  **ProofOven mapping:** ANY wellformedness warning MUST map the entire run to `MODEL-ILLFORMED` (never `PROVED`). Always pass `--quit-on-warning` and an explicit `--derivcheck-timeout=<N>` (never `0`!).
- **Partial deconstructions (precomputation diagnostic):**
  ```text
  <N> partial deconstructions left
  ```
  *(Exact surrounding line text in CLI vs GUI `UNVERIFIED` until captured locally on `1.12.0`.)* Indicates unresolved deconstruction chains in raw/refined sources; does not itself falsify soundness, but commonly causes non-termination.
- **Parse / syntax errors:** Fatal parse error (e.g., `parse error` with line/column) → non-zero exit code → `MODEL-ILLFORMED` (or internal translator bug if emitted on ProofOven-generated `.spthy`).
- **Timeout / OOM / non-termination:** Tamarin has no guaranteed built-in global wall-clock termination; ProofOven's adapter must enforce an external process timeout + memory cap (`timeout` / cgroup / `ulimit`) and map SIGTERM/SIGKILL/OOM to `UNKNOWN(INCONCLUSIVE(timeout | budget))`.
- **Exit code semantics:** Tamarin returns exit code `0` on completed analysis **even when lemmas are `falsified` or `analysis incomplete`**, and returns `0` even with wellformedness warnings unless `--quit-on-warning` is passed (`UNVERIFIED` exact non-zero exit code integer—typically `1` or `2`—for `--quit-on-warning` and parse errors; adapter must NEVER trust exit code `0` alone and must always parse the full output and fail closed on any unexpected/missing summary line).

---

## 6. Known Soundness & Diagnostic Bugs and Required ProofOven Adapter Guards

Reference tools are fallible (Spec 17 §2 principle 11). Every documented defect below requires an explicit guard in ProofOven's Tamarin adapter and an O12 test case:

| # | Bug / Finding & Reference | Root Cause & Impact | Required ProofOven Adapter Guard |
|---|---|---|---|
| **T1** | **`last()` in restrictions breaks safety-formula classification / unsound induction** (`tamarin-prover` issue `#917`, PR `#915` *"Do not use last atoms in formulas"*; Nadim Kobeissi's `tamarin-bugs` / 2026 audit) | Tamarin's `isSafetyFormula` classifier (`Theory.hs`) skips weakening the induction hypothesis for restrictions classified as safety formulas (`meier2013` p. 140: checking absence of existentially quantified temporal variables). Using `last(#i)` inside a `restriction` bypassed the safety assumptions of trace induction, allowing `use_induction` to unsoundly verify false lemmas. | **Reject `last(` in all generated or user-supplied restrictions** at translation/lint time (AST check, not substring heuristic). Never emit `last(...)` in restrictions. Add regression fixture in Corpus I. |
| **T2** | **Dead vacuity wellformedness checks** (`tamarin-prover` issue `#917` / Kobeissi 2026 `tamarin-bugs`) | Tamarin's internal vacuity checks in wellformedness analysis were dead/ineffective, so contradictory restrictions or unreachable action facts silently yielded `verified` for `all-traces` lemmas (vacuous truth). | **Mandatory auto-generated sanity/reachability lemmas** for every translated model: (1) an `exists-trace` executability lemma reaching protocol completion, and (2) an `exists-trace` lemma for every antecedent action fact referenced in every `all-traces` lemma. If ANY sanity lemma returns `falsified - no trace found` or `analysis incomplete`, downgrade all dependent `all-traces` verdicts to `MODEL-ILLFORMED` / `UNKNOWN`. |
| **T3** | **Derivation-check timeout & silent wellformedness warnings** (Tamarin manual; `--derivcheck-timeout` default 5s) | On complex theories, derivation checks time out after 5s, printing `WARNING: ... wellformedness check failed! The analysis results might be wrong!` while still running `--prove` and returning exit code `0`. | Always pass `--quit-on-warning` and an explicit finite `--derivcheck-timeout` (e.g., `60`s, NEVER `0`). Additionally parse stderr/stdout for `WARNING:` and fail closed to `MODEL-ILLFORMED` if any warning appears. |
| **T4** | **XOR proof-method / heuristic discrepancies** (`tamarin-prover` issue `#961`) | Certain models using `builtins: xor` exhibited differing verification outcomes across proof methods / heuristics. | Run **configuration invariance** (O12): on critical/CI runs and XOR models, cross-check across at least two heuristics/proof flags (and against ProVerif / native engine where supported). Any definite disagreement triggers `ENGINE-DISAGREEMENT`. |
| **T5** | **SAPIC+ translation bugs: non-capture-avoiding macro inlining & typed lock/unlock mismatch** (`tamarin-prover` issues `#944`, `#932`) | `#944`: SAPIC+ process-macro inlining was not capture-avoiding when inner binders carried type annotations. `#932`: inferred type annotations broke matching `lock`/`unlock` pairs in SAPIC+ translation. | ProofOven's translator should either target **plain Tamarin MSR** directly with fresh alpha-renamed binders (avoiding SAPIC+ macros), or—if targeting SAPIC+—emit flat, fully alpha-renamed processes without macros and verify lock/unlock reachability via auto-generated `exists-trace` lemmas. |
| **T6** | **`auto-sources` rule/variant duplication** (`tamarin-prover` issue `#974`) | `--auto-sources` can duplicate rules/variants or fail to converge in some modes. | Prefer deterministic translator-emitted `[sources]` lemmas for standard protocol skeletons; when `--auto-sources` is enabled, verify that emitted source lemmas are themselves `verified` and run consistency oracle (`all-traces φ` vs `exists-trace ¬φ`). |
| **T7** | **`diff`-mode restriction/source interactions & memory regressions** (`tamarin-prover` issues `#324`, `#788`) | Restrictions and refined sources can interact subtly in `--diff` mode; diff-equivalence false attacks are possible; large diff proofs can OOM. | Enforce **equivalence symmetry** (O12: swap `diff(L, R)` → `diff(R, L)` and require identical verdicts), run under strict memory/time caps, and never promote a `--diff` falsification to `BURNT` without independent observational-distinguishability replay. |
| **T8** | **No independent proof certificate checker** (`tamarin-prover` issue `#984`, Kobeissi ePrint 2026/2683) | Tamarin checks saved proofs using the same constraint solver that constructed them, not an external kernel. | Follow Spec 17 §1 & §5.4: report Tamarin verdicts with explicit provenance (`tamarin <ver> verified (<N> steps)`, model digest, restrictions list), cross-check against ProVerif on the shared fragment, and keep O12 self-consistency checks active. |

### Kobeissi's Differential & Self-Consistency Methodology (Template for O12)

Kobeissi's 2026 auditing methodology (`tamarin-bugs` / ePrint 2026/2683) provides a direct blueprint for ProofOven's **Oracle O12**:
1. **Duality / consistency oracle:** For every model $M$ and trace property $\phi$, check both `all-traces: φ` and `exists-trace: ¬φ`. Both returning `verified`, or both returning `falsified`, is an immediate soundness bug in the engine or translator.
2. **Configuration / flag invariance:** Run the same `.spthy` across different heuristics (`--heuristic=S` vs `s` vs `C`), with/without `--auto-sources`, and with/without `use_induction`. Any flip between `verified` and `falsified` is a soundness bug.
3. **Equivalence symmetry (`--diff`):** Swap every `diff(a, b)` to `diff(b, a)` (and `[left]`/`[right]` annotations); verdicts must agree.
4. **Targeted fuzzing / adversarial generation of edge-case syntax:** Systematically exercise restrictions, temporal atoms (`last`, `<`, `=`), quantifiers, equational combinations, and wellformedness edge cases to catch parser/classifier discrepancies before users hit them.
5. **Cross-engine differential testing:** Translate the shared fragment to both Tamarin and ProVerif (mirroring SAPIC+) and flag any definite `PROVED` vs `BURNT` conflict as `ENGINE-DISAGREEMENT`.

---

## 7. Standard Benchmarks & Upstream Regression Suites

Tamarin's upstream repository (`https://github.com/tamarin-prover/tamarin-prover`, **GPL-3.0**) provides two large benchmark suites:

- **`examples/`**: Curated protocol models organized by capability and paper:
  - `classic/` (NSPK3, NSLPK3, ISO/IEC 9798, TLS handshake — SPORE-derived baselines)
  - `csf12/` (DH AKE protocols in eCK/CK models: NAXOS, HMQV, UM, Joux)
  - `loops/` (TESLA Scheme 1 & 2, YubiKey, YubiHSM, keyserver, TPM envelope, exclusive secrets)
  - `ccs15/` (observational equivalence / `--diff` benchmarks: RFID, voting, unlinkability)
  - `csf18-xor/` & `jcs19-xor/` (XOR + mutable state benchmarks: Chaum–Pedersen, LAK06, CH07, KCL07, EMV/payment)
  - `sapic/` (SAPIC+ stateful applied $\pi$-calculus benchmarks with ProVerif/DeepSec export targets)
  - `accountability/`, `features/` (minimal feature tests for restrictions, natural numbers, subterms, tactics, auto-sources), `related_work/`, and large industrial case studies (TLS 1.3, 5G AKA, Signal, Noise, WireGuard, EMV).
- **`case-studies-regression/`**: Stored expected analysis summaries (`.spthy` proof/summary snapshots) verified by `regressionTests.py` in upstream CI.

### Licensing & Reuse Policy for ProofOven
- **License constraint:** Tamarin's `examples/` and `case-studies-regression/` are **GPL-3.0**. **Do NOT copy or vendor `.spthy` files into the MIT-licensed ProofOven repository.**
- **Permitted reuse for O4 / O12 differential benchmarking:**
  1. Write clean-room `.oven` specifications of the *public cryptographic protocols* (NSPK3/NSLPK3, NAXOS, TESLA 1, YubiKey, Basic Hash, LAK06, TLS 1.3 core, Signal core) directly from the published papers (RFCs / academic papers) inside ProofOven's corpus, translate them via ProofOven's adapters to both Tamarin and ProVerif, and compare verdicts.
  2. In dev/CI only (never bundled in releases), an external test harness script may fetch pinned upstream `tamarin-prover` `v1.12.0` examples/regression suites into a temporary scratch directory to run O12 self-consistency and status-parser regression tests against real Tamarin outputs.

---

## 8. Adoption and Translation Recommendations for ProofOven

Per Spec 17 §5.4:
1. **Role in ProofOven:** Make **Tamarin (`1.12.0`, pinned)** the **primary REFERENCE engine** for symbolic protocol verification (trace properties with mutable state, loops, DH, XOR, bilinear pairings, and `--diff` observational equivalence). Invoke strictly via subprocess (`tamarin-prover --prove --quit-on-warning --derivcheck-timeout=60 ...`).
2. **Translator architecture (`.oven` `TypedIr` → `.spthy`):**
   - Emit **explicit MSR rules** (not SAPIC+ macros, avoiding `#944`/`#932`) with deterministic alpha-renamed variables, explicit sort prefixes (`~` fresh, `$` pub, `#` temp), and explicit fact-arity typing.
   - Persist the exact generated `.spthy` file and its SHA-256 digest alongside every verdict (§1.1).
   - Auto-generate **non-vacuity `exists-trace` sanity lemmas** for every protocol and every lemma antecedent; auto-verify them in the same run.
   - Strictly forbid `last(` in generated restrictions; reject unsupported equational combinations (e.g., DH group multiplication + exponent addition) with `UNSUPPORTED` rather than silently approximating them.
3. **Counterexample replay:** Parse Tamarin's counterexample dependency graph / trace (`falsified - found trace`) and replay every step in ProofOven's concrete/native symbolic evaluator (`compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs` + independent replay verifier) before emitting `BURNT`. If replay fails, emit `REPLAY-FAILED`.
4. **Native engine coexistence:** Keep ProofOven's pure-Rust MSR engine (`compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs`) and trace-equivalence engine (`compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs`) strictly `EXPERIMENTAL` / `SHADOW` (and labelled `EXPERIMENTAL` in the WASM playground) until they pass Spec 17 §5.4 promotion criteria against Tamarin and ProVerif across the full corpus.
5. **Status parser & O12 harness:** Build a strict, fail-closed parser unit-tested on captured real `tamarin-prover 1.12.0` outputs covering every string in §5, and run O12 (duality, heuristic invariance, diff symmetry, vacuity) in CI.
