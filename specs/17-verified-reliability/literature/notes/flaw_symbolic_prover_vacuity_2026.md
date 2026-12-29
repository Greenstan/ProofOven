# Flaw Note: Soundness & Vacuity Pitfalls in Symbolic Protocol Analyzers (Kobeissi, 2026)

- **Catalog ID:** `flaw_symbolic_prover_vacuity_2026`
- **Title:** *Stop Calling Them Provers: The Case for Calling ProVerif and Tamarin Symbolic Protocol Analyzers* (and associated Tamarin 2026 soundness/vacuity findings, e.g. `tamarin-prover` issue #917)
- **Authors:** Nadim Kobeissi
- **Year / Venue:** 2026, IACR Cryptology ePrint Archive 2026/2683
- **Verifiable References:** `ePrint:2026/2683` (also referenced in `specs/17-verified-reliability/orchestrator_prompt.md` §4 A2 re: `tamarin-prover` issue #917 and `tamarin-bugs`)
- **Status:** `CRITIQUED` (and concrete soundness/vacuity bugs demonstrated in automated symbolic analyzers)
- **Taxonomy Classes:** Class 11 (Vacuous property: dead vacuity checks & unreachable events/restrictions making `all-traces` properties trivially true), Class 2 (Model gap: over-constrained restrictions or tool-soundness defects causing false `verified` verdicts)

## Object & Formal Definition
Automated symbolic protocol analyzers (**Tamarin Prover** and **ProVerif**) and the protocol models/lemmas analyzed by them. Specifically highlighted defects (cf. `orchestrator_prompt.md` §4 A2 & `ePrint:2026/2683`):
1. **Dead vacuity wellformedness checks:** Tamarin's internal vacuity checks were dead code, allowing models with contradictory restrictions or unreachable protocol states to pass silently and yield `verified` on `all-traces` security lemmas (which quantify vacuously over zero matching traces!).
2. **Induction safety-formula classifier bypass (`last()` in restrictions):** Using `last()` inside a Tamarin restriction defeated the safety-formula classifier, rendering Tamarin's induction tactic unsound and capable of falsely reporting `verified` on false properties!
3. **Analyzer-vs-Prover TCB gap:** Unlike interactive theorem provers (Lean, Coq/Rocq) that emit small kernel-checkable proof objects, symbolic protocol analyzers rely on large unverified solver/constraint engines whose "verified" verdict can be silently invalidated by parser, restriction, or solver bugs.

## Security Notion & Model
- **Notion:** Symbolic trace secrecy (`all-traces` universally quantified properties) and authentication lemmas in multiset-rewriting / applied-pi models.
- **Model:** Symbolic Dolev–Yao model verified by automated constraint-solving / Horn-clause resolution engines.

## Assumptions & Parameters
- Soundness of the analyzer's input parser, wellformedness/vacuity checker, restriction compiler, induction soundness checks, and translator from source protocol specification to tool IR.

## Proof Technique & Claimed Bound
- **Standard practice:** Authors run Tamarin/ProVerif, observe `verified` / `is true`, and report the protocol "formally proved secure" — often without writing executable reachability sanity lemmas (`exists-trace`) for every rule/event or cross-checking `all-traces phi` against `exists-trace not(phi)`.
- **Critique & Findings (Kobeissi, ePrint 2026/2683; `tamarin-prover` #917):** Showed via systematic/differential testing that automated analyzers suffer real soundness and vacuity bugs, so their verdicts must never be treated as infallible mathematical proofs without independent sanity lemmas, adapter guards, and cross-engine differential validation.

## Flaw Analysis

### 1. Exact Step That Failed
1. **Vacuity (`all-traces` over empty set):** A universally quantified property `forall x #i. Event(x)@#i ==> Safe(x)` is logically `true` whenever `Event(x)` can **never** fire (due to a typo in a fact name, a type mismatch, or a contradictory restriction like `Eq(x, y) & not(x = y)`). Because Tamarin's vacuity wellformedness checks were dead code, the tool printed `verified` with zero warning!
2. **Unsound induction classifier:** A restriction containing `last()` bypassed Tamarin's safety classifier, allowing `use_induction` to certify false lemmas as `verified`.

### 2. Why Reviewers Missed It
Reviewers reading a paper's "verified in Tamarin in 3.2 seconds" claim rarely inspect every generated restriction or check whether every event in every `all-traces` lemma is paired with a proven `exists-trace` reachability witness; and Tamarin's own maintainers did not notice the dead vacuity check or `last()` classifier edge case until systematic differential/adversarial testing in 2026.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None yet — ProofOven's Tamarin/ProVerif adapters are designed in Spec 17 Wave W5 specifically with these lessons built in (§4 A2, §5.4, §7 O12)!
- **Planned (Wave W5 — Engine Layer & Oracle O12):**
  1. **Mandatory Auto-Generated Vacuity & Reachability Sanity Lemmas:** For **every** translated protocol model and every event `E` occurring in any `all-traces` property, ProofOven's translator automatically generates and checks `exists-trace` executability and per-event reachability lemmas; if ANY event is unreachable or protocol execution is empty, ProofOven MUST report `MODEL-ILLFORMED` (never `PROVED`!).
  2. **Adapter Defect Guards (§4 A2):** Reject `last()` in generated Tamarin restrictions, and run the **O12 consistency oracle** (`all-traces phi` vs. `exists-trace not(phi)` must disagree), **configuration invariance**, **equivalence symmetry**, and **cross-engine differential runs** (Tamarin vs. ProVerif on shared fragment -> `ENGINE-DISAGREEMENT` on any conflict!).
  3. Validated by Oracles **O4** (cross-engine differential), **O12** (engine sanity & self-consistency suite), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category I (Engine stress: vacuity & known tool defects) & Category G (Literature).
- **Minimal `.oven` design:**
  - Case 1 (`Vacuous_UnreachableEvent`): A blatantly broken protocol (sends `sk` in the clear!) whose `all-traces` secrecy lemma quantifies over a misspelled or unreachable event `SendKey_Typo(sk)` that never executes.
  - Case 2 (`Vacuous_ContradictoryRestriction`): A broken protocol paired with an unsatisfiable restriction `restrict forall x #i. Action(x)@#i ==> F`, making the trace set empty.
  - Case 3 (`Tamarin_LastRestrictionGuard`): A test targeting the Tamarin adapter containing `last()` in a restriction (or adversarial model crafted to trigger `tamarin-prover` #917).
- **Expected Verdicts:**
  - Cases 1 & 2: `MODEL-ILLFORMED` (caught by ProofOven's auto-generated reachability/vacuity lemmas — **never** `PROVED`!).
  - Case 3: Rejected by Tamarin adapter defect guard (`MODEL-ILLFORMED` / `UNSUPPORTED(last-in-restriction)`) and caught by O12 consistency check (`all-traces phi` vs `exists-trace not(phi)`).
- **Label Provenance (§7.1):** Literature (O10: Kobeissi ePrint 2026/2683; `tamarin-prover` #917) + O12 engine self-consistency oracle + Hand-verified trace semantics.
