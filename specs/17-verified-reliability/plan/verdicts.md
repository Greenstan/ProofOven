# Verdict Lattice, Output Format, Mapping Tables & Schemas (`plan/verdicts.md`)

> **Spec 17 Phase B Deliverable:** `plan/verdicts.md` (§5 item 3, §1, §1.1).
> **Core Rule:** Every ProofOven output is either **`CERTAIN`** (relative to stated `M`, `A`, `T`) or **`EXPLICITLY UNCERTAIN`** with a structured reason class and actionable resolution hint. Nothing else may ever be emitted.

---

## 1. Strict Verdict Lattice (Per-Obligation & File Overall)

Every obligation (claim, theorem, hop, lemma, scheme property, protocol property, circuit check) gets one status from the lattice below. The overall file/run verdict is the **strict worst** over all obligations and all error-level diagnostics (closing `S17-A-03/07`, `R3-INV-01`, `R5-VRD-01..05`, `AUD-CLI-1`, `AUD-VERD-01`).

### 1.1 Certain Group
| Verdict Class | Display Label | Exit Code | Strict Preconditions |
|---|---|---:|---|
| **`PROVED`** | `✓ PROVED` *(legacy alias `✓ BAKED` for full L3 Lean-verified file)* | `0` | Obligation holds in explicit `M` under `A`, backed by **(a)** live Lean 4 kernel check (0 `sorry`, clean `#print axioms`, elaborated-statement match) against the user's program, OR **(b)** definite `PROVED` from a pinned `REFERENCE` engine on a translated model (model + `BLAKE3` kept) with all O12 sanity/vacuity checks passing. **Zero** unresolved errors, **zero** failing tests, **zero** uncertified hops, **zero** broken primitives (`MD5`/`RC4`/`DES`/`SHA1`) in scope. |
| **`BURNT`** | `🔥 BURNT` | `5` | Concrete attack witness replayed and re-verified on **fresh runtime-random inputs** by an independent replay verifier (`reexecuted_verified == true`), stating exact advantage or Hoeffding interval `(n, est, CI, δ)`, access model, and query budget. *(Broken-primitive / static errors that are not replayed attacks map to `MODEL-ILLFORMED` or `ASSUMPTION-BROKEN`, never unverified `BURNT`.)* |
| **`BURNT-WEAK`** | `⚠ BURNT-WEAK` | `4` | Proved concrete bound is strictly below `target_bits` (with exact arithmetic — no 1-decimal rounding up `127.957 b → 128.0 b`, closing `AUD-EST-2`), citing versioned cost model and provenance. |

### 1.2 Explicitly Uncertain Group (Never Exits `0` When Claims/Targets Fail to Certify!)
| Reason Class | Display Label | Exit Code (default / `--strict`) | When Emitted |
|---|---|---:|---|
| **`UNSUPPORTED(construct, loc)`** | `◌ UNKNOWN (UNSUPPORTED)` | `3 / 3` | Outside every available engine's implemented fragment (e.g., unsupported tactic, scheme kind, or syntax). |
| **`NO-PROOF(detail)`** | `◌ UNKNOWN (NO-PROOF)` | `3 / 3` | Claim stated with no checked proof, proof search failed, `--no-lean` / Rust-only check without Lean 4, or engine returned `"cannot be proved"` / `"Could not prove"`. |
| **`ADMITTED(steps)`** | `◐ UNKNOWN (ADMITTED)` | `3 / 3` | Proof contains `admit`, Lean `sorryAx`, EasyCrypt `admit.`, or uncatalogued axioms (all listed). |
| **`ASSUMPTION-UNRESOLVED`** | `◌ UNKNOWN (ASSUMPTION-UNRESOLVED)` | `3 / 3` | Unknown assumption/notion, missing/unparseable parameter (`q_V`, `n`, `q`, `eta`, `G`), or undeclared variable. |
| **`ASSUMPTION-INAPPLICABLE`** | `◌ UNKNOWN (ASSUMPTION-INAPPLICABLE)` | `3 / 3` | Assumption does not apply to stated group/model (e.g., `DDH` in `Z_p^*`, `BDH` on `P256`, computational assumption under `threat unbounded`). |
| **`ASSUMPTION-BROKEN(citation)`** | `🔥 ASSUMPTION-BROKEN` | `5 / 5` | Assumption or primitive is broken in the literature (`MD5`, `SHA1`, `DES`, `RC4`, `GGH`, `SIDH`, `Rainbow`, Shor-broken under `--quantum`). |
| **`INCONCLUSIVE(reason)`** | `◌ UNKNOWN (INCONCLUSIVE)` | `2 / 2` | Budget/step exhaustion, timeout, statistical test with insufficient trials/CI (`AUD-TEST-1`, `R5-VRD-05`), or `"analysis incomplete"`. |
| **`ENGINE-DISAGREEMENT(engines)`** | `✗ ENGINE-DISAGREEMENT` | `6 / 6` | Two engines gave conflicting definite answers; automatically saves a bug bundle (model, outputs, versions). |
| **`ENGINE-UNAVAILABLE(engine, hint)`** | `◌ UNKNOWN (ENGINE-UNAVAILABLE)` | `3 / 3` | Default reference engine not installed; prints install hint, **never** falls back silently to native. |
| **`REPLAY-FAILED(engine)`** | `✗ REPLAY-FAILED` | `6 / 6` | An engine reported an attack trace/model that ProofOven's independent replay verifier could not reproduce. |
| **`MODEL-ILLFORMED(detail)`** | `✗ MODEL-ILLFORMED` | `1 / 1` | Parse/type/wellformedness error, vacuous reachability failure (`exists-trace: falsified`), inconsistent SMT context, failing scheme round-trip or inline `test` block. |
| **`MODEL-GAP(detail)`** | `◌ UNKNOWN (MODEL-GAP)` | `3 / 3` | Property lies outside stated model `M` (e.g., timing side channels, quantum property under symbolic Dolev–Yao). |

**Lattice Severity Order (Worst Wins):**
`MODEL-ILLFORMED (syntax/type/test fail)` / `ENGINE-DISAGREEMENT` / `REPLAY-FAILED` > `BURNT` / `ASSUMPTION-BROKEN` > `BURNT-WEAK` > `UNKNOWN(*)` (`ADMITTED`, `INCONCLUSIVE`, `NO-PROOF`, `UNSUPPORTED`, `ASSUMPTION-*`, `ENGINE-UNAVAILABLE`, `MODEL-GAP`) > `PROVED`.

**No-Claims Rule:** A file with `0` obligations (e.g., pure library/utility `.oven` file) reports `NO-CLAIMS` (exit `0` **only** if `0` parse/type/test/broken-primitive errors; a `protocol` with `threat:`/`assuming`/`realizes` or a `zk_tx` ALWAYS generates obligations and NEVER reports `PROOFED` or `NO-CLAIMS` vacuously — closing `R2-UX-02`, `DEEP-SLV-05`, `R2-UX-05`).

---

## 2. Per-Obligation Output Format (§1.1 Contract)

Every CLI run (`bake`, `attack`, `estimate`, `test`, `verify-cert`) prints one line per obligation stating `(obligation, class, engine+version, model/cert digest, evidence/reason)` followed by an `overall` summary line and an explicit `Model / Assumptions / Trusted Base` footer:

```text
claim ShiftCipher is IND_CPA     BURNT    replay-v1 (oven 0.6.0)       blake3:a1b2...  BRK-19 replayed 3/3 fresh inputs, adv = 1 (exact)
thm t / hop Real ~> H1           PROVED   kernel-v3 (lean 4.16.0)      blake3:c3d4...  loss = 0, axioms: [propext, Quot.sound]
thm t / hop H1 ~> Ideal          UNKNOWN  NO-PROOF: tactic `bad_event` has no kernel checker (line 34)
proto P / secrecy(sk)            PROVED   tamarin 1.12.0 + proverif 2.05 blake3:e5f6...  verified (14 steps) / true; sanity 2/2 ok
overall                          UNKNOWN  1 BURNT, 2 PROVED, 1 UNKNOWN  [M: Computational+Symbolic | TCB: Lean 4.16.0, Tamarin 1.12.0, ProVerif 2.05]
```

**Warning Envelope Rule (`R2-UX-11`, `R5-VRD-04`):** Warnings NEVER stamp `(warning · ✓ BAKED)` during `check`/`estimate`/`bake`; under `--strict`, high-severity security warnings (`W_BROKEN_PRIMITIVE`, `W_SMALL_KEYSPACE`, `W_INFOFLOW_SECRET_LEAK`, `W_SCHEME_ROUNDTRIP_UNTESTABLE`) prevent `PROVED` and exit non-zero.

---

## 3. Engine-to-Verdict Mapping Contract

Driven directly by `models/status_vocabulary.md` (unit-tested in Phase C against captured stdout/stderr of pinned binaries):
- **Fail-closed parser rule (Why3 `HighFailure`):** Any unrecognized status line, missing expected obligation, non-zero exit without recognized status, truncated output, or warning banner maps to `MODEL-ILLFORMED` or `INCONCLUSIVE`, **never** `PROVED` or `BURNT`.
- **Lean 4:** Exit `0` AND `-DwarningAsError=true` AND `#print axioms <exact_thm>` present with axioms ⊆ `{propext, Classical.choice, Quot.sound} ∪ A` AND elaborated statement equality (O8) → `PROVED`; `sorryAx`/`Lean.ofReduceBool`/unlisted axiom → `ADMITTED(listed)`; timeout → `INCONCLUSIVE(timeout)`.
- **Tamarin `1.12.0`:** `--prove --quit-on-warning --derivcheck-timeout=60`: `verified` + 0 warnings + all `exists-trace` sanity lemmas `verified` → `PROVED`; `falsified - found trace` → native replay → `BURNT` (else `REPLAY-FAILED`); `analysis incomplete` → `INCONCLUSIVE`; `exists-trace: falsified - no trace found` or `WARNING:` → `MODEL-ILLFORMED`.
- **ProVerif `2.05`:** `is true.` + 0 unverified `axiom`s + reachability sanity queries `is false.` → `PROVED`; `is false.` → native replay → `BURNT` (else `REPLAY-FAILED`); `cannot be proved.` → `UNKNOWN(NO-PROOF)`.
- **CryptoVerif `>= 2.10`:** `RESULT Proved ... up to probability <P>` + reachability check → `PROVED(P)`; `RESULT Could not prove` → `UNKNOWN(NO-PROOF)`.
- **SMT-LIB 2.6 (Z3/cvc5):** `unsat` + context consistency `Γ ≢ ⊥` → `PROVED (VC only)`; `sat` + model → replay → `BURNT` (else `REPLAY-FAILED`); `unknown` → `INCONCLUSIVE(:reason-unknown)`; non-zero exit with non-empty stdout still fails closed (`AUD-SLV-66`).

---

## 4. Machine-Readable JSON & SARIF v2.1.0 Contract

Closing `R2-CMP-04/05/06/11` and `DEEP-AUX-08`:
- **JSON (`--format json`):** Every subcommand emits one shared `CommandEnvelope`:
  ```json
  {
    "schema_version": "2.0",
    "command": "bake|attack|estimate|test|check|verify-cert|compile",
    "ok": false,
    "exit_code": 3,
    "overall_verdict": "UNKNOWN",
    "reason_class": "NO-PROOF",
    "model": { "kind": "Computational", "oracles": ["ROM(H)"], "adversary": "PPT" },
    "trusted_base": [{ "engine": "kernel-v3", "version": "lean 4.16.0", "trust_level": "KERNEL" }],
    "obligations": [ ... ],
    "diagnostics": [ ... ]
  }
  ```
  **Hard Invariant (enforced by unit test across all subcommands):** `ok == (exit_code == 0)` ALWAYS — `"ok": true` with non-zero `exit_code` or `"verdict": "Baked"` on errors/inconclusive runs is impossible by construction.
- **SARIF (`--format sarif`):** Valid SARIF v2.1.0 JSON on **every** subcommand that accepts `--format sarif` (rejecting unsupported subcommands cleanly rather than printing box-drawing text). Every `BURNT`, `BURNT-WEAK`, `ASSUMPTION-BROKEN`, `MODEL-ILLFORMED`, `equiv`, `zk`, `ac4`, `plugin`, and `file_concrete` finding emits a non-empty SARIF `result` with file/line/code/message.
