# Verdicts, Provenance & Output Format

Every ProofOven output is either **certain** (relative to stated model `M`, assumptions `A`, and trusted base `T`) or **explicitly uncertain** with a structured reason class. Passing verdicts can never coexist with error-level diagnostics or non-zero exit codes.

> **Companion references:** See [Scope & Guarantees](scope-and-guarantees.md) for what each verdict proves and [Engines & Trust Levels](engines-and-trust.md) for external engine combination and replay rules.

---

## 1. Verdict Lattice, CLI Glyphs & Exit Codes

ProofOven combines two tightly aligned layers: the **file-level CLI verdict** (`OvenVerdict` in `compiler/crates/proofoven-ir/src/diag.rs`) and the **per-obligation / symbolic engine verdict lattice** (`specs/17-verified-reliability/plan/verdicts.md` and `EngineVerdictKind` in `compiler/crates/proofoven-engines/src/combine/types.rs`).

### 1.1 File-Level CLI Verdicts (`OvenVerdict`)

Worst verdict wins according to `verdict_priority` in `compiler/crates/proofoven-pipeline/src/diags.rs` (0 = best, 7 = worst):

| Variant | Priority | CLI Glyph | Exit Code (default / `--strict`) | Meaning |
| :--- | ---: | :--- | :---: | :--- |
| `Baked` | `0` | `✓ BAKED` | `0 / 0` | Full certified L3 proof backed by live Lean 4 verification and clean axiom audit (`[propext, Classical.choice, Quot.sound]`); zero errors, zero uncertified hops |
| `Proofed` | `1` | `◌ PROOFED` | `0 / 2` | Structurally clean run with no attack or broken hop found, but not Lean-kernel-certified (L0–L2, or L3 without live Lean 4 certification) |
| `NoClaims` | `2` | `○ NO CLAIMS` | `0 / 2` | Clean run with zero parse/type/test/broken-primitive errors, but no security theorem, lemma, or protocol realization claim declared (`protocol` with `threat:`/`realizes`/`assuming`/`requires` or `zk_tx` always generates obligations and never passes vacuously) |
| `ParBaked` | `3` | `◐ PAR-BAKED` | `0 / 2` | Partial proof progress with remaining uncertified obligations |
| `BurntWeak` | `4` | `⚠ BURNT (WEAK)` | `4 / 4` | Concrete parameter bound strictly below `target_bits` (exact arithmetic, never rounded up) under a provenance-cited cost model |
| `Underbaked` | `5` | `◔ UNDERBAKED` | `3 / 3` | Unproved, uncertified, admitted, unavailable-engine, or unresolved obligation (e.g., `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_EMPTY_PROOF`, `E_DROPPED_VERIFY`, `E_ENGINE_UNAVAILABLE`) |
| `Burnt` | `6` | `🔥 BURNT` | `5 / 5` | Concrete attack witness replayed and verified on fresh runtime-random inputs (or broken primitive / non-reused-nonce hard error) |
| `Raw` | `7` | `✗ RAW` | `1 / 1` | Syntax, type, lowering, or well-formedness failure (`MODEL-ILLFORMED`) |

**Symbolic engine exit code `6`:** On `bake` and `attack`, `ENGINE-DISAGREEMENT` (`E_ENGINE_DISAGREEMENT`) and `REPLAY-FAILED` (`E_ENGINE_REPLAY_FAILED`) exit **`6`** and write a diagnostic bug bundle containing the `.oven` source, generated `.spthy`/`.pv` models, raw outputs, and replay traces.

### 1.2 Per-Obligation Verdict Lattice (`plan/verdicts.md`)

#### Certain Group

| Verdict Class | Display Label | Exit Code | Strict Preconditions |
| :--- | :--- | :---: | :--- |
| **`PROVED`** | `✓ PROVED` *(CLI alias `✓ BAKED` for full Lean-verified L3 file)* | `0` | Backed by live Lean 4 check (0 `sorry`, clean `#print axioms`, elaborated-statement match) OR definite `PROVED` from a pinned `REFERENCE` engine with model `BLAKE3` digest and passing O12 sanity/vacuity checks |
| **`BURNT`** | `🔥 BURNT` | `5` | Candidate attack witness replayed and verified on fresh runtime-random inputs (`reexecuted_verified == true`), stating exact advantage or Hoeffding interval `(n, est, CI, δ)`, access model, and query budget |
| **`BURNT-WEAK`** | `⚠ BURNT-WEAK` | `4` | Proved concrete bound strictly below `target_bits` (exact arithmetic, no rounding `127.957 b → 128.0 b`), citing versioned cost model and provenance |

#### Explicitly Uncertain Group

| Reason Class | Display Label | Exit Code (default / `--strict`) | When Emitted |
| :--- | :--- | :---: | :--- |
| **`UNSUPPORTED(construct, loc)`** | `◌ UNKNOWN (UNSUPPORTED)` | `3 / 3` | Outside every available engine's implemented fragment |
| **`NO-PROOF(detail)`** | `◌ UNKNOWN (NO-PROOF)` | `3 / 3` | Claim stated without a checked proof, proof search failed, `--no-lean`, or engine returned `"cannot be proved"` / `"Could not prove"` |
| **`ADMITTED(steps)`** | `◐ UNKNOWN (ADMITTED)` | `3 / 3` | Proof contains `admit`, Lean `sorryAx`, EasyCrypt `admit.`, or uncatalogued axioms |
| **`ASSUMPTION-UNRESOLVED`** | `◌ UNKNOWN (ASSUMPTION-UNRESOLVED)` | `3 / 3` | Unknown assumption/notion, missing or unparseable parameter (`q_V`, `n`, `q`, `eta`, `G`), or undeclared variable |
| **`ASSUMPTION-INAPPLICABLE`** | `◌ UNKNOWN (ASSUMPTION-INAPPLICABLE)` | `3 / 3` | Assumption invalid for declared group/model (e.g., `DDH` in `Z_p^*`, `BDH` on `P256`, computational assumption under `threat unbounded`) |
| **`ASSUMPTION-BROKEN(citation)`** | `🔥 ASSUMPTION-BROKEN` | `5 / 5` | Assumption or primitive broken in the literature (`MD5`, `SHA1`, `DES`, `RC4`, `GGH`, `SIDH`, `Rainbow`, or Shor-broken under `--quantum`) |
| **`INCONCLUSIVE(reason)`** | `◌ UNKNOWN (INCONCLUSIVE)` | `2 / 2` | Budget/step exhaustion, timeout, statistical test with insufficient trials/CI, or `"analysis incomplete"` |
| **`ENGINE-DISAGREEMENT(engines)`** | `✗ ENGINE-DISAGREEMENT` | `6 / 6` | Two engines produced conflicting definite answers (automatic bug bundle saved) |
| **`ENGINE-UNAVAILABLE(engine, hint)`** | `◌ UNKNOWN (ENGINE-UNAVAILABLE)` | `3 / 3` | Required reference engine missing or version-mismatched; prints install hint and never falls back silently to native |
| **`REPLAY-FAILED(engine)`** | `✗ REPLAY-FAILED` | `6 / 6` | External engine reported an attack trace/model that independent replay could not reproduce (automatic bug bundle saved) |
| **`MODEL-ILLFORMED(detail)`** | `✗ MODEL-ILLFORMED` | `1 / 1` | Parse/type/well-formedness error, vacuous reachability failure (`exists-trace: falsified`), inconsistent SMT context, or failing scheme round-trip / inline `test` block |
| **`MODEL-GAP(detail)`** | `◌ UNKNOWN (MODEL-GAP)` | `3 / 3` | Property lies outside declared model `M` (e.g., timing side channels, quantum property under symbolic Dolev–Yao) |

**Warning Envelope Rule:** Warnings created with `DiagnosticEnvelope::warning` default to neutral `verdict_impact: NoClaims` so `check` and `estimate` never stamp misleading `✓ BAKED` or `◌ PROOFED` badges on warnings. Under `--strict`, high-severity security warnings block passing verdicts and exit non-zero.

### 1.3 Symbolic Combined Verdicts (`EngineVerdictKind`)

`proofoven-engines` emits one of seven combined verdict variants (serialized in `SCREAMING-KEBAB-CASE`): `PROVED`, `BURNT`, `UNKNOWN`, `MODEL-ILLFORMED`, `ENGINE-UNAVAILABLE`, `ENGINE-DISAGREEMENT`, and `REPLAY-FAILED`.

---

## 2. Per-Obligation CLI Output & Engine Parsing Contract

Per `plan/verdicts.md` §2, each obligation line reports `(obligation, verdict class, engine+version, model/cert digest, evidence or reason)`, followed by an overall summary and trusted-base footer:

```text
claim ShiftCipher is IND_CPA     BURNT    replay-v1 (oven 0.5.2)       blake3:a1b2...  BRK-19 replayed 3/3 fresh inputs, adv = 1 (exact)
thm t / hop Real ~> H1           PROVED   kernel-v3 (lean 4.16.0)      blake3:c3d4...  loss = 0, axioms: [propext, Quot.sound]
thm t / hop H1 ~> Ideal          UNKNOWN  NO-PROOF: tactic `bad_event` has no kernel checker (line 34)
proto P / secrecy(sk)            PROVED   tamarin 1.12.0 + proverif 2.05 blake3:e5f6...  verified (14 steps) / true; sanity 2/2 ok
overall                          UNKNOWN  1 BURNT, 2 PROVED, 1 UNKNOWN  [M: Computational+Symbolic | TCB: Lean 4.16.0, Tamarin 1.12.0, ProVerif 2.05]
```

*(Note: illustrative format example showing the `plan/verdicts.md` §2 layout; `oven bake` also renders structured rich/plain cards showing `Symbolic Protocol Engines`, `stage_audits`, and `claim_provenance`.)*

### Fail-Closed Engine Status Parsing

All external status parsers (`compiler/crates/proofoven-engines/src/status/`) enforce four invariants:

1. **1-to-1 obligation accounting:** Missing or duplicate obligations fail closed (never silently dropped).
2. **Zero-trust exit codes:** Exit code `0` alone never suffices; non-zero exit always blocks `PROVED`.
3. **Unrecognized output fails closed:** Unexpected warning banners, truncated output, or unrecognized status lines map to `ModelIllformed` or `UnknownInconclusive`, never `PROVED` or `BURNT`.
4. **Structured witness extraction:** Every falsification extracts a `ParsedAttackWitness` for independent replay.

Target status mappings (`plan/verdicts.md` §3):

- **Lean 4:** Exit `0`, clean `#print axioms <exact_thm>` (subset of `{propext, Classical.choice, Quot.sound} ∪ A`), and elaborated-statement equality → `PROVED`; `sorryAx`/`Lean.ofReduceBool`/unlisted axiom → `ADMITTED`; timeout → `INCONCLUSIVE`. *(The target contract also specifies `-DwarningAsError=true`.)*
- **Tamarin `1.12.0`:** Invoked with `--prove --quit-on-warning --derivcheck-timeout=60`; `verified` + 0 warnings + all `exists-trace` sanity lemmas `verified` → `PROVED`; `falsified - found trace` → independent replay → `BURNT` (else `REPLAY-FAILED`); `analysis incomplete` → `INCONCLUSIVE`; `exists-trace: falsified - no trace found` or `WARNING:` → `MODEL-ILLFORMED`.
- **ProVerif `2.05`:** `is true.` + 0 unverified `axiom`s + reachability sanity queries `is false.` → `PROVED`; `is false.` → independent replay → `BURNT` (else `REPLAY-FAILED`); `cannot be proved.` → `UNKNOWN(NO-PROOF)`.
- **CryptoVerif `>= 2.10`:** `RESULT Proved ... up to probability <P>` + reachability check → `PROVED(P)`; `RESULT Could not prove` → `UNKNOWN(NO-PROOF)`.
- **SMT-LIB 2.6 (`z3`):** `unsat` + context consistency (`Γ ≢ ⊥`) → `PROVED (VC only)`; `sat` + model → replay → `BURNT` (else `REPLAY-FAILED`); `unknown` → `INCONCLUSIVE`; non-zero exit with stdout fails closed.

---

## 3. JSON & SARIF `ok` Invariant

**Hard invariant:** Across `bake`, `attack`, and `verify-cert` JSON outputs, **`ok == (exit_code == 0)` ALWAYS**. Inside `proofoven-pipeline/src/diags.rs`, `fold_error_verdict` prevents any `Severity::Error` diagnostic from coexisting with a passing verdict (`Baked`, `Proofed`, `NoClaims`, or `ParBaked`).

### Live `oven bake --format json` Key Fields

`compiler/crates/proofoven-cli/src/bake/bake_emit_json.rs` emits:

- Top-level verdict & invariant: `ok` (`exit_code == 0`), `exit_code`, `verdict`, `stage`, `strict`, `level`, `blake3_digest`, `proof_pure_digest`
- Certification metadata: `certification_backend`, `cert_schema_version`, `v3_semantic_certified`, `v3_verdicts`, `v3_outcomes`, `v3_lean_certs`, `rust_certs`, `lean_cert`, `differential_certs`, `scheme_correctness`, `uncertified_reason`
- Provenance & audit trails: `stage_audits`, `claim_provenance`, `toolchain_audit` (emitted when live Lean 4 or an external symbolic engine runs; omitted/`null` otherwise), `symbolic_engines`, `diagnostics`, `open_admits`, `horizon`

### Spec 17 Target `CommandEnvelope` (`plan/verdicts.md` §4)

The unified `CommandEnvelope` schema contract for `--format json` across subcommands is:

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
  "obligations": [],
  "diagnostics": []
}
```

### SARIF v2.1.0 (`--format sarif`)

Subcommands supporting `--format sarif` emit valid SARIF v2.1.0 JSON via `build_sarif(...)` carrying file, line, diagnostic code, severity, and message for every finding (see [Diagnostics Reference](diagnostics.md)).

---

## 4. Explicit Claim Provenance Tags

Defined in `compiler/crates/proofoven-ir/src/provenance.rs` as `ClaimProvenance` and paired with each claim inside `ClaimAuditRecord`:

| Display Tag | Rust Variant | `label()` | Meaning |
| :--- | :--- | :--- | :--- |
| **Lean-Certified** | `LeanKernelV3 { theorem_name, core_digest }` | `"lean-kernel-v3"` | Certified by the live Lean 4 v3 kernel with optional `BLAKE3` core digest |
| **Externally-Verified** | `ExternalEngine { tool, version, model_digest }` | `"external-engine"` | Verified by a pinned external engine (e.g., Tamarin, ProVerif, CryptoVerif, EasyCrypt, Z3) with version and model digest |
| **Heuristic/Estimated** | `HeuristicEstimate { model, assumptions }` | `"heuristic-estimate"` | Produced by an analytical or heuristic estimator under stated assumptions (never a formal proof) |
| **Assumed/Unchecked** | `AssumedOrUnchecked { reason }` | `"assumed-or-unchecked"` | Assumed without proof or left unchecked for the stated reason |

`ToolchainAudit` pairs each active external tool with a `ToolchainPinStatus`: `PinnedMatch`, `VersionMismatch { required, detected }`, `Unavailable`, or `BuiltIn`. Any `VersionMismatch` sets `all_active_pinned = false` and emits an explicit warning.

---

## 5. `StageAudit` ("What Actually Ran") & `CheckOutcome`

To prevent skipped, cached, or timed-out checks from ever masquerading as passes, `compiler/crates/proofoven-ir/src/audit_types.rs` defines two fail-closed audit types used by `proofoven-pipeline` and `oven bake`:

### `StageAudit` & `StageRunStatus`

Each pipeline stage emits a `StageAudit` record:

```text
StageAudit {
  stage:      String,           // e.g. stage1_parse_lower_check, stage1b_infoflow,
                                //      stage2_falsify_and_zk, stage3_prove_and_coverage,
                                //      stage4_certcheck, stage4_lean
  status:     StageRunStatus,   // Ran | Skipped { reason } | Cached | TimedOut | BudgetExhausted { limit }
  digest:     Option<String>,   // input or certificate BLAKE3 digest when available
  elapsed_ms: Option<u64>,
}
```

When a stage is disabled (for example `--no-lean`, `--no-certify`, or `run_infoflow: false`), `stage_audits` explicitly records `Skipped { reason }` rather than omitting the stage or implying it passed.

### `CheckOutcome<W>`

Individual verification and O12 self-consistency checks return `CheckOutcome<W>`:

- `CheckedPass` — the check actually ran and succeeded (`is_pass() == true`)
- `CheckedFail(W)` — the check ran (or failed closed while parsing/validating) and failed (`is_fail() == true`, `has_failure() == true`)
- `Skipped { reason }` — the check did not run because it was inapplicable or skipped (`is_inconclusive() == true`)
- `BudgetExhausted { limit }` — the check hit a timeout or resource limit before reaching a verdict (`is_inconclusive() == true`)

By design, `CheckOutcome<W>` **intentionally omits any `passed_or_skipped` helper** so every caller must handle `Skipped` and `BudgetExhausted` explicitly. For example, in `compiler/crates/proofoven-engines/src/combine/o12.rs`, when a theory has no secrecy lemma, `duality_outcome` is explicitly preserved as `CheckOutcome::Skipped { reason }` rather than reporting `CheckedPass`.
