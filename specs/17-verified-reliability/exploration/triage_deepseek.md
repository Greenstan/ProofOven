# Gate `G-A` Verification & Deduplication Triage — DeepSeek V4.1 Flash 1214

- **Source Auditor Report:** `specs/17-verified-reliability/auditor/DeepSeek_V4_1_Flash_1214_Findings_G-A.md` (25 findings: `0C / 10H / 8M / 7L`)
- **Gate Commit / Binary:** `65f8ea3` (`oven 0.5.1` at `compiler/target/release/oven`, tested with `--format plain` and live Lean 4.16.0 for `audit-axioms`)
- **Deduplication Baseline:** `specs/17-verified-reliability/reports/gate-G-A.md` §4, `specs/17-verified-reliability/exploration/severity_calibration.md`, and all 28 Phase A reports (`S17-A-*`, `DEEP-*`, `R2-*`, `R3-*`, `R4-*`, `R5-*`)
- **Calibration Rubric:** `specs/17-verified-reliability/orchestrator_prompt.md` §6 (`CRITICAL` = can directly change a ProofOven security verdict or certificate; `HIGH` = misleading output / broken documented feature / crash / DoS / host-sec; `MED` = wrong but contained; `LOW` = cosmetic or hygiene)

---

## 1. Summary Counts

### 1.1 By Disposition & Calibrated Severity

| Disposition | `CRITICAL` | `HIGH` | `MED` | `LOW` | Total | `CORE` (`C/H/M/L`) | `PERIPHERAL` (`C/H/M/L`) |
|---|---:|---:|---:|---:|---:|---|---|
| **`CONFIRMED-NEW`** | 4 | 3 | 4 | 4 | **15** | **15** (`4 / 3 / 4 / 4`) | 0 (`0 / 0 / 0 / 0`) |
| **`CONFIRMED-BROADER`** | 3 | 0 | 0 | 0 | **3** | **3** (`3 / 0 / 0 / 0`) | 0 (`0 / 0 / 0 / 0`) |
| **`DUPLICATE`** | 0 | 0 | 4 | 3 | **7** | **7** (`0 / 0 / 4 / 3`) | 0 (`0 / 0 / 0 / 0`) |
| **`NOT-REPRODUCIBLE`** | 0 | 0 | 0 | 0 | **0** | 0 (`0 / 0 / 0 / 0`) | 0 (`0 / 0 / 0 / 0`) |
| **TOTAL** | **7** | **3** | **8** | **7** | **25** | **25** (`7 / 3 / 8 / 7`) | **0** (`0 / 0 / 0 / 0`) |

### 1.2 Net New / Broader Actionable Findings by Core Wave (`18` Actionable: `7C / 3H / 4M / 4L`)

| Core Wave | Actionable (`CONFIRMED-NEW` + `CONFIRMED-BROADER`) | Duplicates | Finding IDs |
|---|---:|---:|---|
| **W1 (Trust Base / Lean Bridge)** | **2** (`2C`) | 0 | `AUD-LEAN-01` (`C`), `AUD-LEAN-02` (`C`, broader) |
| **W2 (Verdicts & Resolution)** | **1** (`1C`) | 0 | `AUD-VERD-01` (`C`, broader) |
| **W3 (Estimator & Bound Algebra)** | **4** (`4C`) | 0 | `AUD-BOUND-01` (`C`), `AUD-BOUND-02` (`C`), `AUD-QUANT-01` (`C`), `AUD-KEY-01` (`C`, broader) |
| **W4 (Solvers & Lattice)** | **1** (`1L`) | 1 (`1L`) | `AUD-SLV-01` (`L`); dup: `AUD-LAT-01` |
| **W6 (Syntax, Types & Static Checks)** | **6** (`3M / 3L`) | 0 | `AUD-SYN-01` (`M`), `AUD-SYN-02` (`M`), `AUD-IR-01` (`M`), `AUD-SYN-03` (`L`), `AUD-TYP-01` (`L`), `AUD-TYP-02` (`L`) |
| **W7 (Evaluator & Stdlib Crypto/Math)** | **4** (`3H / 1M`) | 6 (`4M / 2L`) | `AUD-EVAL-01` (`H`), `AUD-EC-01` (`H`), `AUD-MAT-01` (`H`), `AUD-PROTO-01` (`M`); dups: `AUD-GF-01`, `AUD-EVAL-02`, `AUD-MAT-02`, `AUD-EC-02`, `AUD-MATH-01`, `AUD-HEX-01` |

*(Severity recalibrations: **8 total** — **7 upgrades** to `CRITICAL` (`AUD-LEAN-01`, `AUD-LEAN-02`, `AUD-BOUND-01`, `AUD-BOUND-02`, `AUD-QUANT-01`, `AUD-KEY-01`, `AUD-VERD-01`), **1 downgrade** (`AUD-GF-01` `HIGH → MED` to match `DEEP-EVAL-19`).)*

---

## 2. Master Triage Table (All 25 Findings)

| External ID | Reported Sev | Calibrated Sev | Scope (CORE W# / PERIPHERAL) | Disposition | Phase A Overlap ID(s) | Reproduction Evidence (exact exit code / key output line) |
|---|---|---|---|---|---|---|
| `AUD-SYN-01` | MED | MED | CORE W6 | `CONFIRMED-NEW` | — | `oven check` `rc=1`: `[E_NAME_UNDEFINED] undefined identifier 'a[]'`, `undefined identifier 'o.inner'` (control `a[0] = 9`: `rc=0` `[✓ OK]`) |
| `AUD-SYN-02` | MED | MED | CORE W6 | `CONFIRMED-NEW` | — | `oven check` `rc=1`: `[E_SYN_UNEXPECTED_TOKEN] expected ')', found '+'` on braced `return (1\n + 2)` (indented control: `rc=0` `[✓ OK]`) |
| `AUD-SYN-03` | LOW | LOW | CORE W6 | `CONFIRMED-NEW` | — | `oven check` `rc=1`: ``[E_SYN_UNEXPECTED_TOKEN] `using` overrides must appear at the start of a call argument list`` on `f(using)` (control `return using + 1`: `rc=0`) |
| `AUD-IR-01` | MED | MED | CORE W6 | `CONFIRMED-NEW` | — | `oven check` `rc=0` `[✓ OK]` on `const X = HIDDEN` outside `algebra G:` (`module G:` control `rc=1` `[E_NAME_UNDEFINED]`); `oven compile` `rc=0`: `Big-O : helper: O(1) · helper: O(1)` |
| `AUD-TYP-01` | LOW | LOW | CORE W6 | `CONFIRMED-NEW` | — | `oven check` `rc=0` `[✓ OK]` on `const B: Byte = -1` (control `256`: `rc=1` `[E_TYPE_MISMATCH]`); `oven test` `rc=1`: `Byte value out of range: -1 is not in 0..=255` |
| `AUD-TYP-02` | LOW | LOW | CORE W6 | `CONFIRMED-NEW` | — | `oven check` `rc=0` `[✓ OK]` on `add2(1, a = 2, b = 3)`; `oven test` `rc=1`: `✗ FAIL duplicate argument for parameter 'a'` |
| `AUD-GF-01` | HIGH | **MED** | CORE W7 | `DUPLICATE` | `DEEP-EVAL-19` | Exact duplicate of `DEEP-EVAL-19` (item 3, `compiler/crates/proofoven-eval/src/stdlib/math.rs:1588-1595`: low-degree `GF(2^4, 0x03)` promoted to `0x13` / `GF(2^8, 0x1b)` to `0x11b`) |
| `AUD-EVAL-01` | HIGH | HIGH | CORE W7 | `CONFIRMED-NEW` | — | `oven roast --seed 1` `rc=0`: `TLP.unlock` on `[1, 2, 3]` prints `list_res=0x010203 eq_bytes=true` (controls `str_ctl=abc`, `int_ctl=42`) |
| `AUD-EC-01` | HIGH | HIGH | CORE W7 | `CONFIRMED-NEW` | — | `oven roast --seed 1` `rc=0`: `B0=00...0001`, `B1=6666...6658` (byte-reversed Ed25519, not RFC 9496 `00...00` / `e2f2ae0a...2d76`); `id.to_hex != tors2.to_hex` |
| `AUD-EVAL-02` | MED | MED | CORE W7 | `DUPLICATE` | `DEEP-EVAL-19` | Exact duplicate of `DEEP-EVAL-19` (items 1–2, `compiler/crates/proofoven-eval/src/eval.rs:9278-9289` `compare_values` cross-ring/field `<` & unnormalized `ModInt`/`GfElem`) |
| `AUD-MAT-01` | HIGH | HIGH | CORE W7 | `CONFIRMED-NEW` | — | `oven roast` `rc=0`: `det_S=GF(2^8)(0x00)` yet `rref_S=[[1, 0, 0], [0, 1, 0], [0, 0, 1]]`, `inv_S_00=91201011...39839` (BN254), `mat_mul=[[7607, 4142], [436, 17199]]` vs `op_mul` GF values |
| `AUD-MAT-02` | MED | MED | CORE W7 | `DUPLICATE` | `R3-VM-14` | Exact duplicate of `R3-VM-14` (`compiler/crates/proofoven-eval/src/vm.rs:4706,4877` & `eval.rs:3650,9047` `.unwrap_or` swallowing matrix field-coercion errors) |
| `AUD-EC-02` | MED | MED | CORE W7 | `DUPLICATE` | `DEEP-EVAL-05` | Exact duplicate of `DEEP-EVAL-05` (item 2, `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2715-2726`: `P256.is_on_curve` accepts non-canonical `G.x + p`) |
| `AUD-MATH-01` | LOW | LOW | CORE W7 | `DUPLICATE` | `DEEP-EVAL-18` | Exact duplicate of `DEEP-EVAL-18` (item 1, `compiler/crates/proofoven-eval/src/stdlib/math.rs`: `abs(-(2^127))` wraps to negative `i128::MIN`) |
| `AUD-LEAN-01` | HIGH | **CRITICAL** | CORE W1 | `CONFIRMED-NEW` | — | Live Lean 4 `oven audit-axioms --lean-root <copy>` `rc=0`: `[✓ AUDIT CLEAN]`, `CLEAN (0 forbidden axiom(s), 783 theorem(s) checked)` with `def quoteChar : Char := '"'` + `axiom hiddenEvilAxiom : False` (control `'a'`: `rc=5`, `ok=False`) |
| `AUD-BOUND-01` | HIGH | **CRITICAL** | CORE W3 | `CONFIRMED-NEW` | — | `oven bake --no-lean` `rc=0`: `[◐ PAR-BAKED] t claimed=negl(lambda) summed=2^lambda / 2^lambda (bound valid)` (control `1 / 2^16`: `rc=5`, `[🔥 BURNT]`, `E_REDUCTION_FALSIFIED`) |
| `AUD-VERD-01` | MED | **CRITICAL** | CORE W2 | `CONFIRMED-BROADER` | `DEEP-AUX-04` | `oven check` `rc=0` `[✓ OK]` and `oven bake --no-lean` `rc=0` `[◌ PROOFED]` for undeclared `B.Foo is IND_CPA` when `A.Foo` exists (control `B.Bar`: `check rc=3` / `bake rc=3` `[◔ UNDERBAKED]` `[E_PROVER_UNBOUND_GAME]`) |
| `AUD-SLV-01` | LOW | LOW | CORE W4 | `CONFIRMED-NEW` | — | Library-only source check confirmed at `compiler/crates/proofoven-solver/src/qf_ff.rs:768-779` (`uni_monic` trims zero poly to `len==0`) & `:902-910` (`if f.len() <= 1 { return Some(Vec::new()); }`) |
| `AUD-LAT-01` | LOW | LOW | CORE W4 | `DUPLICATE` | `R2-SLV-09` | Exact duplicate of `R2-SLV-09` (item 1, `compiler/crates/proofoven-lattice/src/rsa_audit.rs:300,354,392,444`: `coppersmith_small_root`/`coppersmith_factor_roots` return `[]` for `x_bound == 0`) |
| `AUD-BOUND-02` | HIGH | **CRITICAL** | CORE W3 | `CONFIRMED-NEW` | — | `oven bake --no-lean` `rc=0`: `[◐ PAR-BAKED] dup_numer claimed=q_H / 2^lambda summed=q_H + q_H / 2^lambda (bound valid)` (control `(q_H + 1) / 2^lambda`: `rc=5`, `[🔥 BURNT]`, `E_LEAN_BOUND_MISMATCH`) |
| `AUD-HEX-01` | LOW | LOW | CORE W7 | `DUPLICATE` | `R2-STD-12` | Exact duplicate of `R2-STD-12` (item 4, `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:109-129`: `Hex.decode`/`Hex` left-pad odd-length hex `"f" -> 0x0f`) |
| `AUD-LEAN-02` | HIGH | **CRITICAL** | CORE W1 | `CONFIRMED-BROADER` | `S17-A-12` | Live Lean 4 `oven audit-axioms --lean-root <copy>` `rc=0`: `[✓ AUDIT CLEAN]`, `CLEAN (0 forbidden axiom(s), 783 theorem(s) checked)` with `@[simp ] axiom hiddenAttrAxiom : False` + `@[simp ] theorem hiddenAttrFalse : False` (control `@[simp]`: `rc=5`, `ok=False`) |
| `AUD-QUANT-01` | HIGH | **CRITICAL** | CORE W3 | `CONFIRMED-NEW` | — | Spec 16 `specs/16-soundness-remediation/fixtures/es11_pqguard_name.oven` parse-fails (`rc=1`, `invalid refine target: bit count '0'`); on fixed QROM theorem with `assuming RSA, MLWE`, `hybrid_rsa_mlwe` (`bound: 0`) bakes `rc=0` `[◌ PROOFED]` while identical `rsa_mlwe_check` bakes `rc=5` `[🔥 BURNT]` `[E_ADEQ_QUANTUM_BROKEN_ASSUMP]` |
| `AUD-KEY-01` | HIGH | **CRITICAL** | CORE W3 | `CONFIRMED-BROADER` | `DEEP-LAT-06`, `S17-A-08`, `R4-IR-01` | `oven bake --no-lean` `rc=0` `[◐ PAR-BAKED]` `Provable: 128.0 b ✓ OK` for `key = b xor b` (all-zero key), `key = b \|\| b` (`Bits(64)`), and `key = b[0:1]` (8-bit slice) vs literal zero-key control `rc=4` `[⚠ BURNT (WEAK)]` `Provable: 0.0 b` |
| `AUD-PROTO-01` | MED | MED | CORE W7 | `CONFIRMED-NEW` | — | `oven test` `rc=1` (`✗ FAIL cannot compare Map and Unit`) on `assert(r.aborted == None)` with party named `aborted`; `oven roast` `rc=0` shows `r.aborted` overwritten by party map and `r.views` masking party `views` |

---

## 3. Detailed Notes on Actionable Findings & Severity Recalibrations

### 3.1 `CONFIRMED-NEW` Findings (15)

1. **`AUD-LEAN-01` (`HIGH → CRITICAL`, `CORE W1`):**
   - `compiler/crates/proofoven-lean-bridge/src/audit.rs:13-67` (`strip_comments_and_strings`) handles `"` string literals but not Lean character literals like `'"'`. A single `def quoteChar : Char := '"'` opens an unterminated string in the scanner, blinding `contains_sorry_token`, `extract_soundness_theorems`, `extract_qualified_theorems`, and `extract_declared_axioms` for the rest of the file.
   - **Recalibration (`HIGH → CRITICAL`):** Directly flips live Lean 4 `oven audit-axioms` from `✗ AUDIT FAILED (rc=5)` to `✓ AUDIT CLEAN (rc=0, 0 forbidden axiom(s))` with a live `axiom : False` compiled into `ProofOven.Kernel`, undermining the TCB axiom guarantee.

2. **`AUD-BOUND-01` (`HIGH → CRITICAL`, `CORE W3`):**
   - `compiler/crates/proofoven-prover/src/bound_algebra.rs:1609-1612` (`negl_covers`) accepts any `StatTerm::Pow2Ratio { numer, pow2_sym }` whenever `pow2_sym == "lambda"` (or matches `Negl(p)`), ignoring `numer`. Consequently `2^lambda / 2^lambda = 1` is accepted as `<= negl(lambda)` (`bound valid`). Distinct from `DEEP-LAT-05` (negative claimed terms) and Spec 16 `ES-14` (`estimator.rs` concrete `negl(lambda) -> lambda`).
   - **Recalibration (`HIGH → CRITICAL`):** Directly flips `oven bake` from `🔥 BURNT (bound INVALID, rc=5)` to `◐ PAR-BAKED (bound valid, rc=0)` on a constant-1 loss.

3. **`AUD-BOUND-02` (`HIGH → CRITICAL`, `CORE W3`):**
   - `compiler/crates/proofoven-prover/src/bound_algebra.rs:2298-2317` (`numer_dominated_by`) splits `Pow2Ratio` numerators on `+` and checks set inclusion (`b_atoms.contains(a)`), discarding multiplicity. Any repeated summand (`(q_H + q_H) / 2^lambda`, `(delta + delta + q_H)^2 / 2^lambda`) is accepted as `<= q_H / 2^lambda` / `(delta + q_H)^2 / 2^lambda`.
   - **Recalibration (`HIGH → CRITICAL`):** Directly flips `oven bake` from `🔥 BURNT (bound INVALID, E_LEAN_BOUND_MISMATCH, rc=5)` to `◐ PAR-BAKED (bound valid, rc=0)` on doubled/multiplied losses.

4. **`AUD-QUANT-01` (`HIGH → CRITICAL`, `CORE W3`):**
   - Spec 16 `ES-11` (`specs/16-soundness-remediation/plan.md:241`) was marked fixed (`✔`), yet `compiler/crates/proofoven-prover/src/prover.rs:7617-7646` (`has_pq_hybrid_guard`) — plus the twin `is_pq_hybrid_assumption` helpers in `compiler/crates/proofoven-certcheck/src/hop.rs:265-282` and `hop_v2.rs:579-596` — remain substring checks (`contains("hybrid")` + PQ token). Worse, `specs/16-soundness-remediation/fixtures/es11_pqguard_name.oven` parse-fails on `target: quantum 0 bits` (`rc=1`), causing `specs/16-soundness-remediation/tools/run_fixtures.py` (which checks for `◌ PROOFED` absent) to falsely report the `es11` row as passing!
   - **Recalibration (`HIGH → CRITICAL`):** On a valid QROM theorem assuming `RSA, MLWE` (`bound: 0`), naming it `hybrid_rsa_mlwe` directly flips `oven bake --no-lean` from `🔥 BURNT (rc=5, E_ADEQ_QUANTUM_BROKEN_ASSUMP)` (`rsa_mlwe_check`) to `◌ PROOFED (rc=0)`.

5. **`AUD-EVAL-01` (`HIGH`, `CORE W7`):**
   - Both duplicated typed-message codecs (`compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs:3545-3605` and `frontier.rs:277-339`) map every non-primitive value (`List`, `Map`, `Tuple`, `Float`, etc.) to tag `0x01` (the `Bytes` tag), silently corrupting structured messages into raw `Bytes` across `TLP`, `BroadcastEnc`, `TraitorTracing`, `ABE`, `iO`, and `LatticeTLP`.

6. **`AUD-EC-01` (`HIGH`, `CORE W7`):**
   - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2067-2079, 2694-2697` (`ed_affine_to_be_bytes`) serializes `Ristretto255` points as byte-reversed Ed25519 coordinates rather than RFC 9496 ristretto255 canonical encodings (`B0=...0001` instead of 32 zero bytes; `B1=6666...6658` instead of `e2f2ae0a...2d76`). We additionally verified that distinct representatives in the same Ristretto equivalence class (`identity` vs 2-torsion `(0, p-1)`, `G` vs `G + tors2`) produce different `to_hex` outputs, violating Ristretto's canonical cofactor-abstraction invariant across DLEQ/transcript hashing.

7. **`AUD-MAT-01` (`HIGH`, `CORE W7`):**
   - `compiler/crates/proofoven-eval/src/stdlib/math.rs:2054-2065, 2183-2191, 2233-2290` (`mat_mul`, `rref`, `inv`) call `read_matrix_big` which discards `Matrix.field` metadata and defaults `rref`/`inv` to the BN254 prime. A singular `GF(2^8, 0x11B)` matrix with `det(S) == 0` yields `rref(S) == I` and a bogus 3×3 BN254 integer inverse from `inv(S)`. Distinct from `DEEP-EVAL-13` (composite `Z(m)`) and `R3-VM-08`/`09` (ragged/non-square matrices).

8. **`AUD-SYN-01` (`MED`, `CORE W6`):**
   - `compiler/crates/proofoven-syntax/src/parser.rs:8294-8330` (`expr_to_pattern`/`expr_base_name`) flattens nested lvalues (`a[0][1] = 9`, `o.inner.y = 8`, `s.arr[0] = 7`) into synthetic identifier strings `a[]`, `o.inner`, `s.arr`, causing `E_NAME_UNDEFINED` / runtime failure.

9. **`AUD-SYN-02` (`MED`, `CORE W6`):**
   - `compiler/crates/proofoven-syntax/src/parser.rs:6929-6934, 7395-7398` terminate Pratt infix and postfix parsing on line breaks whenever `in_braced_block` is true, without checking paren/bracket nesting, rejecting valid multiline expressions like `return (1\n + 2)` inside `{ ... }` blocks.

10. **`AUD-IR-01` (`MED`, `CORE W6`):**
    - `compiler/crates/proofoven-ir/src/typecheck.rs:8521-8526` (`collect_scope_declared_names`) flattens `TopDecl::Algebra` body declarations into outer scope (unlike `module`), and `compiler/crates/proofoven-ir/src/lower.rs:593-603` visits algebra bodies without pushing a namespace, causing outer visibility leaks and duplicate unqualified lowered names (`helper: O(1) · helper: O(1)`).

11. **`AUD-PROTO-01` (`MED`, `CORE W7`):**
    - `compiler/crates/proofoven-eval/src/eval.rs:5593-5624` (`exec_protocol`) and `:7200-7228` (`exec_functionality_instance_named_inputs`) store party outputs and reserved metadata (`aborted`, `views`, `delivered`, `leakage`, `state`) in the same flat result map. Parties named `aborted` or `views` overwrite `r.aborted` (breaking `r.aborted == None`) or are overwritten by `r.views` (losing `r.views.output`). Distinct from `DEEP-EVAL-10` (shared flat variable scope across parties).

12. **`AUD-SYN-03` (`LOW`, `CORE W6`):**
    - `compiler/crates/proofoven-syntax/src/parser.rs:8128-8137` (`parse_single_call_arg`) unconditionally rejects contextual keyword `using` in call arguments (`f(using)`, `f(using = 1)`), even though `using` is accepted as a parameter/variable name.

13. **`AUD-TYP-01` (`LOW`, `CORE W6`):**
    - `compiler/crates/proofoven-ir/src/typecheck.rs:10642-10661` checks only `Expr::Int` for `CanonType::Byte`, missing `Expr::Unary(Neg, Int)` (`const B: Byte = -1` passes `check` `rc=0` and fails at runtime).

14. **`AUD-TYP-02` (`LOW`, `CORE W6`):**
    - `compiler/crates/proofoven-ir/src/typecheck.rs:11649-11676` (`check_call_arity`) checks positional arity and named-argument existence independently without detecting positional+named overlap (`add2(1, a = 2, b = 3)` passes `check` `rc=0` and fails at runtime). (Incomplete Spec 14 `SYN-20`; distinct from `DEEP-SYN-03` arg-type erasure and `R4-IR-09` stdlib runtime arg dropping.)

15. **`AUD-SLV-01` (`LOW`, `CORE W4`):**
    - Library-only API defect in `compiler/crates/proofoven-solver/src/qf_ff.rs:768-779, 902-910`: `uni_monic` trims the zero polynomial to `vec![]`, and `univariate_roots` returns `Some([])` for `f.len() <= 1` instead of all elements of `F_p` (or `None`/error). Verified by direct source inspection; `solve_qfff_inner` strips zero polynomials during `groebner_basis` before calling `univariate_roots`, keeping this contained to direct Rust API callers.

### 3.2 `CONFIRMED-BROADER` Findings (3)

1. **`AUD-VERD-01` (`MED → CRITICAL`, `CORE W2`, extends `DEEP-AUX-04`):**
   - **What is new beyond `DEEP-AUX-04`:** `DEEP-AUX-04` documented leaf-name matching in `scope_matches_ident` (`compiler/crates/proofoven-cli/src/bake.rs:2383-2420`), which caused a `SOUND-FN` (false burn of `SecureMod.Cipher` by `LegacyMod.Cipher`). `AUD-VERD-01` reveals the dual **`FAIL-OPEN`** bug in `validate_claim_notion_resolution` (`bake.rs:1928-1932`): an undeclared module-qualified claim `B.Foo is IND_CPA` is accepted whenever `A.Foo` exists because only the leaf `"Foo"` is matched.
   - **Recalibration (`MED → CRITICAL`):** Independent live verification showed this affects `oven bake` as well as `oven check`: with a valid hop proof, `claim: B.Foo is IND_CPA` bakes **`◌ PROOFED` (`rc=0`)** (with only `W_PROVER_UNBOUND_GAME`), whereas control `B.Bar is IND_CPA` fails closed as **`◔ UNDERBAKED` (`rc=3`, `E_PROVER_UNBOUND_GAME`)**.

2. **`AUD-LEAN-02` (`HIGH → CRITICAL`, `CORE W1`, extends `S17-A-12`):**
   - **What is new beyond `S17-A-12`:** `S17-A-12` noted `extract_qualified_theorems` (`audit.rs:212`) skips `private` theorems and `AxiomAudit.lean` omits `CoreV3*`. `AUD-LEAN-02` demonstrates that the hard-coded exact-token attribute whitelist (`"@[simp]" | "@[inline]"`) in both `extract_qualified_theorems` (`audit.rs:199-209`) and `extract_declared_axioms` (`audit.rs:295-304`) skips *public* theorems and *declared custom axioms* carrying valid space-padded or multi-token attributes (`@[simp ]`, `@[simp, norm_cast]`, multi-line attributes).
   - **Recalibration (`HIGH → CRITICAL`):** Directly flips live Lean 4 `oven audit-axioms` from `✗ AUDIT FAILED (rc=5)` to `✓ AUDIT CLEAN (rc=0, 0 forbidden axiom(s))` while a custom `axiom : False` and public `theorem : False` are compiled into `ProofOven.Kernel`.

3. **`AUD-KEY-01` (`HIGH → CRITICAL`, `CORE W3`, extends `DEEP-LAT-06`, `S17-A-08`, `R4-IR-01`):**
   - **What is new beyond `DEEP-LAT-06` / `S17-A-08` / `R4-IR-01`:** Phase A documented keyspace bypasses via parameter renaming (`S17-A-08`), `Stmt::Assign` / tuples / `keyspace_cappable: false` (`DEEP-LAT-06`), and `const` / unrelated-scheme shadowing (`R4-IR-01`). `AUD-KEY-01` uncovers an unsound inline entropy algebra inside `compiler/crates/proofoven-prover/src/keyspace.rs:231-279` (`expr_entropy_bits`): `Xor` returns `max(l, r)` (crediting `b xor b == 0` with full 128-bit entropy), `Concat` returns `l + r` (double-counting `b || b` from 64 bits to 128 bits), and `Index`/`Slice` return the full base entropy (crediting 8-bit `b[0:1]` with 128 bits) — bypassing the keyspace cap even inline without `Stmt::Assign` or renames.
   - **Recalibration (`HIGH → CRITICAL`):** Directly flips `oven bake` from `⚠ BURNT (WEAK)` (`0.0 b`, `rc=4`) to `◐ PAR-BAKED` (`128.0 b ✓ OK`, `rc=0`) on an all-zero key, matching the §6 calibration of `S17-A-08`, `DEEP-LAT-06`, and `R4-IR-01`.

### 3.3 Additional Severity Recalibration (Duplicate)

- **`AUD-GF-01` (`HIGH → MED`, `DUPLICATE` of `DEEP-EVAL-19`):** Downgraded from `HIGH` to `MED` to align with `DEEP-EVAL-19`'s Phase A calibration (`wrong but contained` edge case when passing a low-degree polynomial mask to `GF(2^n, poly)`).

### 3.4 `NOT-REPRODUCIBLE` Findings (0)

None — all 18 non-duplicate findings reproduced cleanly on the audited `oven 0.5.1` binary / live Lean 4.16.0 (or exact source check for library-only `AUD-SLV-01`).
