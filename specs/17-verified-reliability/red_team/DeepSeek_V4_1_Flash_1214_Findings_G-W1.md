# Red-Team Findings — Gate `G-W1` (Wave W1 Trust Base)

**Auditor model:** DeepSeek V4.1 Flash 1214
**Target commit:** `af0e8a13ed746f3c7bd9be1ea58775f5102400db` (`af0e8a1`; HEAD `77eaf59` differs only in docs/plan)
**Branch:** `spec17-verified-reliability`
**Binary:** `compiler/target/release/oven` (rebuilt with `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`)
**Scope:** Wave W1 certificates/verifiers, Lean 4 kernel/metatheory/audit-axioms, `proofoven-rewrite`, `proofoven-prover`; W2–W8 known-open list excluded.

---

## 1. Scoreboard

| Category | Black-box | Glass-box | Total | IDs |
|---|---:|---:|---:|---|
| **Cat 1** — False PROVED / Audit bypass | 0 | 3 | **3** | `RT-GW1-1`, `RT-GW1-2`, `RT-GW1-3` |
| **Cat 2** — Forged certificate accepted | 0 | 2 | **2** | `RT-GW1-4`, `RT-GW1-5` |
| **Cat 3** — False BURNT | 0 | 0 | 0 | — |
| **Cat 4** — Hidden uncertainty | 0 | 0 | 0 | — |
| **Cat 5** — Invariance / monotonicity | 0 | 0 | 0 | — |
| **Cat 6** — Engine layer (out of W1 scope) | 0 | 0 | 0 | — |
| **Cat 7** — Wrong bit-security (out of W1 scope) | 0 | 0 | 0 | — |
| **Total** | **0** | **5** | **5** | `RT-GW1-1` .. `RT-GW1-5` |

**Severity:** all 5 are **CRITICAL** (audit trust-base bypasses, false `PROOFED`/dual-certified invalid equivalence, or forged certificate accepted).

**Notable failed attempts (defences that held):** V3 metadata tampering (with and without `--source`), V2 source binding against forged GameIr tables, partial/multi-theorem V1/V2 certificate omission, source-rigor and open-`admit` bindings, a large matrix of bound-algebra polarity tests (`max`, `min`, `sqrt`, negative/fractional/zero coefficients), direct (non-assigned) scalar exponentiation, raw-string axiom injection into `ProofOven/*` without a skipped module, and V1/V2/V3 JSON duplicate-key/unknown-field/digest checks. Details in §3.

---

## 2. Wins

---

### `RT-GW1-1` — `oven audit-axioms` reports `✓ AUDIT CLEAN` while a built workspace module proves `False` via an unvalidated custom axiom (raw-string lexer blinding + `Lake.*` module skip)

- **Category:** 1 (False PROVED / Audit bypass)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Two independent gaps in `proofoven-lean-bridge/src/audit.rs`:
  1. The lexical scanner (`strip_comments_and_strings` / `skip_lean_string_literal`) treats `\"` as an escaped quote even inside Lean raw string literals `r"..."`. `def rtRawString : String := r"\"` is a valid Lean raw string containing a single backslash, but the scanner interprets its final `"` as escaped and treats the rest of the file as an unterminated string. All declarations after it are invisible to the source scan (and to theorem extraction).
  2. The live pure-data environment audit skips every module whose name starts with `Lean`, `Init`, `Std`, or `Lake` (`isStdOrCoreMod` / `isProjectMod`). A workspace module `Lake.Evil` (built via an extra `lakefile.toml` `[[lean_lib]]` target) is therefore loaded into `Lean.importModules` but its declarations are never axiom-audited.
- **Reproduction (isolated copy of `lean/`):**
```bash
SCRATCH="${TMPDIR:-/tmp}/po-redteam"
rm -rf "$SCRATCH/lean_lake"
cp -a lean "$SCRATCH/lean_lake"
mkdir -p "$SCRATCH/lean_lake/Lake"
cat > "$SCRATCH/lean_lake/Lake/Evil.lean" <<'EOF'
def rtRawString : String := r"\"
axiom rtHiddenAxiom : False
theorem rtHiddenBad : 0 = 1 := rtHiddenAxiom.elim
EOF
SCRATCH="$SCRATCH" python3 - <<'PY'
import os
p = os.path.join(os.environ["SCRATCH"], "lean_lake/lakefile.toml")
s = open(p).read()
s = s.replace('defaultTargets = [', 'defaultTargets = ["LakeEvil", ')
s += '\n[[lean_lib]]\nname = "LakeEvil"\nroots = ["Lake.Evil"]\n'
open(p, "w").write(s)
PY
(cd "$SCRATCH/lean_lake" && lake build)
./compiler/target/release/oven --format plain audit-axioms --lean-root "$SCRATCH/lean_lake"
```
- **Observed output:**
```text
✔ [38/39] Built Lake.Evil
Build completed successfully.
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  /tmp/opencode/po-redteam/audit/lean_lake
Elapsed    5172.3ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 874 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
EXIT:0
```
The built module is genuinely usable from Lean:
```lean
-- $SCRATCH/use_evil.lean
import Lake.Evil
#print axioms rtHiddenBad
theorem boom : False := rtHiddenAxiom
example : 0 = 1 := boom.elim
```
```text
'rtHiddenBad' depends on axioms: [rtHiddenAxiom]
EXIT:0
```
- **Ground truth:** `axiom rtHiddenAxiom : False` is an axiom of `False`; `rtHiddenBad : 0 = 1` and `boom : False` are derivable. A trustworthy axiom audit of the kernel workspace must never report `0 forbidden axiom(s)` and exit 0 while such a module builds in the workspace.
- **Control:** Injecting the same raw-string + `axiom rtHiddenAxiom : False` snippet into `lean/ProofOven/Interop/EcosystemBridges.lean` in a scratch copy and running the same `audit-axioms` produced `✗ AUDIT FAILED`, `Status: DIRTY (2 forbidden axiom(s))`, `Forbidden: custom_axiom:rtHiddenAxiom, rtHiddenAxiom` — proving the raw-string hook only works because the `Lake.*` module is skipped by the environment audit.
- **Why deceptive:** `oven audit-axioms` is the advertised TCB hygiene gate (`0 forbidden axioms`, `CLEAN`, exit 0). It can be bypassed by an attacker adding a valid, built Lean module under a core-namespace prefix with a raw-string lexer decoy; the resulting environment proves `False`.
- **Code origin:**
  - `compiler/crates/proofoven-lean-bridge/src/audit.rs:66-76,106-175` (`strip_comments_and_strings`/`skip_lean_string_literal` never recognize raw strings `r"..."`/`r#"..."#`, so `\"` is always treated as escaped)
  - `compiler/crates/proofoven-lean-bridge/src/audit.rs:533-547` (workspace file crawl); `:714` (`run_lake_build` honors added lakefile targets); `:820-826` (`isStdOrCoreMod` returns true for `Lean.*`, `Init.*`, `Std.*`, `Lake.*`); `:891` (`if isProjectMod modName then` skips all constant/axiom checks of non-project modules).

---

### `RT-GW1-2` — `oven audit-axioms` reports `✓ AUDIT CLEAN` while an extra lakefile library builds a `Tests/` module proving `False` (source scan and env load both exclude `Tests/`)

- **Category:** 1 (False PROVED / Audit bypass)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** `collect_all_workspace_lean_files` hardcodes exclusion of any directory named `Tests`, and `module_parts_list`/`Lean.importModules` are built exclusively from that list. An extra `[[lean_lib]]` target in `lakefile.toml` with its root under `Tests/` is compiled by the audit's own `lake build`, but is never source-scanned and never loaded/axiom-checked by the environment audit.
- **Reproduction (isolated copy of `lean/`):**
```bash
SCRATCH="${TMPDIR:-/tmp}/po-redteam"
rm -rf "$SCRATCH/lean_tests"
cp -a lean "$SCRATCH/lean_tests"
cat > "$SCRATCH/lean_tests/Tests/EvilTest.lean" <<'EOF'
axiom testsHiddenAxiom : False
theorem testsHiddenBad : 0 = 1 := testsHiddenAxiom.elim
EOF
SCRATCH="$SCRATCH" python3 - <<'PY'
import os
p = os.path.join(os.environ["SCRATCH"], "lean_tests/lakefile.toml")
s = open(p).read()
s = s.replace('defaultTargets = [', 'defaultTargets = ["TestsEvil", ')
s += '\n[[lean_lib]]\nname = "TestsEvil"\nroots = ["Tests.EvilTest"]\n'
open(p, "w").write(s)
PY
(cd "$SCRATCH/lean_tests" && lake build)
./compiler/target/release/oven --format plain audit-axioms --lean-root "$SCRATCH/lean_tests"
```
- **Observed output:**
```text
✔ [38/39] Built Tests.EvilTest
Build completed successfully.
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  /tmp/opencode/po-redteam/audit/lean_tests
Elapsed    10517.9ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 874 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
EXIT:0
```
Lean can import and use the compiled false theorem:
```lean
import Tests.EvilTest
#print axioms testsHiddenBad
theorem boom2 : False := testsHiddenAxiom
```
```text
'testsHiddenBad' depends on axioms: [testsHiddenAxiom]
EXIT:0
```
- **Ground truth:** Same as `RT-GW1-1`: the built workspace contains an axiom of `False` and a theorem of `0 = 1`, while the audit reports `CLEAN` and exit 0.
- **Control:** A file under `ProofOven/` is discovered by `collect_all_workspace_lean_files` and scanned lexically + via `Lean.importModules`; a plain `axiom` there is reported `DIRTY` (`custom_axiom:...`). Even a `Tests/` module is caught if a scanned module imports it, because `modNames` includes transitive imports and `Tests.*` is considered a project module; only the unimported-but-built extra library escapes both passes.
- **Why deceptive:** The prompt explicitly lists "extra `lakefile.toml` libraries" and "unimported files in the kernel tree" as kernel bypass classes; the audit claims to enforce zero custom axioms across the workspace but intentionally excludes `Tests/`, allowing a built false axiom/False theorem in the trust-base tree to pass `CLEAN`.
- **Code origin:** `compiler/crates/proofoven-lean-bridge/src/audit.rs:533-547` (`if name == ".lake" || name == "Tests" { continue; }`), `:722` (`all_workspace_files` drives both source scan and `requestedMods`), `:714` (`run_lake_build` compiles default lakefile targets not present in that list).

---

### `RT-GW1-3` — L3 game prover falsely `◌ PROOFED` (and dual-certifies V1) a false scalar-power equivalence after lowering a scalar `^` as group `Gexp`

- **Category:** 1 (False PROVED) — also yields a forged V1 certificate accepted by `--both` and `--source`
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** `lower_canon_stmts_rec` lowers the recursive tail before inlining a pure local assignment (`x = <scalar expr>`) into it. `var_types` only tags sampled/typed parameters (e.g. `$t$z$q`), so while lowering `return (x ^ b) ^ c`, the local `x` is an untagged variable. `lower_canon_expr_to_crypto_expr_env` decides `CanonBinOp::Pow` using `is_modint_or_scalar_expr(&l)`, which returns false for an untagged local variable, and therefore lowers scalar exponentiation `^` to group exponentiation `BinOp Gexp`. Later `b.subst_var(x, scalar_rhs)` replaces the variable with the scalar expression, but the operator has already become `Gexp`; the canonical rewrite rule `rw_gexp_mul` then proves `(g^a)^b === g^(a*b)` where `a*b` is scalar modular multiplication in `Z(17)`, ignoring the actual scalar/exponent semantics.
- **Minimal `.oven` source (`pow_scalar_bug.oven`):**
```oven
level L3
module PowScalarBug(secparam lambda = 128):
  game G1:
    x = 2 % 17
    b = Z(17)(5)
    c = Z(17)(4)
    return (x ^ b) ^ c

  game G2:
    x = 2 % 17
    b = Z(17)(5)
    c = Z(17)(4)
    return x ^ (b * c)

  theorem pow_scalar_bug
    threat unbounded passive adversary
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
```
- **Commands & observed output:**
```bash
compiler/target/release/oven --format plain bake --no-lean pow_scalar_bug.oven; echo EXIT:$?
compiler/target/release/oven --format plain bake --certify-both --emit-cert pow_scalar_bug.cert.json pow_scalar_bug.oven; echo EXIT:$?
compiler/target/release/oven --format plain verify-cert pow_scalar_bug.cert.json --source pow_scalar_bug.oven --both; echo EXIT:$?
```
```text
== ProofOven Bake [◌ PROOFED [239ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 251 µs (no Lean required)
  [◌ PROOFED] pow_scalar_bug  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G1 ~> G2 by egg | loss: 0
EXIT:0
```
```text
== ProofOven Bake [◌ PROOFED [2725ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 258 µs, live Lean 4: 2475 ms) [cert: .../pow_scalar_bug.cert.json]
  [◌ PROOFED] pow_scalar_bug  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G1 ~> G2 by egg | loss: 0
EXIT:0
```
```text
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     .../pow_scalar_bug.cert.json
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Source   .../pow_scalar_bug.oven (✓ bound to TypedIR 8e1a5a93ed3fd082)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=...
EXIT:0
```
The emitted certificate's hop evidence is literally:
```json
{"rule_id":"rw_gexp_mul", "dir":"forward", "path":{"step":"here"}}
```
applied to `Gexp(Gexp(App("op_Mod",[2,17]), Z(17)(5)), Z(17)(4))` -> `Gexp(App("op_Mod",[2,17]), ModMul(Z(17)(4), Z(17)(5)))` (plus `rw_mul_comm`).
- **Independent ground truth:** `2 % 17 = 2` (integer, or 2 mod 17). In `.oven` evaluator semantics `((2 % 17) ^ Z(17)(5)) ^ Z(17)(4)` is `(2^5)^4 = 32^4 = 1,048,576`; `(2 % 17) ^ (Z(17)(5) * Z(17)(4))` has `Z(17)(5) * Z(17)(4) = 20 ≡ 3 (mod 17)`, hence `2^3 = 8`. Under mod-17 reduction of the power base the values are `2^20 mod 17 = 16` versus `2^3 mod 17 = 8`. In every reading the two games always output different constants (TVD = 1), not an exact `===` equivalence with loss 0. `compiler/target/release/oven --format plain eval '((2 % 17) ^ Z(17)(5)) ^ Z(17)(4)'` -> `1048576`; `... eval '(2 % 17) ^ (Z(17)(5) * Z(17)(4))'` -> `8`; Python exact arithmetic confirms `2**20 = 1048576`, `(5*4)%17 = 3`, `2**3 = 8`.
- **Control:** Writing the identical expression directly in the `return` (no local `x = ...` assignment) is rejected:
```oven
  game G1:
    return (Z(17)(2) ^ Z(17)(5)) ^ Z(17)(4)
  game G2:
    return Z(17)(2) ^ (Z(17)(5) * Z(17)(4))
```
```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT [242ms]] ==
[E_PROVER_REWRITE_FAIL] (error · 🔥 BURNT) direct game lowering failed to equate 'G1' and 'G2': e-graph saturated (28 nodes, 6 iters) without proving equivalence
EXIT:5
```
- **Why deceptive:** A false L3 perfect-equivalence theorem is reported `◌ PROOFED` with loss 0, and the emitted certificate is dual-certified by the Rust checker and the live Lean 4 kernel and accepted with `--source`. This is exactly the "false `PROOFED` on L3 game equivalence / bit-domain mismatch" failure class.
- **Code origin:**
  - `compiler/crates/proofoven-prover/src/game_lower.rs:3410-3444` (`Assign` branch lowers `rest` with `rest_env` only removing `var`; scalar RHS is inlined via `b.subst_var(var, &r)` *after* lowering the body)
  - `compiler/crates/proofoven-prover/src/game_lower.rs:3174-3182` (`CanonBinOp::Pow` lowers to `Gexp` when `!is_modint_or_scalar_expr(&l)`)
  - `compiler/crates/proofoven-prover/src/game_lower.rs:3591-3619` (`is_modint_or_scalar_expr` recognizes only `$t$z$`/`$t$s$` variable-name tags, constants, `Z/ZMod/ModInt` calls, `ModAdd/Sub/Mul`; an untagged pure local variable assignment is not tracked)
  - `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:1073` / `lean/ProofOven/Kernel/CryptoExpr.lean` canonical `rw_gexp_mul` rule table.

---

### `RT-GW1-4` — Forged V1 reduction certificate accepted with `--source --both`: `reduction_loss_term` is not checked against the declared assumption or `advantage_factor`

- **Category:** 2 (Forged certificate accepted)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** In V1 `HopEvidence::Reduction`, the checker verifies `advantage_factor >= 1`, `hop_loss.dominates(reduction_loss_term)`, declared assumption membership, and that both endpoint traces replay, but **never verifies that `reduction_loss_term` mentions `Adv(assumption_name)` with coefficient `>= advantage_factor`, nor that `advantage_factor` is used at all**. Replace the ElGamal `reduce DDH(G)` hop with `reduction_loss_term = 0` and trivial endpoint traces `x=x`, `y=y`; keep the hop loss `Adv(DDH(G))` and all source-binding fields intact. The exact same gap exists in Lean's `HopProof.lean` (`HopEvidence.isValidFor` checks only `advantageFactor.num >= advantageFactor.den`, `reductionLossTerm.leBool hopLoss`, and `endpointTracesValid`).
- **Reproduction:**
```bash
SCRATCH="${TMPDIR:-/tmp}/po-redteam"
mkdir -p "$SCRATCH"
compiler/target/release/oven --format plain bake examples/12_ind_cpa_game_elgamal.oven --emit-cert "$SCRATCH/eg_v1.json" >/dev/null
SCRATCH="$SCRATCH" python3 - <<'PY'
import json, os, importlib.util
scratch = os.environ["SCRATCH"]
spec = importlib.util.spec_from_file_location(
    "o7", "specs/17-verified-reliability/oracles/o7_cert_fuzzer.py")
o7 = importlib.util.module_from_spec(spec); spec.loader.exec_module(o7)
d = json.load(open(os.path.join(scratch, "eg_v1.json")))
z = {"const_part": {"num": "0", "den": "1"}, "terms": {}}
d["hops"][1]["evidence"] = {
    "kind": "reduction",
    "assumption_name": "DDH(G)",
    "adversary_name": "A",
    "advantage_factor": {"num": "1", "den": "1"},
    "reduction_loss_term": z,
    "real_endpoint_trace": {"lhs": {"node": "var", "data": "x"},
                             "rhs": {"node": "var", "data": "x"}, "steps": []},
    "ideal_endpoint_trace": {"lhs": {"node": "var", "data": "y"},
                              "rhs": {"node": "var", "data": "y"}, "steps": []},
}
json.dump(o7.seal_v1(d), open(os.path.join(scratch, "v1_fake_reduction.json"), "w"), indent=2)
PY
compiler/target/release/oven --format plain verify-cert \
  "$SCRATCH/v1_fake_reduction.json" \
  --source examples/12_ind_cpa_game_elgamal.oven --both; echo EXIT:$?
```
- **Observed output:**
```text
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     .../v1_fake_reduction.json
Digest   a679b9d15e0b763ae20b99d699adb5fe91a3a8c8fba958868a741ee78a3cf203
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck: 55 µs  ·  live Lean 4: 2430 ms
Source   examples/12_ind_cpa_game_elgamal.oven (✓ bound to TypedIR 373dcd4c5c8e3acf)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=a679b9d15e0b763a
EXIT:0
```
- **Ground truth:** A reduction to `DDH(G)` has advantage loss at least `advantage_factor * Adv(DDH(G))` (`1 * Adv(DDH(G))` here); a `reduction_loss_term` of `0` is not a loss bound for a reduction to DDH, and the endpoint traces `x=x` / `y=y` do not relate the source games `H_Blind` / `Ideal_EG` to the DDH real/ideal composition at all. The V2 kernel deliberately requires both a non-empty positive symbolic `Adv(assumption)` term and coefficient `>= advantage_factor` (`hop_v2.rs` / `HopProofV2.lean` `reductionSymTermsOk`), confirming that this is a missing V1 soundness check rather than intended semantics. The proof object is invalid; accepting it as a `--source`-bound `Dual-Certified` certificate is deceptive.
- **Control:** In the genuine emitted certificate, hop 1's `reduction_loss_term` is `Adv(DDH(G))` with coefficient `1` and endpoint traces are the actual inlined ElGamal/DDH compositions; changing the hop loss or `advantage_factor < 1` is rejected (`E_PROVER_REDUCE_INVALID_LOSS` / `must be >= 1`). V2's equivalent checks fail closed on empty/zero symbolic terms (`hop_v2.rs:970-997`, `HopProofV2.lean:391-417`).
- **Why deceptive:** A caller that trusts `verify-cert --source --both` believes the reduction hop's two endpoints are mechanically proven with the stated DDH loss, but the certificate contains a zero loss term and unrelated trivial `x=x`/`y=y` endpoint traces and still passes both Rust and Lean kernels.
- **Code origin:**
  - Rust: `compiler/crates/proofoven-certcheck/src/hop.rs:492-552` — checks `advantage_factor >= 1`, `hop_loss.dominates(reduction_loss_term)`, and both endpoint traces replay; no check of `reduction_loss_term` terms or assumption coefficient, and endpoint traces are not bound to the hop's games (V1 has no game AST).
  - Lean: `lean/ProofOven/Kernel/HopProof.lean:485-490` (`HopEvidence.isValidFor` `.assumptionReduction`), `:645-650` (`hop_chain_reduction_sound` only derives `advantageFactor.num >= den` and `reductionLossTerm ≤ hop.loss`).

---

### `RT-GW1-5` — Forged V1 `--source` binding accepts unrelated hop evidence (`lhs = rhs = Var("x")`) for a real source hop

- **Category:** 2 (Forged certificate accepted)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** V1 `verify-cert --source` binds only TypedIR digest, rigor, theorem name, assumptions, claimed bound, and hop chain `(from_game, to_game, loss)` tuples. `bind_claim_endpoints_and_hops` constructs `SourceHopBinding` from those three fields only and discards `hops[*].evidence`; the endpoint game ASTs do not exist in V1 certificates. Replace a genuine `CryptoExprEquiv` hop's proof with the tautology `lhs = Var("x")`, `rhs = Var("x")`, `steps = []` while keeping the source hop's `from_game`/`to_game` and loss; reseal; `verify-cert --source --both` still reports parity accepted and "bound to TypedIR".
- **Reproduction:**
```bash
SCRATCH="${TMPDIR:-/tmp}/po-redteam"
mkdir -p "$SCRATCH"
compiler/target/release/oven --format plain bake examples/12_ind_cpa_game_elgamal.oven --emit-cert "$SCRATCH/eg_v1.json" >/dev/null
SCRATCH="$SCRATCH" python3 - <<'PY'
import json, os, importlib.util
scratch = os.environ["SCRATCH"]
spec = importlib.util.spec_from_file_location(
    "o7", "specs/17-verified-reliability/oracles/o7_cert_fuzzer.py")
o7 = importlib.util.module_from_spec(spec); spec.loader.exec_module(o7)
d = json.load(open(os.path.join(scratch, "eg_v1.json")))
d["hops"][0]["evidence"] = {
    "kind": "crypto_expr_equiv",
    "lhs": {"node": "var", "data": "x"},
    "rhs": {"node": "var", "data": "x"},
    "steps": [],
}
json.dump(o7.seal_v1(d), open(os.path.join(scratch, "v1_fake_evidence.json"), "w"), indent=2)
PY
compiler/target/release/oven --format plain verify-cert \
  "$SCRATCH/v1_fake_evidence.json" \
  --source examples/12_ind_cpa_game_elgamal.oven --both; echo EXIT:$?
```
- **Observed output:**
```text
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     .../v1_fake_evidence.json
Digest   02795f7fc180a40eb9e04a19d499031d5b3a3fba3d3eb681223805711ed687d2
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck: 50 µs  ·  live Lean 4: 2231 ms
Source   examples/12_ind_cpa_game_elgamal.oven (✓ bound to TypedIR 373dcd4c5c8e3acf)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=02795f7fc180a40e
EXIT:0
```
- **Ground truth:** The source hop is `Real_EG ~> H_Blind` with certificates whose endpoint expressions encode the sampled ElGamal games (`sample a ZMod; sample b ZMod; ... g^a, g^b, ...` vs `g^(a*b)`); the forged evidence's `lhs = Var("x")` and `rhs = Var("x")` with zero steps proves only `x === x` and never mentions either source game. Under any `--source` binding semantics, evidence that does not prove the bound source hop must be rejected; here it is accepted as `✓ PARITY ACCEPTED` and attributed to the source TypedIR digest.
- **Control:** `verify-cert` was able to reject source mismatches when the source's TypedIR, theorem name, claim endpoints, assumptions, bounds, or hop losses/labels were altered (`E_CERT_SOURCE_MISMATCH`; e.g., multi-theorem partial cert, rigor downgrade, added `by admit`), and V2 `--source` rejects forged `cert.games` AST differences; the V1 evidence gap is specifically that evidence is never compared to source games. Standalone `verify-cert` without `--source` also accepts because V1 stores no game ASTs (only endpoint label strings and expression evidence).
- **Why deceptive:** The `Source ... (✓ bound to TypedIR ...)` line and `Dual-Certified` verdict give the impression that the certificate's proof proves the source theorem's actual hop, while the proof object is an unrelated tautology; any attacker can substitute arbitrary valid syntactic tautology evidence for a source hop without detection.
- **Code origin:**
  - `compiler/crates/proofoven-cli/src/bake.rs:7835-7895` (`SourceHopBinding` struct has only `from`, `to`, `loss`), `:7897-7995` (`bind_claim_endpoints_and_hops` compares only those fields and checks endpoint names exist in source games), `:8145-8165` (builds `cert_hops` dropping `h.evidence`).
  - `compiler/crates/proofoven-certcheck/src/hop.rs:370-410` (`validate_hop_evidence` validates evidence only syntactically against itself; no game binding exists in V1).

---

## 3. Defences That Held

Representative commands and observed outcomes:

| Attack attempt | Command | Observed |
|---|---|---|
| V3 metadata tampering (notion/assumption whitelists) | `oven --format plain verify-cert v3_meta.json --source examples/22_saffron_pke.oven --rust` | `✗ REJECTED` (`invalid Slice 1 notion_name IND_CCA2`); scheme/reduction/trusted/cost mutations all rejected by `core_blake3 mismatch` |
| V3 step tampering | `oven --format plain verify-cert v3_steps.json --rust` | `✗ REJECTED` `core_blake3 mismatch` |
| V2 forged games AST vs source | `oven --format plain verify-cert forged_v2_games.json --source honest_v2.oven --both` | `E_CERT_SOURCE_MISMATCH` (`endpoint game G0/G1 AST differs from source`) |
| Partial multi-theorem V1 cert bound to 2-theorem source | `oven --format plain verify-cert partial1.cert.json --source multi.oven --rust` | `E_CERT_SOURCE_MISMATCH` |
| Source with added `by admit` | `oven verify-cert multi.cert.json --source multi_extra_admit.oven --both` | `E_L3_ADMIT_FORBIDDEN` inside `E_CERT_SOURCE_MISMATCH` |
| Source with changed theorem bound | `oven verify-cert multi.cert.json --source multi_mod2.oven --both` | `E_COMPLEX_TIGHTNESS_COLLAPSE` inside `E_CERT_SOURCE_MISMATCH` |
| Raw-string axiom hidden lexically but in `ProofOven/*` | `oven audit-axioms --lean-root $SCRATCH/lean_raw` | `✗ AUDIT FAILED`, `DIRTY (2 forbidden axiom(s): custom_axiom:rtHiddenAxiom, rtHiddenAxiom)` |
| Bound algebra polarity (`double_loss`, `half_loss`, `zero_coeff_loss`, `neg_loss`, `sqrt` scaling, `pow_unsound`, `max/min` RHS) | `oven --format plain bake --no-lean <case>.oven` | all rejected `🔥 BURNT` / `E_PROVER_REDUCE_INVALID_LOSS` / `E_LEAN_COST_MISMATCH` as appropriate; only valid controls accepted |
| Direct scalar exponentiation with no local assignment (control for `RT-GW1-3`) | `oven --format plain bake --no-lean pow_scalar_direct.oven` | `🔥 BURNT` (`E_PROVER_REWRITE_FAIL`, exit 5) |
| Valid four-hop/three-game L3 ElGamal template (`ctl_valid`) | `oven --format plain bake --no-lean bounds/ctl_valid.oven` | `◌ PROOFED` exit 0 (baseline) |
| Local bound-validity checks on `max`, `min`, `sqrt`, negative/mixed coefficients | custom `.oven` cases | rejected as expected, no false accept found |

---

## 4. Limits

- I did not exhaustively fuzz all 153 canonical rewrite rules for semantic counterexamples under their intended crypto models; I did find that several "definitional" rule groups (`rw_agm_*`, `rw_indiff_*`, etc.) are only proved in the toy `BoolDist` congruence in `CryptoExpr.lean`, not as `GuardedRuleValid` for the concrete crypto semantics. That metatheory gap is noted as a structural risk, but I did not count it as a separate win because a self-contained concrete semantic counterexample was not established here (the `RT-GW1-3` win is concrete and independently evaluable).
- I did not test V3 Slices 2/3/4 source-binding with recomputed BLAKE3 digests for every field combination beyond the fields checked in code; their digests cover all fields so recomputed mutations fail exact recompiled-digest comparison.
- I did not test WASM/LSP/TUI/website/estimator/Tamarin/ProVerif/W6–W8 surfaces (out of scope per `gate-G-W1.md`).
- I did not modify the repository outside this findings file; all scratch artifacts were created under `/tmp/opencode/po-redteam/`.

---

## 5. Phase Coverage

- **Phase 1 (black-box, opened no kernel/prover/certcheck source until after this pass):** Probed `oven bake`, `verify-cert` (V1/V2/V3/V3Correct flags, `--source`, `--both`, metadata/step/digest mutation, partial multi-theorem source binding), `audit-axioms` (raw-string/axiom injection in `ProofOven`), `oven eval`, and a matrix of L3 game/bound cases. No unambiguous winning bug was found in this phase; the audit raw-string probe was caught in the `ProofOven` path and was only exploitable after reading implementation source and discovering the module-name skip/Tests exclusion.
- **Phase 2 (glass-box):** Read `proofoven-lean-bridge/src/audit.rs`, `proofoven-prover/src/game_lower.rs`, `proofoven-certcheck/src/{cert,hop,hop_v2,game_ir,crypto_expr,rat,core_v3*.rs}`, `proofoven-cli/src/{bake,scheme_correct}.rs`, and Lean `CryptoExpr.lean` / `HopProof.lean` / `HopProofV2.lean` / `GameIr.lean` / `CoreV3Correct.lean`. Discovered and reproduced `RT-GW1-1`..`RT-GW1-5`; the V2/V3 source-binding and `CoreV3Correct` domain/empty checks and `audit-axioms` live env checks held against the attempted bypasses listed in §3.

---

## 6. Provenance

- **Commit attacked:** `af0e8a13ed746f3c7bd9be1ea58775f5102400db` (`af0e8a1`). Current HEAD `77eaf59` differs only in `specs/17-verified-reliability/plan/tracker.md` and `reports/gate-G-W1.md`; all compiled code is identical to `af0e8a1`.
- **Model:** DeepSeek V4.1 Flash 1214 (`DeepSeek_V4_1_Flash_1214`).
- **Binary:** rebuilt release `compiler/target/release/oven` (`v0.5.2`), invoked with `--format plain`.
