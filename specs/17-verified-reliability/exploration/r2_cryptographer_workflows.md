# Round-2 Deep Exploration #6: Working Cryptographer End-to-End Workflows, Examples & Docs Code-Block Audit

- **Phase / Track:** Spec 17 Phase A — Round-2 Deep Exploration Subagent #6
- **Scope:** End-to-end cryptographer workflows (W1–W8 across `check`, `test`, `roast`, `bake --no-lean`, `attack`, `estimate`, `cook --to latex`, `fmt`), full audit of `examples/01..22` vs `examples/README.md`, audit of all failing `docs/` code blocks from `exploration/baseline_verdicts.tsv`, and CLI diagnostics/spans/UX clarity.
- **Binary Tested:** `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`; no rebuilds performed).
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4 Known Open Issues) and `specs/17-verified-reliability/exploration/gaps.md`; all findings below (`R2-UX-01`..`R2-UX-12`) are **new and distinct** from `S17-A-01..12`, `DEEP-*-*`, and Spec 14/15/16 open items.

---

## 1. Summary Table of New Findings (`R2-UX-01`..`R2-UX-12`)

Soundness/correctness bugs (`CRITICAL` / `HIGH` / `MED`) are separated clearly from documentation/UX/expressibility gaps (`DRIFT` / `UX`).

| ID | Category | Class (§6) | Severity | One-Line Summary | Verification |
|---|---|---|---|---|---|
| `R2-UX-01` | Correctness / Prover–Certcheck | `SOUND-FN`, `ROBUSTNESS` | **HIGH** | `by reduce` on any game returning an $N$-tuple ($N \ge 3$) with an endpoint rewrite emits a nested-`pair` `ExprPath` (`app_arg[1] -> app_arg[1]`) against flat `App("tuple", [..])`, causing `proofoven-certcheck` to **reject the prover's own certificate as `🔥 BURNT` (`E_CERT_REDUCTION_ENDPOINT_INVALID`)** — breaking the official guide's textbook ElGamal reduction (`docs/guide/05-proofs-and-baking.md:L233`) and leaking raw Rust `Debug` syntax. | Confirmed (CLI + cert JSON + 2-tuple control) |
| `R2-UX-02` | Soundness | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | Any `protocol` declaring a `threat:`/`assuming`/`realizes` header with `0` theorems automatically receives **`◌ PROOFED` (`rc=0`)** from `oven bake` — awarding `◌ PROOFED` to broken Needham–Schroeder PK (`NSPK_Broken`), unauthenticated DH under `threat malicious`, weak-FS Schnorr (`c = H(A)`), and unproven `SimpleOT realizes F_OT` (`examples/07`). | Confirmed (CLI) |
| `R2-UX-03` | Correctness / Runtime VM | `ROBUSTNESS`, `DRIFT` | **HIGH** | Bytecode VM strips named-argument metadata when dispatching self-hosted `AmbiguousPositional` stdlib APIs (`AES_CTR`, `AES_CFB`, `AES_OFB`, `AES_CMAC`) via `invoke_value` (`vm.rs:1925-1931, 2723-2731`), causing valid named calls `AES_CTR.encrypt(key = k, iv = iv, data = pt)` inside any `fn`/`scheme` to fail with `E_AMBIGUOUS_ARG_ORDER` suggesting the exact syntax already written. | Confirmed (CLI + top-level `test` control) |
| `R2-UX-04` | Soundness | `SOUND-FN`, `MAPPING-WRONG` | **HIGH** | `prover.rs:1857-1908` rejects `by stat_tvd \| loss: 0` on perfect-secrecy (`===`) claims with **`🔥 BURNT` (`rc=5`)** and misleading code **`E_PROVER_PERF_NONZERO_BOUND`** despite `bound: 0` and `loss: 0`, falsely burning mathematically valid `examples/17_perfect_secrecy.oven` (`shamir_2_of_5_privacy`, documented as `◐ PAR-BAKED`). | Confirmed (CLI) |
| `R2-UX-05` | Soundness / CLI | `SOUND-FP`, `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` | **HIGH** | `oven estimate` (`estimate.rs:1032-1064`) ignores almost all compile errors (`E_IMPORT_NOT_FOUND`, `E_TYPE_MISMATCH`, `E_ADEQ_*`) and exits `0`, AND prints **`[✓ MEETS TARGET]` (`rc=0`)** on files with 0 theorems; `oven attack` likewise exits `0` (`NO WITNESS`) on files with `E_IMPORT_NOT_FOUND`. | Confirmed (CLI) |
| `R2-UX-06` | Correctness / Gate 4 | `ROBUSTNESS`, `FAIL-OPEN` | **HIGH** | `adequacy.rs:962-988` breaks hybrid disjunction reductions `by reduce (DDH(G) \| MLWE(...))`: `assuming A \| B` is split into atoms while `by reduce (A \| B)` remains a single parenthesized string whose `assump_head` is `""`, guaranteeing `E_ADEQ_UNDECLARED_ASSUMPTION` on `docs/stdlib/assumptions.md:L27`. | Confirmed (CLI) |
| `R2-UX-07` | Correctness / Eval | `ROBUSTNESS`, `DRIFT` | **HIGH** | `eval.rs:5958-5968` breaks `[seed = ...]` on ALL `scenario` blocks under `oven roast`: OS-entropy default seed sets `explicit_seed = true` (`opts.seed != default().seed`), silently overwriting `[seed = 0x5C40]` on every run (`examples/08_scenarios.oven` is non-reproducible). | Confirmed (CLI, 2 runs) |
| `R2-UX-08` | Soundness / InfoFlow | `SOUND-FP`, `SOUND-FN`, `NAME-BASED` | **HIGH** | `infoflow.rs:716-733` & `18-25` (distinct from `DEEP-KRN-15`): (1) treats `decrypt*`/`dec_*` as **hiding** (`Label::Public`), hiding plaintext leaks of decrypted secrets; (2) omits ProofOven's own symbolic constructors `senc`/`aenc`, causing false `E_INFOFLOW_SECRET_LEAK` on every symbolic ciphertext (`examples/19`, `NSPK`/`NSL`); (3) `InfoFlowFinding` carries no `Span` (missing `file:line:col`). | Confirmed (CLI + control) |
| `R2-UX-09` | UX / Contradictory Hint | `DRIFT`, `ROBUSTNESS` | **MED** | `W_DEPRECATED_ATTR` on `import std.crypto.HMAC_SHA256` instructs `Replace std.crypto.HMAC_SHA256 with HMAC_SHA256`, but following that hint (`import HMAC_SHA256`) passes `oven check` (`✓ OK`) and **fails `oven test` (`rc=1`)** with `cannot resolve import 'HMAC_SHA256'`. | Confirmed (CLI) |
| `R2-UX-10` | Docs & Examples Drift | `DRIFT` | **HIGH** | Docs & official examples teach unparseable, mathematically wrong, or stale code: nested `on input(...)` (`docs/stdlib/mpc-2pc-and-garbling.md:L76,L113`), missing `on <layer>` on `detector`/`attack_model` (`docs/guide/06:L209`, `docs/stdlib/classical-and-legacy.md:L181`), mathematically false P-521 tightness comment (`docs/guide/05:L196`), stale `examples/15_scheme_security_notions.oven` (`○ NO CLAIMS` vs documented `🔥 BURNT`), and `examples/04` `--pillar sym` finding 0 targets. | Confirmed (CLI) |
| `R2-UX-11` | UX / Diagnostic Clarity | `UNCERTAINTY-HIDDEN`, `DRIFT`, `ELEGANCE` | **MED** | Six user-facing diagnostic polish bugs: (a) `DiagnosticEnvelope::warning` stamps **`(warning · ✓ BAKED)`** during `check` (even on `✗ RAW`) and `estimate` (even on `⚠ BURNT (WEAK)`); (b) `W_ADMIT_HOP` drops the admit reason string (`open admit ''`); (c) bound-gated attacks (`bound: 1`) are mislabeled `W_ATTACK_OUTSIDE_THREAT_MODEL`; (d) `oven attack` reports `WARNINGS DETECTED / INCONCLUSIVE` with 0 printed warnings/reasons (`w8_ecdsa_nonces.oven`); (e) `"current current curve"` typo (`estimator.rs:1681`), leaked `{__type: "ECPoint", ...}` in `roast`, and unhelpful 1-char `did you mean 'H'?`/`'CX'?`/`'Ok'?` suggestions. | Confirmed (CLI) |
| `R2-UX-12` | Expressibility / UX | `DRIFT`, `INCOMPLETE-SILENT` | **MED** | Real-world cryptographer workflow gaps across W1–W8: (a) `INT_CTXT` absent from `std.notions`; (b) `Hiding`/`Binding` registered in `std.notions` but `Commitment` rejected as `E_SCHEME_UNKNOWN_KIND`; (c) silent auto-test skip for `CramerShoup is PKE` (`m: Point`) in `oven test`; (d) `oven attack` / `oven bake` detect none of `EaM` deterministic plaintext MAC, `SchnorrWeak` missing `pk`/`msg` (both `scheme` and `protocol` `c = H(A)`), `ECDSA_NonceReuse` constant `k`, `NSPK_Broken`, or `UnauthDH` MitM. | Confirmed (CLI) |

---

## 2. Detailed Findings (§6 Rubric)

### `R2-UX-01` — Prover–Certcheck Tuple-Encoding Mismatch Rejects Valid Verified Reductions on $N$-Tuples ($N \ge 3$) as `🔥 BURNT`
- **Class:** `SOUND-FN`, `ROBUSTNESS` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-prover/src/game_lower.rs:309-316`:
    ```rust
    DeepCryptoExpr::App(fn_name, args) => {
        if fn_name == "tuple" && args.len() >= 2 {
            let mut iter = args.iter().rev();
            let mut acc = iter.next().unwrap().to_sexp();
            for a in iter {
                acc = format!("(pair {} {acc})", a.to_sexp());
            }
            acc
        }
    ```
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_bridge.rs:914-937`:
    ```rust
    fn convert_reduction_endpoint_trace(trace: &ReductionEndpointTraceIR) -> ReductionEndpointTrace {
        let lhs = convert_expr(&trace.lhs); // flat App("tuple", [pk, c1, c2])
        let rhs = convert_expr(&trace.rhs);
        ...
        let before_deep = sexp_to_deep_crypto_expr(&st.before); // nested (pair pk (pair c1 c2))
        let indices = find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep)
            .unwrap_or_default();
        let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
    ```
- **Observed vs. Expected:** When a `by reduce` hop requires a rewrite (e.g., `rw_gexp_mul` turning `(g^a)^b` into `g^(a*b)`) inside element index $\ge 1$ of a 3-tuple `(pk, c1, c2)`, `egg` operates on right-nested binary pairs `(pair pk (pair c1 c2))`, so `find_rewrite_path` computes `app_arg[1] -> app_arg[1] -> bin_r`. However, `convert_reduction_endpoint_trace` stores `lhs`/`rhs` as the un-nested 3-arg `App("tuple", [pk, c1, c2])`. Pure-Rust `proofoven-certcheck` then walks `app_arg[1]` onto `c1 = g^k`, fails to descend a second `app_arg[1]`, and rejects the prover's own certificate with **`🔥 BURNT` (`rc=5`, `E_CERT_REDUCTION_ENDPOINT_INVALID`)** — breaking the showcase textbook ElGamal reduction in `docs/guide/05-proofs-and-baking.md:L233`. It also leaks raw Rust `Debug` struct formatting `InvalidReductionEndpointTrace { hop_index: 0, endpoint: "real", detail: ... }` directly to the user. Expected: valid 1-hop verified reductions over $N$-tuples must replay cleanly through `proofoven-certcheck` and Lean 4.
- **Minimal Repro & Control:**
  - Repro (`docs/guide/05-proofs-and-baking.md:L233` extracted verbatim — `return (pk, c1, c2)`):
    ```
    $ compiler/target/release/oven --format plain bake --no-lean <doc_05_L233.oven>
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [237ms]] ==
      • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
    [E_CERT_REDUCTION_ENDPOINT_INVALID] (error · 🔥 BURNT) pure-Rust proofoven-certcheck rejected certificate #0 (`elgamal_ind_cpa_verified`): [E_CERT_REDUCTION_ENDPOINT_INVALID] InvalidReductionEndpointTrace { hop_index: 0, endpoint: "real", detail: "step 0: rule `rw_gexp_mul` failed to apply (wrong path, pattern mismatch, or variable capture)" }
    (exit code: 5)
    ```
  - Emitted cert JSON confirms `lhs = App("tuple", [g^_v0, g^k, m * (g^_v0)^k])` (3 args) paired with `steps[0].path = sample_body -> sample_body -> app_arg[1] -> app_arg[1] -> bin_r -> here`.
  - Control (identical file with 2-tuple `return (c1, c2)`):
    ```
    $ compiler/target/release/oven --format plain bake --no-lean <elgamal_2tuple.oven>
    == ProofOven Bake [◌ PROOFED [237ms]] ==
      • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 285 µs (no Lean required)
    (exit code: 0)
    ```
  - Second control: standalone `by egg` on the same 3-tuple (`G1 ~> G2 by egg | loss: 0`) passes `◌ PROOFED` (`rc=0`) because `by egg` derives `lhs`/`rhs` from `steps`' `pair`-nested expressions.
- **Family Search:** Affects every `ReductionEndpointTrace` (`real_endpoint_trace` and `ideal_endpoint_trace`) where `trace.lhs` / `trace.rhs` contains any `App("tuple", args)` with `args.len() >= 3` or any `opaque` call encoded into nested `opaque_args` by `game_lower.rs:326-335`.
- **Proposed General Fix:** In `convert_reduction_endpoint_trace` (`certcheck_bridge.rs:914-937`), convert `lhs`/`rhs` through the exact same `to_sexp()` → `sexp_to_deep_crypto_expr()` normalization used for `step.before`/`step.after` (or desugar $N$-tuples to nested `pair` uniformly in `game_lower`), and implement `Display` for `RejectReason` so raw Rust `Debug` struct dumps never leak to CLI output.

---

### `R2-UX-02` — Any `protocol` with a Security Header and Zero Theorems Automatically Receives `◌ PROOFED` (`rc=0`)
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:4355-4360` and `prover.rs` (`0 theorem(s)/lemma(s) → ◌ PROOFED`).
  ```rust
  if claims.claims.is_empty() && roundtrip_witnesses.is_empty() && l3_correct.accepted() {
      let final_verdict = OvenVerdict::NoClaims;
      ...
  ```
- **Observed vs. Expected:** Because a `protocol` with `threat:`, `assuming`, `requires`, or `realizes` adds an entry to `claims.claims`, `claims.claims.is_empty()` is `false`. Execution proceeds to Stage 3, which sees `0 theorem(s)` and returns `OvenVerdict::Proofed`. Combined with `S17-A-04` (unwired `symbolic_msr`) and `S17-A-03` (`E_INFOFLOW_SECRET_LEAK` downgraded to warning), **every single broken protocol with a `threat:` header bakes as `◌ PROOFED` (`rc=0`)** without any proof, simulator, or symbolic verification! This awards `◌ PROOFED` to:
  1. Broken Needham–Schroeder PK (`NSPK_Broken`, vulnerable to Lowe's 1995 MitM),
  2. Unauthenticated DH under `threat malicious` (`UnauthDH`, trivially broken by active MitM),
  3. Weak Fiat–Shamir Schnorr (`c = H(A)`, omitting `pk`),
  4. Official `examples/07_defining_a_functionality.oven` (`SimpleOT realizes F_OT` with zero simulator or proof).
  Expected (§1 reliability contract): a `protocol` declaring `threat:` / `realizes F` without a checked security proof or reference symbolic engine verdict MUST return `UNKNOWN(NO-PROOF)` / `UNDERBAKED`, never `◌ PROOFED`.
- **Minimal Repro:**
  ```oven
  level L1
  import std.assump.DDH
  protocol UnauthDH(G: PrimeOrderGroup(lambda))
    assuming DDH(G)
    threat malicious (1-of-2, PPT)
    parties: Alice, Bob
  :
    round 1:
      Alice: a <-$ Z_q; A = g^a
      Alice -> Bob: A
    round 2:
      Bob: b <-$ Z_q; B = g^b; k_bob = SHA256(A^b); output k_bob
      Bob -> Alice: B
    round 3:
      Alice: k_alice = SHA256(B^a); output k_alice
  ```
  - Command & Output:
    ```
    $ compiler/target/release/oven --format plain bake --no-lean <w5_dh_mitm.oven>
    == ProofOven Bake [◌ PROOFED [133ms]] ==
    Counts   2 proto(s), 0 theorem(s), 0 cipher/alg item(s), 0 open admit(s)
      • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
    (exit code: 0)
    ```
  - Same `◌ PROOFED` (`rc=0`) reproduced on `<w4_ns_vs_nsl.oven>` (`NSPK_Broken`), `<test_fs_proto.oven>` (`c = H(A)`), and `examples/{05,06,07,08}_*.oven`.
- **Family Search:** Same structural flaw affects `zk_tx` contracts (`DEEP-SLV-05`, `examples/20_zk_circuits.oven` baking `◌ PROOFED` with `0 theorem(s)`).
- **Proposed General Fix:** In the §1.1 per-obligation verdict engine, every `protocol` security header (`realizes F`, `threat ...`) must generate explicit pending obligations (`NO-PROOF` unless discharged by a verified `theorem` or reference symbolic engine Tamarin/ProVerif); `0 theorem(s)` must never yield `PROOFED` when unresolved protocol/contract obligations exist.

---

### `R2-UX-03` — Bytecode VM Rejects Valid Named-Argument Calls to Self-Hosted `AmbiguousPositional` Stdlib APIs (`AES_CTR`, `AES_CFB`, `AES_OFB`, `AES_CMAC`) Inside `fn`/`scheme`
- **Class:** `ROBUSTNESS`, `DRIFT` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:1925-1931`: lowers named stdlib arguments to positional `args` at compile time.
  - `compiler/crates/proofoven-eval/src/vm.rs:2723-2731`:
    ```rust
    Value::BuiltinFn(s) => {
        if let Some(fname) = s.strip_prefix("fn:") {
            session.exec_user_fn(fname, arg_buf, &[])
        } else if !s.contains(':') {
            stdlib::call_builtin_ordered(s, arg_buf, &[], session)
        } else {
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(callee, owned, Vec::new(), Vec::new())
        }
    }
    ```
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:1121-1124`: registers `AES_CMAC`, `AES_CFB`, `AES_OFB`, `AES_CTR` via `self_hosted::*` (`BuiltinFn` contains `':'`).
- **Observed vs. Expected:** Calling `AES_CTR.encrypt(key = ke, iv = iv, data = pt)` directly inside a `test` block succeeds (`✓ PASS`). Calling the **exact same expression** inside any `fn` or `scheme` method compiles via the VM into positional args, hits the `else` branch at `vm.rs:2728` because `s.contains(':')`, invokes `session.invoke_value` with `named_args = []` and `preordered = false`, and fails with `E_AMBIGUOUS_ARG_ORDER: 'AES_CTR.encrypt' positional arguments are ambiguous during the deprecation release; use named arguments: AES_CTR.encrypt(key = ..., iv = ..., data = ...)` — rejecting the exact named syntax the error tells the user to write! This makes `AES_CTR`, `AES_CFB`, `AES_OFB`, and `AES_CMAC` completely unusable inside user functions or `scheme` definitions (e.g., Encrypt-then-MAC `EtM`).
- **Minimal Repro & Control:**
  ```oven
  level L1
  test "named args AES_CTR":
    ke <-$ uniform(Byte[16]); iv <-$ uniform(Byte[16]); pt = hex"00112233445566778899aabbccddeeff"
    ct = AES_CTR.encrypt(key = ke, iv = iv, data = pt)
    assert(AES_CTR.decrypt(key = ke, iv = iv, data = ct) == pt)
  fn wrap_ctr(ke: Byte[16], iv: Byte[16], pt: Byte[*]) -> Byte[*]:
    return AES_CTR.encrypt(key = ke, iv = iv, data = pt)
  test "named args AES_CTR inside fn":
    ke <-$ uniform(Byte[16]); iv <-$ uniform(Byte[16]); pt = hex"00112233445566778899aabbccddeeff"
    assert(len(wrap_ctr(ke, iv, pt)) == 16)
  ```
  - Command & Output:
    ```
    $ compiler/target/release/oven --format plain test <test_aes_ctr.oven>
    == ProofOven Test [✗ 1 FAILED] ==
    named args AES_CTR           test   ✓ PASS
    named args AES_CTR inside fn test   ✗ FAIL   E_AMBIGUOUS_ARG_ORDER: `AES_CTR.encrypt` positional argumen…
    ```
  - Family verification (`<test_named_all.oven>`): `AES128` (`✓ PASS`), `SPECK` (`✓ PASS`), **`AES_CTR` (`✗ FAIL`)**, **`AES_CFB` (`✗ FAIL`)**, **`AES_OFB` (`✗ FAIL`)**.
- **Family Search:** All 8 self-hosted `ArgOrderMode::AmbiguousPositional` entries in `proofoven-ir/src/stdlib_api.rs:73-185`: `AES_CTR.{encrypt,decrypt}`, `AES_CFB.{encrypt,decrypt}`, `AES_OFB.{encrypt,decrypt}`, `AES_CMAC.{mac,verify}`.
- **Proposed General Fix:** In `vm.rs:2728`, either pass `preordered = true` into `invoke_value_ordered` (mapping canonical `params` order to `current_params` order for self-hosted shims) or decline VM lowering when the target is a `self_hosted` namespace with named arguments so the AST evaluator handles named arguments faithfully.

---

### `R2-UX-04` — `===` Perfect-Secrecy Claims Falsely Burn (`🔥 BURNT`, `E_PROVER_PERF_NONZERO_BOUND`) on Zero-Loss `by stat_tvd`
- **Class:** `SOUND-FN`, `MAPPING-WRONG` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-prover/src/prover.rs:1857-1908`:
  ```rust
  for (kind_name, tactic_span) in bad_perf_tactics {
      diags.push(
          DiagnosticEnvelope::error(
              "E_PROVER_PERF_NONZERO_BOUND",
              OvenVerdict::Burnt,
              tactic_span,
              format!("perfect indistinguishability claim (`===`) in '{name}' only accepts AST/rule-replay tactics (`egg` / `canonicalize`); found `{kind_name}`"),
          )
          .with_cause(BurnCause::BoundFalsified)
  ```
- **Observed vs. Expected:** `examples/17_perfect_secrecy.oven` states `claim: Real_Shamir_TwoShares === Ideal_Uniform_Pair`, `bound: 0`, `~> Ideal_Uniform_Pair by stat_tvd (vandermonde_uniform_poly) | loss: 0` (mathematically exact 0 TVD; documented in `examples/README.md` and file header as `Expected: ◐ PAR-BAKED`). `oven bake` returns **`🔥 BURNT` (`rc=5`)** with diagnostic code **`E_PROVER_PERF_NONZERO_BOUND`** and `BurnCause::BoundFalsified` — even though both `claimed` and `summed` bounds are `0`! Under §1, `BURNT` is reserved strictly for a replayed concrete counterexample/refutation; an unsupported tactic on a valid zero-bound theorem must return `UNKNOWN(UNSUPPORTED)` / `UNDERBAKED` / `PAR-BAKED`, never `🔥 BURNT`.
- **Minimal Repro:**
  ```
  $ compiler/target/release/oven --format plain bake --no-lean examples/17_perfect_secrecy.oven
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [238ms]] ==
    [🔥 BURNT] shamir_2_of_5_privacy  claimed=`0`  summed=`0`  (bound valid)
  [E_PROVER_PERF_NONZERO_BOUND] (error · 🔥 BURNT) perfect indistinguishability claim (`===`) in 'shamir_2_of_5_privacy' only accepts AST/rule-replay tactics (`egg` / `canonicalize`); found `stat_tvd`
  (exit code: 5)
  ```
- **Family Search:** `prover.rs:1864-1908` assigns `OvenVerdict::Burnt` and `E_PROVER_PERF_NONZERO_BOUND` to three distinct issues: computational `reduce`, non-zero bound, and unsupported tactic (`stat_tvd`).
- **Proposed General Fix:** Emit a dedicated `E_PROVER_UNCHECKED_TACTIC` / `UNSUPPORTED` diagnostic (impact `ParBaked` at L2, `Underbaked` at L3 — never `Burnt`) when a zero-loss `stat_tvd` tactic is used on `===`, reserving `E_PROVER_PERF_NONZERO_BOUND` strictly for nonzero bounds.

---

### `R2-UX-05` — `oven estimate` Ignores Compile Errors (`rc=0`) and Prints `[✓ MEETS TARGET]` on Zero-Theorem Files; `oven attack` Ignores `E_IMPORT_NOT_FOUND`
- **Class:** `SOUND-FP`, `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/estimate.rs:1032-1064`:
  ```rust
  let estimator_error_verdict = all_diags.iter().filter(|d| {
      d.severity == proofoven_ir::Severity::Error
          && matches!(d.code.as_str(), "E_REFINE_PARAM_MISMATCH" | "E_NAME_UNDEFINED"
              | "E_PROVER_UNKNOWN_ASSUMPTION" | "E_PROVER_UNKNOWN_ASSUMPTION_ARG" | "E_PROVER_UNKNOWN_NOTION")
  })...
  let verdict = if let Some(v) = estimator_error_verdict { v } else if any_weak { OvenVerdict::BurntWeak } else { OvenVerdict::Baked };
  ```
- **Observed vs. Expected:**
  1. On a file with a fatal compile error (`E_IMPORT_NOT_FOUND` — `w2_cramer_shoup.oven`, where `oven check` returns `✗ RAW`, `rc=1`), `oven estimate` exits **`0`** and prints `DDH(P256) 128.0 / 0.0 ✓ OK` (and `oven attack` exits **`0`** with `NO WITNESS`)!
  2. On a file with **0 theorems** (`w4_ns_vs_nsl.oven`, `w5_dh_mitm.oven`), `estimates.is_empty()` leaves `any_weak = false`, so `verdict = OvenVerdict::Baked`, printing **`== ProofOven Bit-Security Estimate [✓ MEETS TARGET] ==`** (`rc=0`) right above `No theorems or refined lemmas found for concrete bit-security estimation.`!
  Expected (§2 principle 1, fail-closed): any `Severity::Error` must fail closed (`✗ RAW`, non-zero exit), and 0-theorem files must report `○ NO CLAIMS` / `NO TARGETS`, never `✓ MEETS TARGET`.
- **Minimal Repro:**
  ```
  $ compiler/target/release/oven --format plain estimate <w4_ns_vs_nsl.oven>
  == ProofOven Bit-Security Estimate [✓ MEETS TARGET] ==
  No theorems or refined lemmas found for concrete bit-security estimation.
  (exit code: 0)

  $ compiler/target/release/oven --format plain estimate <w2_cramer_shoup.oven>
  == ProofOven Bit-Security Estimate [conditional on admitted hop Start ~> Goal] ==
  DDH(P256)  PollardRho/GGM(P-256)  128.0 / 0.0  0.0 b  128.0 / 0.0  ✓ OK
  [E_IMPORT_NOT_FOUND] (error · ✗ RAW) symbol `P256` not found in `std.crypto`
  (exit code: 0)

  $ compiler/target/release/oven --format plain attack <w2_cramer_shoup.oven>
  == ProofOven Attack [NO WITNESS [242ms]] ==
  (exit code: 0)
  ```
- **Family Search:** Any `Severity::Error` outside the 5-code allowlist in `estimate.rs:1036-1043` (`E_IMPORT_NOT_FOUND`, `E_TYPE_MISMATCH`, `E_ADEQ_*`, `E_L3_ADMIT_FORBIDDEN`, etc.) is dropped from `verdict` and `exit_code`.
- **Proposed General Fix:** Fail closed in `cmd_estimate` and `cmd_attack` on ANY `Severity::Error` in `all_diags` (`rc=1`, `✗ RAW`), and return `OvenVerdict::NoClaims` (`[○ NO CLAIMS]`) when `estimates.is_empty()`.

---

### `R2-UX-06` — Adequacy Gate 4 Always Rejects Hybrid Disjunction Reductions `by reduce (A | B)` with `E_ADEQ_UNDECLARED_ASSUMPTION`
- **Class:** `ROBUSTNESS`, `FAIL-OPEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-ir/src/adequacy.rs:962-988`:
  ```rust
  fn collect_assumption_atoms(expr: &Expr, out: &mut Vec<String>) {
      match expr {
          Expr::Binary { op: BinOp::BitOr, lhs, rhs } => { ... }
          _ => out.push(format_expr(expr)),
      }
  }
  fn assump_head(s: &str) -> &str { s.split('(').next().unwrap_or(s).trim() }
  ```
- **Observed vs. Expected:** `assuming DDH(G) | MLWE(3, 256, 3329, 2)` is split into two atoms `["DDH(G)", "MLWE(3, 256, 3329, 2)"]`, whereas `by reduce (DDH(G) | MLWE(3, 256, 3329, 2))` records a single unsplit parenthesized string `"(DDH(G) | MLWE(3, 256, 3329, 2))"`. Calling `assump_head` on a leading `(` returns `""`, which matches neither atom, so Gate 4 rejects the official post-quantum hybrid combiner example (`docs/stdlib/assumptions.md:L27`) with `E_ADEQ_UNDECLARED_ASSUMPTION` (`◔ UNDERBAKED`, `rc=3`).
- **Minimal Repro:**
  ```
  $ compiler/target/release/oven --format plain bake --no-lean <doc_assumptions.md_27.oven>
  == ProofOven Bake [◔ UNDERBAKED [180ms]] ==
  [E_ADEQ_UNDECLARED_ASSUMPTION] (error · ◔ UNDERBAKED) proof of 'hybrid_kem_ind_cca' reduces to assumption '(DDH(G) | MLWE(3, 256, 3329, 2))', which is not declared in its 'assuming' header
  (exit code: 3)
  ```
- **Family Search:** Any `by reduce` or `by forking` referencing a parenthesized or `|`-disjunctive assumption expression.
- **Proposed General Fix:** Parse/split `strategy.detail` using the same structured AST assumption atom extractor (`collect_assumption_atoms`, stripping outer parens) instead of string `split('(')`, and check that every atom in a disjunctive reduction is covered by the theorem's `assuming` header.

---

### `R2-UX-07` — `oven roast --scenario` Silently Ignores Declared `[seed = ...]` on Every Scenario
- **Class:** `ROBUSTNESS`, `DRIFT` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:5958-5968`:
  ```rust
  let explicit_seed = self.opts.seed_explicit || self.opts.seed != EvalOptions::default().seed;
  let seed = if self.opts.random_inputs { ... }
  else if explicit_seed { self.opts.seed }
  else { sc.seed.unwrap_or(self.opts.seed) };
  ```
- **Observed vs. Expected:** `examples/08_scenarios.oven` declares `scenario "schnorr_honest" ... [seed = 0x5C40]:` specifically to demonstrate deterministic reproducible execution. Because `oven roast` without `--seed` initializes `self.opts.seed` to fresh 256-bit OS entropy (`!= EvalOptions::default().seed`), `explicit_seed` is **always `true`**, overwriting `sc.seed` (`0x5C40`) with random OS entropy on every run.
- **Minimal Repro:**
  ```
  $ compiler/target/release/oven --format plain roast examples/08_scenarios.oven --scenario schnorr_honest | grep -E "File|r2→P"
  File    examples/08_scenarios.oven  (seed: os-entropy 256-bit (0x576209db51ac4a0b), device: cpu)
   V ... r2→P: 5537518949141865138…
  $ compiler/target/release/oven --format plain roast examples/08_scenarios.oven --scenario schnorr_honest | grep -E "File|r2→P"
  File    examples/08_scenarios.oven  (seed: os-entropy 256-bit (0xf6a68caeeccf054e), device: cpu)
   V ... r2→P: 4121350702435307615…
  ```
- **Family Search:** Affects all `scenario ... [seed = ...]` blocks invoked via `oven roast` and `oven trace` without `--seed`.
- **Proposed General Fix:** Check ONLY `self.opts.seed_explicit` (true iff the user passed `--seed` on the CLI) rather than `self.opts.seed != EvalOptions::default().seed`, and print the effective scenario seed in the `roast` header.

---

### `R2-UX-08` — `infoflow.rs` Treats `decrypt*`/`dec_*` as Secret-Hiding, Misses Symbolic `senc`/`aenc`, and Omits Source Spans
- **Class:** `SOUND-FP`, `SOUND-FN`, `NAME-BASED` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-prover/src/infoflow.rs:18-25` (`InfoFlowFinding` has no `Span` field) and `infoflow.rs:716-733`:
  ```rust
  if lower_last.starts_with("aes")
      || lower_last.starts_with("chacha")
      || lower_last.starts_with("encrypt")
      || lower_last.starts_with("enc_")
      || lower_last.starts_with("decrypt")
      || lower_last.starts_with("dec_")
  ```
- **Observed vs. Expected:** Distinct from `DEEP-KRN-15`:
  1. **Soundness FP:** Treating `decrypt*` and `dec_*` as `Label::Public` means **decrypting a ciphertext and transmitting the recovered secret plaintext in the clear** produces **0 findings**!
  2. **Soundness FN / False Positives:** ProofOven's own symbolic encryption constructors `senc(...)` and `aenc(...)` are absent from `is_hiding_callee`, so every symbolic ciphertext in `examples/19_symbolic_privacy_equivalence.oven` (`ct1 = senc(...)`) and Needham–Schroeder (`m1 = aenc(...)`) is falsely flagged as `E_INFOFLOW_SECRET_LEAK`.
  3. **Missing Spans:** `InfoFlowFinding` stores no `Span`, so every `E_INFOFLOW_SECRET_LEAK` prints with zero `file:line:col` location.
- **Minimal Repro & Control:**
  ```oven
  level L1
  protocol LeakDecrypted
    threat malicious (1-of-2, PPT)
    parties: A, B
  :
    round 1:
      A: secret_val <-$ Bits(128)
         pt = decrypt_helper(sk, secret_val)
      A -> B: pt
  ```
  - Command & Output (bypass): `compiler/target/release/oven --format plain bake --no-lean <test_infoflow_decrypt.oven>` → `== ProofOven Bake [◌ PROOFED [232ms]] ==` (0 `E_INFOFLOW_SECRET_LEAK` findings).
  - Control (`decrypt_helper` → `identity_helper`): emits `[E_INFOFLOW_SECRET_LEAK] protocol LeakDecrypted: secret pt -> sink A -> B` (with no `file:line:col` span).
  - False positive on `senc`: `compiler/target/release/oven --format plain bake --no-lean examples/19_symbolic_privacy_equivalence.oven` emits 4 `E_INFOFLOW_SECRET_LEAK` warnings on `Unlinkable_Tag` (`ct1`, `ct2`, `n_tag1`, `n_tag2`), all with no spans.
- **Proposed General Fix:** Replace name-based `is_hiding_callee` with a typed noninterference pass (§5.4); immediately remove `decrypt`/`dec_` from hiding constructors (decryption *reveals* secrets rather than hiding them), recognize symbolic `senc`/`aenc` under secret/public keys, and attach `Span` to `InfoFlowFinding`.

---

### `R2-UX-09` — Contradictory `W_DEPRECATED_ATTR` Repair Hint Breaks `oven test` While Passing `oven check`
- **Class:** `DRIFT`, `ROBUSTNESS` · **Severity:** `MED`
- **Location:** `W_DEPRECATED_ATTR` emission in `proofoven-ir` vs module loader in `proofoven-eval`.
- **Observed vs. Expected:** Writing `import std.crypto.{AES_CTR, HMAC_SHA256}` triggers:
  `[W_DEPRECATED_ATTR] deprecated stdlib alias std.crypto.HMAC_SHA256 (use HMAC_SHA256) — Repair: 1. Replace std.crypto.HMAC_SHA256 with HMAC_SHA256.`
  Following this exact repair (`import HMAC_SHA256`) passes `oven check` with `0 error(s), 0 warning(s)`, then **fails `oven test` (`rc=1`)** because `HMAC_SHA256` is a preloaded global, not an importable `.oven` file.
- **Minimal Repro:**
  ```oven
  level L1
  import HMAC_SHA256
  test "t":
    assert(len(HMAC_SHA256("k", "m")) == 32)
  ```
  - `compiler/target/release/oven --format plain check <test_bad_hint.oven>` → `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)` (`rc=0`).
  - `compiler/target/release/oven --format plain test <test_bad_hint.oven>` → `== ProofOven Test [✗ 1 FAILED] == cannot resolve import 'HMAC_SHA256'` (`rc=1`).
- **Family Search:** Same contradictory hint fires for `import std.crypto.SHA256` (`use SHA256`), and `import std.crypto.{P256, Ristretto255}` fails `E_IMPORT_NOT_FOUND` without hinting that `P256`/`Ristretto255` are preloaded globals.
- **Proposed General Fix:** Change `W_DEPRECATED_ATTR` repair text for import declarations to `"Remove the deprecated import (HMAC_SHA256 is preloaded globally) or import from std.hash.HMAC_SHA256"`, and unify import resolution between `check` and `test`.

---

### `R2-UX-10` — Documentation & Official Examples Teach Unparseable, Mathematically Incorrect, or Stale Code
- **Class:** `DRIFT` · **Severity:** `HIGH`
- **Locations & Reproduced Evidence:**
  1. **`docs/stdlib/mpc-2pc-and-garbling.md:L76, L113` (`E_SYN_UNEXPECTED_TOKEN`, `✗ RAW`, `rc=1`):** Both runnable `functionality F_OT` and `functionality F_PSI_SUM` blocks nest `on input(R, ...):` inside `on input(S, ...):`, which does not parse (`expected newline or ';' after statement, found identifier`). Correct syntax uses sequential top-level `on input` handlers with `state:` (as in `examples/07`).
  2. **`docs/guide/06-cryptanalysis-and-bench.md:L209` & `docs/stdlib/classical-and-legacy.md:L181` (`E_PLUGIN_INVALID_SCHEMA`, `✗ RAW`, `rc=1`):** Teach `detector NoWeakSecParam:` and `attack_model CustomAudit:` / `NoBrokenHash:` without the mandatory `on <ir_layer>` target (`on proto`, `on sym`).
  3. **`docs/guide/05-proofs-and-baking.md:L196` (Mathematically false comment):** Inline comment states `params: G = Curve.P521 // Required to survive sqrt(Adv(DLOG)) + q_H = 2^40 tightness loss`, yet P-521 provides $260.5$ b DLOG $\implies 260.5/2 - 40 = 90.25\text{ b} < 128\text{ b}$ (`E_COMPLEX_TIGHTNESS_COLLAPSE: provable 90.3 b < target 128.0 b`).
  4. **`examples/15_scheme_security_notions.oven` & `examples/README.md`:** Both claim `oven bake` checks `scheme RepeatingShift is SymEnc:` against default IND-CPA and produces `🔥 BURNT (BRK-20)`. Under Spec 13/16 claim-gated baking, `oven bake --no-lean examples/15_scheme_security_notions.oven` returns **`○ NO CLAIMS` (`rc=0`)**.
  5. **`examples/04_defining_a_primitive.oven` & `examples/README.md`:** Recommends `oven attack examples/04_defining_a_primitive.oven --pillar sym`, which reports `no concrete sym targets found` because `sbox` is written as `fn sbox(...)` rather than an `sbox` table declaration.
  6. **`docs/guide/02-functions-and-pipelines.md:L247`:** Documents default auto-test trials as `256`, whereas `oven test` actually executes `1000` trials (`w1_comp_compare.oven`, `w3_schnorr_clean.oven`, `w6_hybrid_kem_dem.oven`, `w8_ecdsa_nonces.oven`).
- **Proposed General Fix:** Add a CI doc-test harness that executes every non-`fragment` ```` ```oven ```` block in `docs/` and every command listed in `examples/README.md` and asserts exact expected verdicts.

---

### `R2-UX-11` — Six Misleading CLI Diagnostic & Output Clarity Bugs
- **Class:** `UNCERTAINTY-HIDDEN`, `DRIFT`, `ELEGANCE` · **Severity:** `MED`
- **Locations & Reproduced Evidence:**
  1. **Warnings stamped `(warning · ✓ BAKED)` on failing files (`proofoven-ir/src/diag.rs`, `estimate.rs`, `check`):** `DiagnosticEnvelope::warning` defaults `verdict_impact` to `OvenVerdict::Baked`, so `oven check <w2_cramer_shoup.oven>` (`✗ RAW`, `rc=1`) prints `[W_DEPRECATED_ATTR] (warning · ✓ BAKED)` and `[W_UNUSED_ASSUMPTION] (warning · ✓ BAKED)`, and `oven estimate examples/16_concrete_security_and_tightness.oven` (`⚠ BURNT (WEAK)`) prints `[W_PROVER_UNCHECKED_TACTIC] (warning · ✓ BAKED)`.
  2. **Dropped `admit` reason (`proofoven-syntax/src/parser.rs:5093-5209` → `typecheck.rs:1918`):** `by admit("BROKEN: deterministic MAC of plaintext")` always prints `open admit '' in 'eam_cpa' leaves proof outline PAR-BAKED` with empty quotes `''`.
  3. **Misleading `W_ATTACK_OUTSIDE_THREAT_MODEL` for bound-gated attacks (`bake.rs:2639-2650`):** On `docs/guide/02-functions-and-pipelines.md:L230` (`ShiftCipher is IND_CPA`, `bound: 1`), `BRK-22` (`KeyRecovery / KnownPlaintext`, advantage `1.00`) is inside the `IND_CPA` threat model (setting `bound: 0` immediately burns with `BRK-22`!), yet `bound: 1` prints `lies outside the stated threat model` instead of `observed advantage (1.00) does not exceed declared bound (1.00)`.
  4. **Silent `INCONCLUSIVE` in `oven attack` (`bake.rs:7445-7454`):** On `w8_ecdsa_nonces.oven`, `oven attack` prints `== ProofOven Attack [WARNINGS DETECTED [251ms]] ==` and `Result: INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)` with **zero** warnings printed and **zero** indication of which function or limit triggered it.
  5. **Minor output polish defects:**
     - `compiler/crates/proofoven-prover/src/estimator.rs:1681`: prints `"current current curve gives 126.4 b < 128 b"` (duplicated word `"current"`).
     - `oven roast examples/08_scenarios.oven --scenario schnorr_honest`: Party Views prints internal map representation `{__type: "ECPoint", curve: ...}`.
     - `E_NAME_UNDEFINED` edit-distance-1 matcher suggests irrelevant 1-letter quantum gate / `Result` constructors for ordinary variables (`'t' (did you mean 'H'?)`, `'x' (did you mean 'CX'?)`, `'sk' (did you mean 'Ok'?)`).
- **Proposed General Fix:** Omit verdict badges on non-verdict-changing warnings (or show `note/warning` without `✓ BAKED`); populate `HopStrategy.detail` from `admit("...")` string literal; distinguish `W_ATTACK_WITHIN_BOUND` from `W_ATTACK_OUTSIDE_THREAT_MODEL`; print inconclusive target details in `cmd_attack`; fix `"current current"` typo and format `ECPoint` cleanly in Party Views.

---

### `R2-UX-12` — Real-World Cryptographer Expressibility & Falsification Gaps (W1–W8)
- **Class:** `DRIFT`, `INCOMPLETE-SILENT` · **Severity:** `MED`
- **Observed Gaps (all reproduced in W1–W8 below):**
  1. **Missing standard AEAD integrity notion:** `claim: EtM is INT_CTXT` fails `E_PROVER_UNKNOWN_NOTION` (`std.notions` has `IND_CPA`/`IND_CCA2` but neither `INT_CTXT` nor `INT_PTXT` nor `AE`).
  2. **Orphaned commitment notions:** `Hiding` and `Binding` are registered in `std.notions`, yet `scheme PedersenComm is Commitment:` is a parse error (`E_SCHEME_UNKNOWN_KIND: Valid scheme kinds are: SymEnc, PKE, KEM, Sig, MAC, Hash, Codec, BlockCipher, Aead`), leaving commitment schemes with no kind contract or auto-correctness test.
  3. **Silent auto-test omission on `PKE` over `Point`:** `CramerShoup is PKE` (`m: Point`) compiles and passes manual `test`, yet `oven test` silently omits `CramerShoup: PKE correctness (auto)` with zero `W_SCHEME_ROUNDTRIP_UNTESTABLE` notice.
  4. **Default `Ristretto255` fails default 128-bit target:** `DLOG(Ristretto255)` estimates `126.4 b < 128.0 b` (`⚠ BURNT (WEAK)`, `rc=4`), surprising users because `docs/stdlib/public-key-and-ec.md` recommends `Ristretto255` as the default curve.
  5. **Cryptanalysis blind spots on textbook broken designs:** Across W1, W3, W4, W5, and W8, neither `oven attack` nor `oven bake` flagged:
     - `EaM` (deterministic `HMAC_SHA256(km, pt)` leaking plaintext equality under `IND_CPA`),
     - `SchnorrWeak` (omitting `pk` and `msg` from Fiat–Shamir hash in `scheme ... is Sig:`, AND `c = H(A)` in `protocol WeakFS_Schnorr` — advertised `E_FS_WEAK_TRANSCRIPT` did not fire on either!),
     - `ECDSA_NonceReuse` (hardcoded constant `k = 0x1337133713371337` allowing 2-signature key recovery),
     - `NSPK_Broken` (Lowe's 1995 MitM),
     - `UnauthDH` under `threat malicious` (active MitM).

---

## 3. Workflow-by-Workflow Cryptographer Experience Log (W1–W8)

Every workflow was written from scratch as a working cryptographer following `docs/guide/` and `docs/stdlib/`, and executed across `check`, `test`, `roast`, `bake --no-lean`, `attack`, `estimate`, `cook --to latex`, and `fmt --check`.

| Workflow | Construction | `check` | `test` | `roast` | `bake --no-lean` | `attack` | `estimate` | `latex` / `fmt` | Key Working-Cryptographer Experience & Friction |
|---|---|---|---|---|---|---|---|---|---|
| **W1a** | `EtM` (`AES_CTR` + `HMAC_SHA256`, `is AEAD`, `IND_CPA` + `INT_CTXT`) | `rc=3` (`UNDERBAKED`) | `rc=1` (**2 FAIL**) | `rc=0` | `rc=3` (`UNDERBAKED`) | `rc=0` (`NO WITNESS`) | `rc=3` | — | Hit **3 immediate walls**: (1) `INT_CTXT` not in `std.notions` (`R2-UX-12`); (2) `W_DEPRECATED_ATTR` hint on `import std.crypto.HMAC_SHA256` breaks `oven test` (`R2-UX-09`); (3) `AES_CTR.encrypt(key=..., iv=..., data=...)` inside `scheme` fails VM `E_AMBIGUOUS_ARG_ORDER` (`R2-UX-03`). |
| **W1b** | `EtM` vs `EaM` vs `MtE` (`ChaCha20` + `HMAC_SHA256`, `is AEAD`) | `rc=0` (3 warn) | `rc=0` (**4 PASS**, 3×1000 auto) | `rc=0` | `rc=0` (`◐ PAR-BAKED`) | `rc=0` (`NO WITNESS`) | `rc=0` (`128.0 b`) | ✓ / ✓ | Runtime + 1000-trial auto-correctness worked smoothly on all 3 compositions, **but** `EaM`'s deterministic `HMAC(km, pt)` (trivial 2-query `IND_CPA` break) went completely undetected by `attack` and `bake` (`R2-UX-12`), and `W_ADMIT_HOP` dropped admit strings (`R2-UX-11`). |
| **W2** | Textbook **Cramer–Shoup** PKE over `P256` (`is PKE`, `IND_CCA2`) | `rc=1`→`0` | `rc=0` (**1 PASS**) | `rc=0` | `rc=0` (`◐ PAR-BAKED`) | `rc=0` (`NO WITNESS`) | `rc=0` (`128.0 b`) | ✓ / ✓ | First attempt hit `E_IMPORT_NOT_FOUND` on `import std.crypto.{P256, SHA256}` (yet `estimate` and `attack` both exited `0` — `R2-UX-05`!). After removing the import, full P-256 Cramer–Shoup ran cleanly (2.8 ms) and exported clean `cryptocode` LaTeX, but `oven test` silently omitted `PKE correctness (auto)` (`R2-UX-12`). |
| **W3** | **Schnorr** strong FS vs weak FS (`is Sig`, `EUF_CMA`) + weak-FS `protocol` | `rc=0` (2 warn) | `rc=0` (**4 PASS**, 2×1000 auto) | `rc=0` | `rc=0` (`◐ PAR-BAKED`; proto: **`◌ PROOFED`**) | `rc=0` (`NO WITNESS`) | `rc=0` (`128.0 b`) | ✓ / ✓ | Real Schnorr signing/verification + 1000-trial auto-test + forgery test on `SchnorrWeak` ran cleanly, **but** advertised Weak Fiat–Shamir detector (`E_FS_WEAK_TRANSCRIPT`) missed BOTH `SchnorrWeak` (omits `pk` and `msg`) and `protocol WeakFS_Schnorr` (`c = H(A)`), and `WeakFS_Schnorr` baked **`◌ PROOFED`** (`R2-UX-02`, `R2-UX-12`). |
| **W4** | **Needham–Schroeder PK** (broken) vs **Needham–Schroeder–Lowe** (fixed) | `rc=0` (`✓ OK`) | `rc=0` (0 tests) | `rc=0` | `rc=0` (**`◌ PROOFED`**) | `rc=0` (`NO WITNESS`) | `rc=0` (**`✓ MEETS TARGET`**) | ✓ / ✓ | **Severe soundness & UX failure:** `bake` awarded **`◌ PROOFED`** (`rc=0`) identically to broken `NSPK_Broken` and fixed `NSL_Fixed` (`R2-UX-02`), `estimate` printed **`✓ MEETS TARGET`** with 0 theorems (`R2-UX-05`), and `infoflow.rs` emitted 10 identical false `E_INFOFLOW_SECRET_LEAK` warnings on `aenc(...)` ciphertexts with no spans (`R2-UX-08`). |
| **W5** | **Unauthenticated DH** (MitM) vs **Signed DH** (`threat malicious`) | `rc=0` (`✓ OK`) | `rc=0` (0 tests) | `rc=0` | `rc=0` (**`◌ PROOFED`**) | `rc=0` (`NO WITNESS`) | `rc=0` (**`✓ MEETS TARGET`**) | ✓ / ✓ | `UnauthDH` under `threat malicious` baked **`◌ PROOFED`** (`rc=0`) indistinguishable from `SignedDH` (`R2-UX-02`); `estimate` printed **`✓ MEETS TARGET`** (`R2-UX-05`). |
| **W6** | **Hybrid KEM-DEM** (`MLKEM-768` + `ChaCha20_Poly1305`, `is PKE`, `QPT`/`QROM`) | `rc=0` (2 warn) | `rc=0` (**2 PASS**, 1000 auto) | `rc=0` | `rc=0` (`◐ PAR-BAKED`, `164.3 b` Q) | `rc=0` (`NO WITNESS`) | `rc=0` (`181.0/164.3 b`) | ✓ / ✓ | **Best-behaved workflow:** ML-KEM-768 + ChaCha20-Poly1305 passed 1000 auto-correctness trials in 460 ms, `QPT` threat automatically switched Stage 5 to quantum Core-SVP (`164.3 b`), and `latex`/`fmt` worked cleanly. |
| **W7** | **Pedersen Commitment** (`is Commitment`, `Hiding` + `Binding`, homomorphic) | `rc=1`→`0` | `rc=0` (**1 PASS**) | `rc=0` | `rc=4` (`⚠ BURNT WEAK`, `126.4 b`) | `rc=0` (`NO WITNESS`) | `rc=4` | ✓ / ✓ | `is Commitment` failed to parse (`E_SCHEME_UNKNOWN_KIND`, `R2-UX-12`) despite `Hiding`/`Binding` being in `std.notions`; untyped `scheme PedersenComm:` worked in `test` (homomorphism verified) but `Ristretto255` hit `126.4 b < 128.0 b` with typo `"current current curve"` (`R2-UX-11`). |
| **W8** | **ECDSA** constant nonce vs RFC 6979 deterministic vs fresh random (`is Sig`) | `rc=0` (2 warn) | `rc=0` (**4 PASS**, 3×1000 auto) | `rc=0` | `rc=0` (`◐ PAR-BAKED`, Stage 2 `INCONCLUSIVE`) | `rc=0` (`WARNINGS DETECTED / INCONCLUSIVE`) | `rc=0` (`128.0 b`) | ✓ / ✓ | All 3 schemes + 2-sig key-recovery test executed cleanly (3×1000 trials passed), **but** `ECDSA_NonceReuse` (constant `k = 0x1337133713371337`) was not caught; `oven attack` printed `WARNINGS DETECTED` / `INCONCLUSIVE` with **0 warnings and no reason** (`R2-UX-11`, `R2-UX-12`). |

---

## 4. `examples/01..22` Audit Table (Actual vs `examples/README.md`)

All 22 official examples were run with `check`, `test`, `roast`, `bake --no-lean`, `attack`, plus the specific commands from `examples/README.md`.

| File | `check` | `test` | `bake --no-lean` (rc) | `attack` (rc) | Matches `examples/README.md`? | Notes / Discrepancies |
|---|---|---|---|---|---|---|
| `01_using_primitives.oven` | OK | 5P/0F | `○ NO CLAIMS` (0) | `NO WITNESS` (0) | Yes | Clean. |
| `02_functions_and_pipelines.oven` | OK | 5P/0F | `○ NO CLAIMS` (0) | `🔥 BURNT` (5, `BRK-19`) | Yes | `bake` emits `W_UNCLAIMED_ATTACK_FOUND` (`BRK-19` on Caesar demo). |
| `03_generating_keys.oven` | OK | 6P/0F | `○ NO CLAIMS` (0) | `NO WITNESS` (0) | Yes | Clean. |
| `04_defining_a_primitive.oven` | OK | 3P/0F | `○ NO CLAIMS` (0, `W_ATTACK_INCONCLUSIVE`) | `WARNINGS` (0) | **NO (DRIFT)** | README prescribes `oven attack --pillar sym`, which reports `no concrete sym targets found` (`R2-UX-10`). |
| `05_defining_a_protocol.oven` | OK | 2P/0F | **`◌ PROOFED` (0)** | `NO WITNESS` (0) | Partial | `test`/`roast` match; `bake` gives `◌ PROOFED` with 0 theorems (`R2-UX-02`). |
| `06_multi_round_protocol.oven` | OK | 3P/0F | **`◌ PROOFED` (0)** | `NO WITNESS` (0) | Partial | `test` matches; `bake` gives `◌ PROOFED` with 0 theorems (`R2-UX-02`). |
| `07_defining_a_functionality.oven` | OK | 1P/0F | **`◌ PROOFED` (0)** | `NO WITNESS` (0) | Partial | `SimpleOT realizes F_OT` gets `◌ PROOFED` with NO proof or simulator (`R2-UX-02`). |
| `08_scenarios.oven` | OK | 0P/0F | **`◌ PROOFED` (0)** | `NO WITNESS` (0) | **NO (BUG)** | `roast --scenario schnorr_honest` **ignores `[seed = 0x5C40]`** (`R2-UX-07`) and leaks `{__type: "ECPoint", ...}` (`R2-UX-11`). |
| `09_attacking_weak_ciphers.oven` | OK | 1P/0F | `○ NO CLAIMS` (0) | `🔥 BURNT` (5, 3 witnesses) | Yes | `oven attack` matches (`BRK-19`, `BRK-20`, `BRK-21`). |
| `10_custom_attack_plugins.oven` | warn | 0P/0F | `○ NO CLAIMS` (0, `E_INFOFLOW`) | `FINDINGS` (5) | Yes | `attack --plugin` works; `bake` emits false `E_INFOFLOW_SECRET_LEAK` on `nonce <-$ Bits(64)` with no span (`R2-UX-08`). |
| `11_writing_an_attack.oven` | OK | 3P/0F | `○ NO CLAIMS` (0) | `NO WITNESS` (0) | Yes | Clean. |
| `12_ind_cpa_game_elgamal.oven` | OK | 1P/0F | `◌ PROOFED` (0) | `NO WITNESS` (0) | Yes | Works because `Real_EG ~> H_Blind by egg` is split out before `by reduce` (unlike `docs/guide/05:L233`!). |
| `13_ind_cpa_prf_outline.oven` | OK | 0P/0F | `◐ PAR-BAKED` (0) | `NO WITNESS` (0) | Yes | Matches (`E_PROVER_UNPROVED_LEMMA` + `W_PROVER_UNCHECKED_TACTIC`). |
| `14_simulation_based_proof.oven` | OK | 1P/0F | `◐ PAR-BAKED` (0) | `NO WITNESS` (0) | Yes | Matches. |
| `15_scheme_security_notions.oven` | warn | 2P/0F | **`○ NO CLAIMS` (0)** | `🔥 BURNT` (5, `BRK-20`) | **NO (DRIFT)** | README & header claim `oven bake` returns `🔥 BURNT (BRK-20)`, actual is `○ NO CLAIMS` (`rc=0`, `R2-UX-10`). |
| `16_concrete_security_and_tightness.oven` | OK | 0P/0F | `⚠ BURNT (WEAK)` (4) | `NO WITNESS` (0) | Yes (UX bug) | Verdict matches, but `oven estimate` stamps warnings `(warning · ✓ BAKED)` (`R2-UX-11`). |
| `17_perfect_secrecy.oven` | OK | 2P/0F | **`🔥 BURNT` (5)** | `NO WITNESS` (0) | **NO (BUG)** | README & header expect `◐ PAR-BAKED`, actual is false **`🔥 BURNT`** (`E_PROVER_PERF_NONZERO_BOUND` on `stat_tvd \| loss: 0`, `R2-UX-04`). |
| `18_custom_assumption.oven` | OK | 0P/0F | `◌ PROOFED` (0) | `NO WITNESS` (0) | Yes | Matches. |
| `19_symbolic_privacy_equivalence.oven` | OK | 0P/0F | `○ NO CLAIMS` (0, `E_INFOFLOW`) | `NO WITNESS` (0); `--pillar equiv`: 1 dist, 1 equiv | Yes (bug in bake) | `--pillar equiv` matches; `bake` emits 4 false `E_INFOFLOW_SECRET_LEAK` on `senc(...)` (`R2-UX-08`). |
| `20_zk_circuits.oven` | OK | 1P/0F | **`◌ PROOFED` (0)** | `FINDINGS` (5); `--pillar zk`: 3 findings | Yes (notes gap) | `--pillar zk` matches; `bake` gives `◌ PROOFED` on `LeakyPreimage` (known `DEEP-SLV-05`). |
| `21_stubs_and_resolve.oven` | OK | 1P/0F | `○ NO CLAIMS` (0, `E_INFOFLOW`) | `NO WITNESS` (0) | Yes (bug in bake) | `resolve` matches (`ChaCha20_Poly1305`); `bake` flags commitment opening `r` with spanless `E_INFOFLOW_SECRET_LEAK`. |
| `22_saffron_pke.oven` | OK | 5P/0F | `✓ BAKED` (0) | `NO WITNESS` (0) | Yes | Clean (subject to `S17-A-01` Rust-only default). |

---

## 5. Failing `docs/` Code-Block Diagnosis Table (All 27 Non-OK Blocks from `baseline_verdicts.tsv`)

| Doc Location | Fence Type | `bake --no-lean` Verdict (rc) | Primary Diagnostics | Root Cause Category |
|---|---|---|---|---|
| `docs/guide/01-syntax-and-basics.md:L34, L208, L262` | ```` ```oven fragment ```` (×3) | `RAW` (1) | `E_NAME_UNDEFINED` | **Expected fragment** (not self-contained; exposes noisy 1-char suggestions `'H'`/`'CX'` — `R2-UX-11`). |
| `docs/guide/02-functions-and-pipelines.md:L48` | ```` ```oven fragment ```` | `RAW` (1) | `E_NAME_UNDEFINED` | **Expected fragment**. |
| `docs/guide/02-functions-and-pipelines.md:L230` | ```` ```oven ```` | `BURNT_WEAK` (4) | `E_COMPLEX_BELOW_TARGET`, `W_ATTACK_OUTSIDE_THREAT_MODEL` (`BRK-22`) | **Pedagogical weak-bound example** (`bound: 1`), **plus UX bug**: `BRK-22` mislabeled `W_ATTACK_OUTSIDE_THREAT_MODEL` (`R2-UX-11`). |
| `docs/guide/03-protocols-and-scenarios.md:L164` | ```` ```oven ```` | `UNDERBAKED` (3) | `E_ADEQ_UNKNOWN_REALIZES` | **Incomplete doc block** (references undeclared `F_MultiRound_PSI_CA` without `fragment` tag). |
| `docs/guide/03-protocols-and-scenarios.md:L204, L243` | ```` ```oven fragment ```` (×2) | `RAW` (1) | `E_NAME_UNDEFINED` | **Expected fragment**. |
| `docs/guide/04-zkp-and-contracts.md:L147` | ```` ```oven fragment ```` | `RAW` (1) | `E_NAME_UNDEFINED` | **Expected fragment**. |
| `docs/guide/05-proofs-and-baking.md:L127` | ```` ```oven ```` | `UNDERBAKED` (3) | `E_PROVER_UNCHECKED_TACTIC`, `E_PROVER_UNBOUND_GAME` | **Stale L3 doc block**: uses `level L3` with abstract unbound games & opaque `reduce`/`egg (hint)`, which Spec 15 F3 now fails closed at L3. |
| `docs/guide/05-proofs-and-baking.md:L153` | ```` ```oven ```` | `BURNT_WEAK` (4) | `E_COMPLEX_TIGHTNESS_COLLAPSE` | **Intentional demo** (shows P-256 tightness collapse at `U = 2^30`). |
| `docs/guide/05-proofs-and-baking.md:L196` | ```` ```oven ```` | `UNDERBAKED` (3) | `E_PROVER_UNCHECKED_TACTIC`, `E_PROVER_UNBOUND_GAME`, `E_COMPLEX_TIGHTNESS_COLLAPSE` | **Stale L3 doc + mathematically wrong P-521 comment** (`90.3 b < 128 b`, `R2-UX-10`). |
| `docs/guide/05-proofs-and-baking.md:L233` | ```` ```oven ```` | **`BURNT` (5)** | **`E_CERT_REDUCTION_ENDPOINT_INVALID`** | **REAL COMPILER BUG (`R2-UX-01`)**: valid ElGamal verified reduction on 3-tuple `(pk, c1, c2)` rejected by `proofoven-certcheck`! |
| `docs/guide/05-proofs-and-baking.md:L330, L434, L479` | ```` ```oven ```` (×3) | `UNDERBAKED` (3) | `E_ADEQ_UNKNOWN_REALIZES` | **Incomplete doc blocks** (unmarked fragments missing `functionality` declarations). |
| `docs/guide/05-proofs-and-baking.md:L538, L556, L574` | ```` ```oven ```` (×3) | `UNDERBAKED` (3) | `E_PROVER_UNCHECKED_TACTIC`, `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` | **Stale L3 doc blocks** (`h_coeff`, `indiff`, `agm` fail closed at L3 under Spec 15 F3, and lack `refine` parameter bindings for `q_e`/`q_p`/`q`/`d`). |
| `docs/guide/05-proofs-and-baking.md:L681, L709` | ```` ```oven ```` (×2) | `BURNT` (5) | `BRK-19`, `BRK-21-CCA` | **Intentional negative demos** (broken Caesar `IND_CPA` and 3-round Feistel `SPRP`). |
| `docs/guide/06-cryptanalysis-and-bench.md:L209` | ```` ```oven ```` | **`RAW` (1)** | **`E_PLUGIN_INVALID_SCHEMA`** | **Broken doc syntax (`R2-UX-10`)**: omits mandatory `on <ir_layer>` on `detector`/`attack_model`. |
| `docs/guide/06-cryptanalysis-and-bench.md:L239` | ```` ```oven ```` | `RAW` (1) | `E_NAME_UNDEFINED` (`caesar_enc`) | **Unmarked fragment** (missing `caesar_enc`/`caesar_dec` definitions). |
| `docs/stdlib/assumptions.md:L27` | ```` ```oven ```` | **`UNDERBAKED` (3)** | **`E_ADEQ_UNDECLARED_ASSUMPTION`** | **REAL COMPILER BUG (`R2-UX-06`)**: Gate 4 rejects valid `by reduce (DDH(G) \| MLWE(...))`. |
| `docs/stdlib/classical-and-legacy.md:L181` | ```` ```oven ```` | **`RAW` (1)** | **`E_PLUGIN_INVALID_SCHEMA`** | **Broken doc syntax (`R2-UX-10`)**: omits mandatory `on <ir_layer>` on `attack_model`. |
| `docs/stdlib/mpc-2pc-and-garbling.md:L76, L113` | ```` ```oven ```` (×2) | **`RAW` (1)** | **`E_SYN_UNEXPECTED_TOKEN`** | **Broken doc syntax (`R2-UX-10`)**: teaches unparseable nested `on input(...):` handlers. |

*(Summary of the 27 non-OK `docs/` rows in `baseline_verdicts.tsv`: **2 real compiler bugs** [`R2-UX-01`, `R2-UX-06`], **4 broken/unparseable doc blocks** [`R2-UX-10`], **5 stale L3 doc blocks** [Spec 15 F3], **11 fragments** [7 marked `fragment`, 4 unmarked missing declarations], **3 intentional negative demos**, and **2 weak-bound/PAR-BAKED demos** [one exposing `R2-UX-11`].)*
