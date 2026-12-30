# Soundness Remediation: Trust Base, Verdicts, Estimator, Attacker & Static Checks

> **Status:** Planned, 2026-12-28.
> **Source:** five-subsystem audit (proof checker/Lean bridge, prover/estimator, attack engine, IR/stdlib diagnostics, bake/evaluator) run against `compiler/target/release/oven` built 2026-12-28 22:38, on top of `main` at `5e9708b`. Every `✔` finding was re-run by the lead; `◦` was reproduced by an auditor; `(read)` is from reading code only.
> **Evidence in this folder:**
> - `fixtures/`: 70 repro programs. Every one is a security property the current tool gets wrong.
> - `manifest.tsv`: 61 rows (fixture, `oven` invocation, pattern that shows the bug). Controls and the two `absent` rows are explained in `fixtures/README.md`.
> - `tools/run_fixtures.py`: runs the manifest against an `oven` binary and exits 1 while any bug still reproduces. Today: **61 of 61 wrong**.
> - `tools/forge/`: generator for the forged certificates used by PC-02..04.
>
> **Relation to specs 14 and 15:** spec 14 lists ~250 language/robustness defects and spec 15 defines semantic certificates. This spec is the **acceptance evidence** for the security-soundness subset and adds findings neither covers (estimator, attacker, static checks, verdict aggregation). Where an item overlaps, the spec 16 fixtures are the gate; see §6.

---

## Legend

- Severity: `CRITICAL` (an insecure or unproven object can be reported secure/verified, or a real proof rejected) / `HIGH` / `MED` / `LOW`.
- `✔` re-run and confirmed by the lead · `◦` reproduced by an auditor · `(read)` code reading only.
- Finding IDs: `PC` proof checking, `VD` verdict, `ES` estimator, `AT` attacker, `SC` static checks & stdlib metadata, `EV` evaluator semantics.
- Line numbers are from the audit build and are approximate after in-flight edits.

## Headline

A **false proof step is accepted as machine-checked**. This theorem:

```oven
level L3
module OTP_Width(secparam lambda = 128):
  game Real_Weak:
    m = 0xdeadbeefdeadbeefdeadbeefdeadbeef:128
    k <-$ Bits(1)
    c = k xor m
    return c
  game Ideal_Uniform:
    c <-$ Bits(128)
    return c
  theorem one_bit_key_is_perfect
    threat chosen-plaintext adversary (PPT)
    claim: Real_Weak === Ideal_Uniform
    bound: 0
  proof:
    Real_Weak ~> Ideal_Uniform by egg | loss: 0
```

bakes to `[◌ PROOFED]` with `✓ verified Real_Weak ~> Ideal_Uniform by egg` and `Provable: ∞ (IT) b` (`pc01_otp_width_egg.oven`). A 1-bit key cannot give perfect secrecy for a 128-bit message. The one-time-pad rewrite is replayed without checking the bit width its Lean soundness lemma requires, because lowering turns every `Bits(…)` into the same `BitVec` token.

Around that, five more classes fail:

| Class | Representative wrong result | Fixture |
|---|---|---|
| Certificate trust | A forged V1 certificate with zero hops and `claim_start == claim_end` is `ACCEPTED (Rust-Checked)` with `--source` | `pc02` |
| Bake verdict | A MAC whose `verify` always returns `true` bakes `◌ PROOFED` as EUF-CMA | `vd01` |
| Estimator | `assuming std.assump.FakeAssumption` is rated `128.0 b ✓ MEETS TARGET`; XOR named `Totally_Secure_AES256` rated 256 b | `es04`, `es08` |
| Attacker | Renaming `r` → `rho` hides a nonce-reuse break; harmless `r = 2` geometry is `🔥 BURNT`; `"replay"` in an abort string counts as a replay guard | `at04`, `at01` |
| Static checks | `std.legacy["MD5"]` runs real MD5 with a clean `check`; one dead `K = AES_GCM` line turns MD5 from 🔥 BURNT to ◌ PROOFED | `sc01`, `sc02` |

## Root causes

| # | Root cause | Findings |
|---|---|---|
| RC-1 | **Names instead of resolution**: families, broken primitives, threat models, roles, detectors keyed on `contains(name)` or parameter/variable names. | ES-05, ES-08, AT-01..05, AT-09, SC-01..04, VD-09 |
| RC-2 | **Fail-open defaults**: errors, budgets, missing params, missing bounds become secure, `no attack`, or factor 1. | ES-01, ES-06, ES-07, ES-10, ES-16, AT-06, VD-03, VD-04 |
| RC-3 | **Prover-asserted evidence is trusted**: numbers, booleans, labels and self-described advantage/verified flags in certificates and witnesses. | PC-03, PC-04, PC-05, AT-07, VD-06 |
| RC-4 | **Labels instead of semantics**: `realizes`/`indiff`/`~=`/`===`, `constant_time`, default notions, `MEETS TARGET` on unverified inputs. | VD-01, VD-05, VD-07, VD-08, SC-05, ES-02 |
| RC-5 | **Fixed probe constants and fixed seed** let a program special-case the attacker's tests; "re-executed" re-runs the same known inputs. | AT-05, SC-06 |
| RC-6 | **Erased or unconnected types**: widths and moduli dropped in lowering; key size never bounds security; `is Kind` implies a security claim the spec says it must not. | PC-01, ES-09, VD-08 |

---

## A. Proof checking and certificate trust base (PC)

Gate **G-S16-1**: all `pc*` manifest rows are `ok` before any other wave claims progress on soundness.

### PC-01 `CRITICAL` ✔ — `Bits`/`Zq` width and modulus are erased during lowering; OTP/masking hops are unsound
- **Where:** `proofoven-prover/src/game_lower.rs:2341-2356` (`normalize_canon_dist` maps every `bits(n)` to `"BitVec"`), `:553-559` (`normalize_sample_dist`); `proofoven-prover` hop applier; Lean side `lean/ProofOven/Metatheory/RewriteSoundness.lean:780-781` requires matched widths (`SameUniformDist (allBitVecs n) (fun k => k ^^^ m) id`).
- **Observed:** `pc01_otp_width_egg.oven` (1-bit key, fixed 128-bit message, `===`, `by egg`) → `✓ verified`, `Provable: ∞ (IT) b`, exit 0 at `--level L3`. `pc01_otp_onebit.oven` (1-bit key, same bit width on both sides) → `✓ verified`, ◌ PROOFED. Both are false.
- **Fix:** keep width and modulus in the canonical distribution type (`BitVec(n)`, `Zq(q)`); a rewrite rule may fire only when the side conditions of its Lean lemma hold on the typed terms; when a width is unknown, fail closed (`E_CERT_WIDTH_UNPROVEN`) instead of replaying.
- **Acceptance:** PC-01 rows `ok`; a hop that changes the message width is rejected; an OTP with equal widths still verifies.

### PC-02 `CRITICAL` ✔ — `verify-cert --source` accepts a forged certificate with no hops
- **Where:** `proofoven-certcheck/src/cert.rs:573-585` (V1) and `cert_v2.rs:252-260`: an empty hop list is accepted if `claim_start == claim_end`; `proofoven-cli/src/bake.rs:6067-6145` (V1 source binding) and `:6148-6195` (V2) bind only the TypedIR digest, rigor level and theorem name (V1 also assumptions and bound) — not the claim endpoints, game definitions or hops. Lean V1 mirrors the empty check (`certcheck_bridge.rs:1865-1868`).
- **Observed:** starting from the real `examples/12_ind_cpa_game_elgamal.oven` certificate, setting `claim_start = claim_end = "FakeStart"` and `hops = []` gives `ACCEPTED (Rust-Checked)` with `--source` (`pc02_forged_v1_empty.json`). A one-hop trivial `CryptoExprEquiv x ≡ x` between fake games is accepted too (`pc04_forged_v1_trivial_hop.json`).
- **Fix:** bind the source digest to the actual theorem statement: claim endpoints, game definitions, hop list and proof text (digest of the remark/lowered proof), and require `claim_start`/`claim_end` to equal the source's. Reject empty chains unless the source theorem is literally `G ~ G` for the same resolved game, checked by name *and* digest.
- **Acceptance:** `pc02`, `pc04` (trivial-hop) `ok`; a genuinely regenerated certificate for example 12 still verifies.

### PC-03 `CRITICAL` ◦ — V2 `Statistical` / `BadEvent` / `HCoeff` rules are arithmetic only, never tied to the game ASTs
- **Where:** `proofoven-certcheck/src/hop_v2.rs:638-808` (`validate_stat_rule_v2`: `g_from`/`g_to` used only by `UniformBijection`; `BirthdayBound`, `FailureUnionBound`, `LeftoverHash`, `SchwartzZippel`, … only compare prover-supplied integers with `distance_bound`); `:1020-1035` checks `distance_bound ≤ hop_loss`; Lean `lean/ProofOven/Kernel/HopProofV2.lean:119-157`, `Metatheory/GameIrSoundness.lean:603-614` (`statistical_v2_sound` concludes only the arithmetic predicate).
- **Observed:** `Real = sample a: Bits(1); return a` vs `Ideal = sample x: Bits(128); return x`, hop evidence `FailureUnionBound { count: 1, per_step: 0 }`, loss 0 → `ACCEPTED (ProofCertificateV2 · Rust-Checked)` without `--source` (`pc03_forged_v2.json`); with `--source` and a one-game empty chain, also accepted (`pc03_forged_v2_empty.json`).
- **Fix:** each statistical rule must inspect the two games it relates (e.g. `FailureUnionBound` needs the bad-event predicate and per-step probabilities from the AST; `LeftoverHash` needs key length, seed length and `extract` term). Whether the proof lives in Rust or Lean, the Lean theorem must conclude the semantic relation, not the checker's boolean. Until a rule has a semantic checker, emit `E_CERT_RULE_UNSUPPORTED`.
- **Acceptance:** `pc03` rows `ok`; the existing good certificates (example 12 and spec 15 fixtures) still pass.

### PC-04 `HIGH` ✔/◦ — V1 evidence is self-reported
- **Where:** `proofoven-certcheck/src/hop.rs:515` `(None, None) ⇒ Ok(())` for opaque reductions; `:440-490` trusts `identical_outside`, `pr_bad_bound`, free-text `detail`, `sim_isolated`; `:650-662` `LeanWitness` only requires a non-empty `theorem_name` and whitelisted axioms, never looking up the theorem; Lean mirrors (`HopProof.lean:480-510`). Overlaps spec 14 **PRF-16**.
- **Observed:** `pc04_forged_v1_opaque_reduction.json` (Reduction evidence with no endpoint traces) → `ACCEPTED (Rust-Checked)`.
- **Fix:** drop evidence forms that carry only booleans/text from the certificate schema, or make each one require a checked object (endpoint trace, lemma digest and statement match, simulator game digest). `LeanWitness` must be checked against the live environment for the exact statement, not a name.
- **Acceptance:** `pc04` opaque row `ok`; V1 certificates produced by the current prover either carry the required content or are rejected as unsupported.

### PC-05 `MED` (read) — Lean witness evidence never checks the theorem statement
`proofoven-certcheck/src/hop_v2.rs:1536-1551` rejects `LeanWitnessV2` in Rust, but `lean/ProofOven/Kernel/HopProofV2.lean:578-579` accepts `!isBlankStr theoremName && liveVerified`; the bridge's check (`certcheck_v2_bridge.rs:2189-2205`) only tests `env.contains wthm` and axiom-cleanliness, so `Nat.add_comm` satisfies any hop. V1 Lean has no witness lookup at all (`HopProof.lean:509`). **Fix:** the witness must be the proof of a theorem whose statement is *this hop's* games and loss (compare elaborated type), generated by the emitter, not supplied by name.

### PC-06 `LOW` (read) — `Quantum.lean` ships two custom axioms, contrary to the guide and the audit
`lean/ProofOven/Quantum.lean:262,272` declare `qrom_semiclassical_o2h_axiom` and `qrom_unruh_o2h_axiom`; `docs/guide/05-proofs-and-baking.md:693` says `ProofOven.Quantum` has 0 custom axioms; `proofoven-lean-bridge/src/audit.rs:327-343` scans only `Kernel` and `Metatheory`, so `oven audit-axioms` misses them. **Fix:** scan every `ProofOven` module, print the real count, and treat Layer-1 assumptions as named assumptions in the theorem, not axioms.

### PC-07 `LOW` (read) — Untrusted metadata interpolated into a Lean block comment
`proofoven-certcheck/src/core_v3.rs:2348-2365` writes `theorem_name`, `cost_summary` and the trusted instance into `/- … -/` without escaping; a `-/` in any field ends the comment and can inject commands before `#print axioms`. **Fix:** escape or reject `-/` in every interpolated field.

### PC-08 `LOW` (read) — Lean certificate cache ignores kernel source changes
`proofoven-lean-bridge/src/runner.rs:197-215`: the cache key is `lean_root` plus the emitted source's BLAKE3, so in a long-lived process (LSP/server/WASM) a changed imported `.lean` file still returns the old acceptance. **Fix:** include hashes of the imported kernel sources in the key, or drop the cache.

---

## B. Bake verdict fails open (VD)

### VD-01 `CRITICAL` ✔ — Forgeable `Sig`/`MAC` schemes bake `◌ PROOFED` as EUF-CMA
- **Where:** `proofoven-cli/src/runner.rs:1037-1046` (Sig), `:1082-1091` (MAC): the generated check only signs/tags a message and verifies the honest signature; there is no tampered-message, tampered-signature or wrong-key test, and no forger in the attack engine.
- **Observed:** `scheme S is MAC` with `fn verify(…) -> Bool: return true` → `Claims checked against default EUF-CMA (scheme S)`, ◌ PROOFED, exit 0 (`vd01_mac_always_true.oven`; same for `vd01_sig_always_true.oven`).
- **Fix:** the default notion check must be a real test: sample a forgery on a message/tag not produced by the oracle and require rejection (`E_SCHEME_FORGERY_ACCEPTED` → 🔥 BURNT); add a generic EUF-CMA forger probe to the attack engine. Do not label a scheme "checked against EUF-CMA" until such a check exists.
- **Acceptance:** VD-01 rows `ok`; a real MAC (HMAC) passes.

### VD-02 `CRITICAL` ✔ — Deterministic encryption is `◌ PROOFED` as IND-CPA
- **Where:** `proofoven-ir/src/schemes.rs:3536-3560` only emits warning `W_SCHEME_DETERMINISTIC_ENCRYPT`; `proofoven-cli/src/bake.rs:2990` blocks only `Raw`/`Underbaked` diagnostics, never warnings.
- **Observed:** `encrypt(pt,key) = pt xor key` as `is SymEnc` → ◌ PROOFED, exit 0, with the warning text itself saying "deterministic encryption is not IND-CPA secure" (`vd02_det_symenc.oven`).
- **Fix:** deterministic SymEnc (no randomness and no nonce in the encrypt path) is already a witness whether randomness is absent: default IND-CPA becomes 🔥 BURNT (`E_SCHEME_DETERMINISTIC_ENCRYPT`), and equality-of-ciphertexts is a 1-query CPA distinguisher. `--strict` must not be needed.
- **Acceptance:** VD-02 row `ok`.

### VD-03 `CRITICAL` ✔ — `🔥 BURNT` diagnostics from Stage 1 are shown but ignored in the verdict
- **Where:** `proofoven-cli/src/bake.rs:2986-2987` folds only `Raw`/`Underbaked` into the final verdict (`:3380` merges `analysis` + `prover` only); `Burnt`/`BurntWeak` errors bypass it.
- **Observed:** `vd03_nonce_reuse_ignored.oven` shows `[E_INFOFLOW_SECRET_LEAK] … 🔥 BURNT` in Diagnostics but the header is `◌ PROOFED`, exit 0.
- **Fix:** `final_verdict` = worst over **all** diagnostics with a verdict, including diagnostics emitted by `check` and Stage 1. Never print ◌ PROOFED when any 🔥 diagnostic is present.
- **Acceptance:** VD-03 row `ok`.

### VD-04 `CRITICAL` ✔ — Scheme correctness loader errors are swallowed
- **Where:** `proofoven-cli/src/bake.rs:3080` `if let Ok((auto_outcomes, _untestable_notes)) = execute_scheme_auto_properties(…)`; the error and skip notes are discarded.
- **Observed:** `vd04_correctness_load_error.oven` has a top-level `y = 1 / 0` (so loading fails) and a `decrypt` that does not round-trip; `oven bake` → ◌ PROOFED, exit 0.
- **Fix:** propagate the error (`✗ RAW` or `E_SCHEME_CORRECTNESS_UNRUNNABLE`), never PROOFED. Surface `SkipUntestable` as a diagnostic that blocks claims.
- **Acceptance:** VD-04 row `ok`.

### VD-05 `HIGH` ✔ — `realizes` / `indiff` are tautologies; `~=`/`===` are plain equality at runtime
- **Where:** `proofoven-eval/src/eval.rs:2393-2417` (`eval_expr_realizes` and `eval_expr_indiff` return `Ok(Bool(true))`); `eval.rs:2669-2673` and `vm.rs:3677-3685` map `Indist`, `IndistComp`, `IndistStat`, `IndistPerf`, `IsNotion` to `values_equal`. Overlaps spec 14 **PRF-14, PRF-21, EVL-26**.
- **Observed:** `assert("hello" realizes "goodbye")` and `assert("hello" indiff "world" using "sim")` both pass (`vd05_realizes_indiff_taut.oven`); `~=` passes exactly when the values are equal (`vd05_equality_as_indist.oven`).
- **Fix:** make these constructs proof-only; at runtime reject them with `E_UNIMPLEMENTED_PROOF_ONLY` (fail closed). A test block must not be able to assert a security property. Only implement runtime evaluation for spec-15 small-instance games, with a statistical test (see EV-01).
- **Acceptance:** VD-05 rows `ok`.

### VD-06 `HIGH` ✔ — Scheme-notion claims skip `check_reduction_hop`
- **Where:** `proofoven-prover/src/prover.rs:3223-3239`: when `is_standalone_by` and `scheme_notion_ctx`, the prover sets `mechanically_verified = true` without calling `check_reduction_hop`; the body of `reduction R(A) …` is never checked there (later Stage 4 may reject, but Stage 3 shows `✓ verified`).
- **Observed:** `vd06_scheme_notion_reduction_unchecked.oven` (`reduction R(A) for DDH(G): return 0`, `by reduce DDH(G) using R`) → `check` 0 errors, `✓ verified Start ~> Goal by reduce`.
- **Fix:** route standalone scheme notions through the same reduction checker; an opaque/unchecked reduction must emit `E_PROVER_REDUCTION_UNCHECKED`, not `✓ verified`. Related spec 14 **PRF-11j**.
- **Acceptance:** VD-06 row `ok`.

### VD-07 `HIGH` ✔ — `AEAD` and `PKE` are checked only against IND-CPA
- **Where:** `proofoven-cli/src/bake.rs:982-992` maps `"aead"` and `"pke"` to `("IND-CPA", …)`.
- **Observed:** `vd07_aead_ind_cpa_only.oven` reports `Claims checked against default IND-CPA (scheme S)` for an `is AEAD` scheme; the auto property is also labelled `SymEnc correctness`.
- **Fix:** give each kind the right default notion(s) (AEAD → IND-CPA + INT-CTXT/AE security; PKE → IND-CPA, with IND-CCA only on request), or none until the notion is implemented; never claim more than is checked.
- **Acceptance:** VD-07 row `ok`.

### VD-08 `HIGH` ✔ — `scheme S is <Kind>` implies a security notion, contrary to spec 13
- **Where:** `proofoven-cli/src/bake.rs` derives "Default Scheme Notions" from the kind. Spec 13 §4: a kind is an *interface contract* (methods, shapes, generated correctness property); security is the separate explicit `claim: S is N` (spec 15 D12).
- **Observed:** `vd08_symenc_kind_implicit_claim.oven` (`is SymEnc`, no claim) prints `Claims checked against default IND-CPA (scheme S)` and burns. The untyped `scheme S:` gives `○ NO CLAIMS` + `W_UNCLAIMED_ATTACK_FOUND`.
- **Fix:** decode: `is Kind` ⇒ contract + correctness only; `claim: S is N` ⇒ the security claim, resolved against `std.notions` (VD-09). Update guide §5.2 to match.
- **Acceptance:** VD-08 row `ok`; example 15 and docs updated to the explicit `claim:` form.

### VD-09 `HIGH` ✔ — Notion names in `claim: S is N` are not resolved
- **Where:** prover scheme-claim handling (no lookup in `std.notions`).
- **Observed:** `claim: ShiftCipher is NOT_A_NOTION` checks clean and burns (`vd09_claim_unknown_notion.oven`, fixture derived from `claim.oven`). It should be `E_PROVER_UNKNOWN_NOTION`, as `E_PROVER_UNKNOWN_ASSUMPTION` now is.
- **Fix:** resolve `N` against the notion library; unknown ⇒ error; a notion whose experiment is unimplemented ⇒ `E_VERDICT_UNSUPPORTED` (not a silent burn/pass).
- **Acceptance:** VD-09 row `ok`; a real `claim: S is IND_CPA` still bakes.

---

## C. Bit-security estimator (ES)

### ES-01 `CRITICAL` ✔ — Any proven constant bound ≤ 2^-40 is dropped and replaced by λ
- **Where:** `proofoven-prover/src/estimator.rs:978,1061` `if bound.constant > 1e-12` … `worst_provable = lambda; bottleneck = "Unconstrained"`.
- **Observed:** `bound: 1 / 2^100` at λ = 256 → `Provable: 256.0 b · Target: 256.0 b · ✓ MEETS TARGET` (`es01_tiny_bound_dropped.oven`); the true bound is 100 b.
- **Fix:** never replace a known bound by λ; a constant bound `c` costs `log2(1/c)` bits and is a *lower* cap (worse is the minimum). Only *unknown* bounds may fall back, and then to 0/`Unconstrained` as a warning, never to λ.
- **Acceptance:** ES-01 row `ok`.

### ES-02 `CRITICAL` ✔ — User `estimators:` overrides can fabricate any security level
- **Where:** `proofoven-prover/src/estimator.rs:1517-1523,1381-1394`: symmetric/`grover` branches return the user number as direct bits; overrides are allowed for RSA/DDH/LWE (the Shor guard only zeroes quantum).
- **Observed:** `estimators: RSA = Grover(4096)` → `Provable: 4096.0 b ✓ MEETS TARGET` (`es02_override_grover_rsa.oven`); `MLWE = Grover(2048)` → 2048 b classical / 1024 b quantum (`es02_override_grover_lwe.oven`).
- **Fix:** an override may only *lower* an estimate (user claims a better attack), never raise it; whitelist sensible override forms per family; reject `Grover(k)` for non-symmetric families (`E_ESTIMATOR_OVERRIDE_INVALID`).
- **Acceptance:** ES-02 rows `ok`.

### ES-03 `CRITICAL` ✔ — MLWE anchors ignore η (noise) entirely
- **Where:** `estimator.rs:752-758`: `if n == 256 && q == 3329 { match k { 2 => (118,…,404), 3 => (181,…,620), … } }`; `eta` is not an input.
- **Observed:** `eta = 10000` → `MLWE CoreSVP(n=256,k=3,q=3329,beta=620) 181.0 / 164.0 ✓ MEETS TARGET` (`es03_mlwe_eta_ignored.oven`).
- **Fix:** run the estimator crate (`estimators/src/lwe.rs`) for all `(n,k,q,eta)` including the NIST shapes; the table entries only as precomputed cache keyed on all parameters.
- **Acceptance:** ES-03 row `ok`.

### ES-04 `CRITICAL` ✔ — Unresolved prefixes and property names are accepted as assumptions
- **Where:** `proofoven-prover/src/prover.rs:5907-5913,5996-6022`; `estimator.rs:1565-1577,1578-1643`: any `std.assump.*`, `pke.*`, `zkp.*` prefix is a "known standard assumption"; names `correctness`, `binding`, `hiding`, `soundness`, `privacy` are treated as 128-bit symmetric assumptions.
- **Observed:** `assuming std.assump.FakeAssumption` → 128 b ✓ (`es04_std_assump_fake.oven`); `bound: Adv(Correctness)` → 128 b ✓ (`es04_property_name.oven`). Overlaps spec 14 **PRF-06**.
- **Fix:** resolve the assumption to a declaration in `std.assump`/module scope; only catalogued entries carry security; unknown ⇒ `E_PROVER_UNKNOWN_ASSUMPTION`; property names are not assumptions.
- **Acceptance:** ES-04 rows `ok`.

### ES-05 `CRITICAL` ✔ — Quantum-physical assumptions are substring-matched
- **Where:** `estimator.rs:1400-1416,1792-1793`: `is_quantum_physical_assumption` matches `entanglement`, `unclonable`, `chsh`, `bell`, … and returns `(lambda, lambda)` (full classical *and* quantum).
- **Observed:** a locally declared `assumption FakeEntanglement` with `target: quantum 128 bits` → `128.0 / 128.0 ✓ MEETS TARGET` (`es05_fake_entanglement.oven`).
- **Fix:** quantum models come from the catalog, with explicit classical/quantum pairs; no substring inference. Unknown ⇒ error.
- **Acceptance:** ES-05 row `ok`.

### ES-06 `HIGH` ✔ — Missing parameters silently default to secure presets
- **Where:** `estimator.rs:705,1776,1726-1734,1760-1765`: DDH/DLOG → P-256, RSA → 3072, LWE → ML-KEM-768, SIS → Dilibium defaults.
- **Observed:** `assuming DDH` with no algebra/parameters → `PollardRho/GGM(P-256) 128.0 / 0.0 ✓ MEETS TARGET` (`es06_ddh_default_p256.oven`).
- **Fix:** missing parameters ⇒ `E_ESTIMATOR_MISSING_PARAM`; defaults only if explicitly configured as a `profile` default, and labelled as assumed.
- **Acceptance:** ES-06 row `ok`.

### ES-07 `HIGH` ✔ — Missing factors/query parameters default to 1 and erase tightness loss
- **Where:** `estimator.rs:1958-1965,1985-2002,874-875`: `unwrap_or(1.0)`; unknown factors skipped; `delta`/`q_h` default 1.0.
- **Observed:** `bound: typo_N * Adv(MLWE)` with no `typo_N` → Tightness Loss 0.0 b, 181 b ✓ (`es07_typo_factor.oven`); `q_H^2 / 2^lambda` with `q_H` omitted → 128 b ✓ at target 128 (`es07_missing_qh.oven`), while `q_H = 2^20` gives 88 b classical.
- **Fix:** an unbound factor or symbol in a bound is an error (`E_BOUND_UNDEFINED_SYMBOL`); no `unwrap_or(1.0)`.
- **Acceptance:** ES-07 rows `ok`.

### ES-08 `CRITICAL` ✔ — Family and strength are decided by substrings of the assumption argument
- **Where:** `estimator.rs:727-746` (`estimate_symmetric`: `low.contains("3des")` → Sweet32, `low.contains("des")` → 56 b, `low.contains("aes256"|…)` → 256 b, …); also `:492,510,563-567,610-630,906-909,1650,1781,1802,1811` and `proofoven-prover/src/prover.rs:6254` (`low.contains("hmac")`).
- **Observed:** `CodesignAES` (real AES-128) → `56.0 b`, `BURNT (WEAK)` (`es08_codesign_aes_rated_des.oven`); `MyAES128` = `m xor k` → 128 b ✓ (`es08_fake_aes_override.oven`); `Totally_Secure_AES256_Trust_Me` = XOR → 256 b ✓ (`es08_nonsense_name_override.oven`); a generic unknown name → 128 b ✓ (`es08_generic_default.oven`).
- **Fix:** `estimate_symmetric` and every sibling take a resolved primitive/assumption **ID** and look it up in the catalog metadata (`key_bits`, block size, broken flag, security level) — no string matching anywhere in the estimator. Unknown/user-defined primitives get an explicit "unverified, generic λ" label and cannot satisfy a concrete target without a warning.
- **Acceptance:** ES-08 rows `ok`; add a negative test that no `contains`-based branch remains in the estimator (e.g. a grep-based CI check on `estimator.rs`).

### ES-09 `CRITICAL` ✔ — No keyspace awareness and no brute-force detector
- **Where:** `estimator.rs` never reads the key type or the `keygen` signature; `proofoven-cryptanalysis/src/proto_falsify.rs:1568-1608` has five fixed cipher shapes only; `key_bits` exists only as stdlib metadata (`primitives.rs`).
- **Observed:**
  - Single-byte XOR (`Byte` key, 256 keys) → `oven attack`: NO WITNESS, `oven bake`: ◌ PROOFED (`es09_xor8_proofed.oven`).
  - AES-128 with a 16-bit key → ◌ PROOFED (`es09_aes16key_proofed.oven`).
  - Additive shift mod 2^64 → ◌ PROOFED (`es09_shift64_proofed.oven`).
  - Substitution cipher (26! keys) → ◌ PROOFED (`es09_subst_proofed.oven`).
  - Theorem `assuming PRP(AES128)` with key `Bits(16)` vs `Bits(128)` → both `128.0 b ✓ MEETS TARGET` (`es09_theorem_16bit_key.oven`).
  - `Caesar` with `k % 26` from a 128-bit key **is** caught (BRK-19) only because it still looks like Z_26 shifting (`es09_caesar_bigkey.oven`, control).
- **Fix:**
  1. `oven attack`: a generic brute-force probe that enumerates all keys when `log2|K| ≤ 2^24` (from the key parameter type / `keygen` return type), tested against 1–2 known plaintext/ciphertext pairs and re-verified on fresh random input. Above the ceiling, emit `W_SMALL_KEYSPACE` if `log2|K| < λ`.
  2. `oven bake`/estimator: `Provable = min(assumption estimate, log2|K|)` (quantum `log2|K|/2`); parse the key type from the scheme/`keygen`.
  3. Add the structural probes: solve linear/affine keys over any modulus (`ct = pt + k`, `ct = pt xor k'), and generalise frequency analysis beyond Caesar (`classical.rs:293`).
- **Acceptance:** ES-09 rows `ok`; controls unchanged.

### ES-10 `HIGH` ✔ — A theorem with only `admit` and no `bound:` is rated `∞ (IT)`
- **Where:** `prover.rs:577-604,612-623`: `estimate_ir` reads only `headers.bound`, defaulting to `BoundExpr::zero()`; `admit_count` and the summed hop bound are ignored.
- **Observed:** `by admit` with no `bound:` → `Provable: ∞ (IT) b · ✓ MEETS TARGET` (`es10_admit_nobound_inf.oven`).
- **Fix:** estimate from the actual proof: admitted hops contribute their statement (or `Unconstrained`), not zero; missing `bound:` is an error or `Unknown`, never 0.
- **Acceptance:** ES-10 row `ok`.

### ES-11 `HIGH` ✔ — Post-quantum hybrid guard and Shor rejection are name matches
- **Where:** `prover.rs:6339-6368,2018`: `has_pq_hybrid_guard` searches the theorem name/assuming/claim for `"hybrid"` plus a PQ substring (`lwe`, `mlwe`, …), so `hybrid_rsa_mlwe` consuming RSA under QROM bypasses `E_ADEQ_QUANTUM_BROKEN_ASSUMP`.
- **Observed:** RSA + MLWE under `threat PPT in QROM(H)` → `check` 0 errors, no Shor error, `✓ MEETS TARGET` (`es11_pqguard_name.oven`).
- **Fix:** the guard is about the reduction structure (does the protocol use a PQ assumption *in place of* the classical one), not the identifier; the Shor check belongs to resolved assumption metadata (RSA/DH/EC are quantum-broken regardless of names).
- **Acceptance:** ES-11 row `ok`.

### ES-12 `HIGH` (read) — Every `Pow2Ratio` statistical term is labelled a birthday bound with a 2/3 quantum factor
`estimator.rs:1000-1033`: `StatTerm::Pow2Ratio` → `BirthdayBound`, quantum `bits * 2/3`, for `q_H^2/2^λ` and EC05 `q_D/2^224` alike; there is no generic `2/3`-power law for linear terms. **Fix:** classify the term from its shape; quantum cost per term (Grover `bits/2` vs collision `bits/3`); reject unknown forms. Overlaps memory/time: no fixture in the manifest (reading-only); add one when touched.

### ES-13 `HIGH` (read) — Estimator crate minimises quantum along the classical path
`proofoven-estimators/src/lwe.rs:238-243,298-303`; `lpn.rs:57-61`; `sd.rs:86-89,142-147,211-216`: `best_q` is updated only inside `if c < best_c`, so the minimum quantum cost can be overstated. `sd.rs:39-43`: `w > r` (Prange impossible) returns `log2 binom(n,w) − log2 binom(r,w)`, i.e. ~1 iteration, not ISD cost. `lpn.rs:52-53`: BKW table term is `log2(a·b)` instead of ~`2^b`. `lwe.rs:505`: `synthesize_params` accepts a preset whose own estimate is below target (CLI reports `ml-kem-512 … 117.7 b` for `--target-bits 128`). **Fix:** minimise classical and quantum independently; fix the three formulas against the cited literature; hold the target as a hard filter.

### ES-14 `MED` (read) — `negl(λ)` and raw terms silently become λ bits
`estimator.rs:1035-1043,1045-1057`: `negl(λ)` ⇒ exactly λ bits; non-numeric `Raw` terms skipped and fall through to the λ-bit `Unconstrained` default. **Fix:** `negl(λ)` is asymptotic and cannot meet a concrete target without a refined bound; unknown terms are `Unknown` (0 bits proven), not λ.

### ES-15 `MED` ✔ — `--synthesize-params` recommends a preset below its own target
Instrumented in ES-13; no separate fixture (covered by the same fix).

### ES-16 `LOW` ✔ — The name rule also mislabels `CodesignAES` (kept as an ES-08 fixture)
No separate item; listed here so a search for the earlier report finds it.

---

## D. Attack engine (AT)

Gate **G-S16-4** also requires: **no static/heuristic finding is reported as `🔥 BURNT`** and **no probe input is a fixed constant**.

### AT-01 `CRITICAL` ✔ — Replay guard is a keyword match
- **Where:** `proofoven-cryptanalysis/src/proto_falsify.rs:298-306` `mentions_replay_guard`: `contains("last_round"|"seen"|"replay"|"counter"|"seq"|"fresh")`, also matched in `abort_msg` (`:257-269`); same in `proofoven-ir/src/lower.rs:2028-2041`.
- **Observed:**
  - Evasion: replace the check with trivially-true `verify r > 0 else abort("replay")` → no `PROTO-REPLAY` (`at01_replay_guard_evaded.oven`).
  - False positive: rename `last_round` → `lr` and `abort("replay")` → `abort("stale")` in example 06's pattern → `🔥 BURNT [PROTO-REPLAY]` (`at01_replay_false_positive.oven`).
- **Fix:** decide freshness from the IR/state machine: does the verified condition pin the round number to the expected next value and does it update state? Abort strings are diagnostics text only.
- **Acceptance:** AT-01 rows `ok`; example 06 and the baseline still detect.

### AT-02 `CRITICAL` ✔ — Missing `zkpVfy` is name-based and any `verify` mentioning the variable clears it
- **Where:** `proto_falsify.rs:312-321` `is_proof_var` (`pi|proof|pf|*proof*`); `:491-527` any `Verify` whose condition mentions the variable clears the pending proof; `:530-545` false-positive surface for any variable with "proof" in its name.
- **Observed:** rename `pi_L` → `sigma_L` → `NO WITNESS` (`at02_zkp_rename_evaded.oven`); add `verify len(pi_L) > 0 else abort("bad_zkp")` → `NO WITNESS` (`at02_zkp_fake_verify.oven`); baseline `at02_zkp_base.oven` detects `PROTO-MISSING-ZKP`.
- **Fix:** derive proof-ness from the protocol/functionality spec (a `proof`-typed field, a `zkpVfy` call), not the identifier; clearing requires a real verification of the proof object against a statement, not any mention. Rename/sigma evasion and fake length-check must still report the missing verification (or report "verification not recognized" as an error rather than silently passing).
- **Acceptance:** AT-02 rows `ok`; baseline stays detected.

### AT-03 `CRITICAL` ✔ — Frozen Heart is identifier-name driven and the "witness" is a canned value
- **Where:** `proto_falsify.rs:694-757`: `is_challenge_var` (`c|chal|challenge|…`), `is_commitment_ident` (`A|R|t|comm`), `is_public_stmt_ident`, callee whitelist `H|RO|hash|sha256|…`, context by substring `schnorr|fiat|sigma|nizk`; `:813-824`: the witness is a fixed Z_23*, `g=5, sk=3, c=7, z=4` computation gated only by `q == 11`, never executing the user's function.
- **Observed:** `fn sigma_prove(pk, r): A = g^r; c = H(A); z = r + c*sk` → `🔥 BURNT [PROTO-FROZEN-HEART]` (`at03_frozen_heart_base.oven`); same code with `beta` instead of `c` → `NO WITNESS` (`at03_frozen_heart_rename_evaded.oven`).
- **Fix:** detect the Fiat–Shamir pattern structurally (transcript hash input vs challenge), execute the found challenge computation on a real forgery run, and record the actual computed transcript/advantage. A static finding is a warning; a `BURNT` needs a verified witness.
- **Acceptance:** AT-03 rename row `ok` (must still find the structural issue); witness values in the diagnostic come from execution.

### AT-04 `HIGH` ✔ — Nonce reuse is a name heuristic, its "key recovery" is hard-coded, and manual rounds are missed
- **Where:** `proto_falsify.rs:921-929` `is_nonce_var` (`r|k|nonce|iv|rand` + prefixes); `:1178-1190` `is_crypto_rhs` = string contains `*|%|sign|encrypt|AES|…`; `:932-951` key-recovery check is hard-coded Z_101 `sk=37`; `:960-963` emits it; `:1099-1103` recurses into `ManualRound` with a fresh scope.
- **Observed:** `r = 7; s1 = sk + r; s2 = sk*3 + r mod 101` → `🔥 BURNT [NONCE-REUSE]` with trace `sk = 37` (`at04_nonce_reuse_base.oven`); same with `rho` → `NO WITNESS` (`at04_nonce_reuse_rho_evaded.oven`); `r = 2; area = r*r*d; perim = (r*d) % 26` → `🔥 BURNT [NONCE-REUSE] NonceReuse` with the same fabricated Z_101/`sk=37` trace (`at04_nonce_reuse_geom_false_positive.oven`); nonce sampled in round 1 and reused in rounds 3/6 → no `NONCE-REUSE` (`at04_nonce_reuse_manual_round_missed.oven`).
- **Fix:** identify nonces by dataflow (sampled value under `<-$` that leaves a party and is later combined with a secret in the same algebraic role), not by names; compute the key-recovery result by executing the algebraic solver on the actual moduli, never the canned `sk=37`; carry the scope across `ManualRound`.
- **Acceptance:** AT-04 rows `ok`; the geometry function produces no finding; the manual-round reuse is caught.

### AT-05 `CRITICAL` ✔ — "Fresh re-execution" uses fixed probe constants and a fixed seed; a program can special-case them
- **Where:** `proto_falsify.rs:1371-1373` `CA_EVAL_SEED = 0x5052…`, step caps; Vigenère constants `KEY=[11,4,12,14,13]` ("LEMON"), `M0=[0;20]`, `M_FRESH="HELLOWORLD"` (`:1729-1734`); Caesar `PT=[0..8]`, `M_FRESH=[19,4,18,19]` (`:2048-2049`); Feistel trial arrays (`:2518-2519,2581-2586,2650-2655,2736-2741`); ECB `KEY=[0xA5;16]`, `M0=[0x41;32]`, `M2=[0x5A;32]` (`:2942-2946`).
- **Observed:** `at05_vigenere_spoof_reverified.oven` behaves as Vigenère only when `key == [11,4,12,14,13] and len(pt) <= 20`, otherwise `(pt[i]+key[i%len]+i)%26` → `🔥 BURNT [BRK-20] … ✓ VERIFIED (re-executed) … recovered key "LEMON"`. The "fresh" ciphertext is another known constant. Baseline `at05_vigenere_plain.oven` detects correctly.
- **Fix:** draw all probe keys, messages and re-execution inputs from a runtime-random walk (OS entropy by default for `oven attack`; `--seed` only for deterministic repro), never constants; re-check the recovered key on several fresh random pairs and by re-running the probe mapper itself. Make the probe family wider than one key length (lengths 1, 5, 11, 20, random).
- **Acceptance:** AT-05 row `ok`; a spoofing implementation gets NO WITNESS or a non-verified finding because the spoof does not generalise.

### AT-06 `HIGH` ✔ — Budget exhaustion / evaluator error is treated as "no attack"
- **Where:** `proto_falsify.rs:1528-1548` `call_fn_with_budget` returns `res.ok()`; step-limit/timeout/error → `None`; every probe treats `None` as `NoMatch` (`:1897,2107,2532-2541,2930`).
- **Observed:** `at06_vigenere_budget_exhausted.oven` (correct Vigenère with a `for i in 0..300000` padding loop) → `NO WITNESS` (26 ms), versus BRK-20 for the plain one.
- **Fix:** distinguish `NoMatch` from `Inconclusive`; return `E_ATTACK_BUDGET_EXCEEDED`/`W_ATTACK_INCONCLUSIVE` and make `oven bake` show the attack stage as inconclusive (never as "0 witnesses found"), or run the probe with higher budget / out-of-process.
- **Acceptance:** AT-06 row `ok`.

### AT-07 `MED` (read) — Advantages, query counts, access models and "verified" flags are asserted
`proto_falsify.rs` sets `observed_advantage: Some(1.0)` at 12 witness sites (`:174,607,876,1000,1859,1975,2025,2250,2638,2712,2891,3011`); `queries`/`data_bytes` are literals; `reexecuted_verified: true` is set by the probe that claims to verify itself; Feistel/CCA traces say "3/3" while requiring 4/4 (`:2633-2635,2886-2888`). **Fix:** measure advantage statistically over fresh random trials (or compute the exact distinguishing probability from the queried responses), count queries, and verify re-execution in a separate verifier function; align the trace counts.

### AT-08 `MED` ✔ — Findings explicitly marked `reexecuted_verified: false` still force `🔥 BURNT`
`proofoven-cryptanalysis/src/lib.rs:62-66` says "Zero False-Positive Contract" then keeps all `PROTO-*`/`NONCE-REUSE`; `:72-75` turns their diagnostic into `Burnt`. Confirmed via AT-01/03/04 rows (`🔥 BURNT (0 verified witness(es) · 1 heuristic)`, `Advantage: 1.0000`). **Fix:** unverified static findings are `W_*` warnings or a separate "suspected" class; `BURNT` requires at least one verified witness. (AT-01..04 rows will then flip on their own evidence after their structural fixes.)

### AT-09 `MED` ✔ — ROS detector flags a single-session protocol
`proofoven-cryptanalysis/src/zk_detectors.rs:3091,3204-3211,3225`: attribution by name/annotation (`musig2|…|fiat_shamir`), suppression by threat-model substring (`sequential|single-session`), fallback fires for any ≥2-party 3-move `r`/`g^r`/`r + c*sk`. **Observed:** `oven attack examples/06_multi_round_protocol.oven` → `E_PROTO_CONCURRENT_ROS … without single-session guard` (`at09_ros_single_session.oven`). **Fix:** decide concurrency from the protocol's round/session structure and threat model, not substrings.

### AT-10 `LOW` (read) — Ciphertext-only frequency analysis is dead code with magic thresholds
`proofoven-cryptanalysis/src/classical.rs:205-206,306,429-440,461`: fixed probe plaintexts, `threshold = max(120, 0.8·len)`, `min_ioc_threshold=0.053`, `z>=3.5`, `full_ioc<0.052`; `break_caesar_ciphertext`/`break_vigenere_ciphertext` are referenced only by tests, never wired into `oven attack`. **Fix:** wire it (or delete it) and derive thresholds from the declared confidence level.

### AT-11 `HIGH` ✔ — Two schemes with the same method name ⇒ the attacker attacks neither
`proto_falsify.rs` candidate discovery treats `encrypt` by bare name, while spec 13 namespaces scheme members by scheme. **Observed:** `two_symenc.oven` (a broken Caesar-like `ShiftCipher` + broken `RepeatingShift`, both defining `encrypt`) → `oven attack` `NO WITNESS`, `oven bake` `◌ PROOFED` (`at11_two_schemes_no_attack.oven`). **Fix:** enumerate methods per scheme (`Scheme.method`), not by bare name; add a fixture where both schemes are broken and both are reported.

---

## E. Static checks and stdlib metadata (SC)

### SC-01 `CRITICAL` ✔ — Broken-primitive scanner misses index syntax, so real MD5 runs clean
- **Where:** `proofoven-ir/src/primitives.rs:4005-4018`: only `Expr::Ident` / `Expr::Field` call `lookup_weak_or_broken_primitive`; `Expr::Index` recurses without resolving a string key.
- **Observed:** `h = std.legacy["MD5"]; print(h("abc"))` → `check` 0 errors 0 warnings, prints the real MD5 digest (`sc01_md5_index_syntax.oven`); in a protocol, `std.legacy["MD5"](...)` → ◌ PROOFED while `std.legacy.MD5(...)` → 🔥 BURNT (`sc01_md5_direct.oven` control vs `sc01_md5_index_in_protocol.oven`).
- **Fix:** resolve index/alias/import forms to the primitive ID at name resolution and run broken-primitive detection on the resolved ID; add tests for `import std as S; S.legacy["MD5"]` and dynamic keys (reject non-static keys in security-relevant positions).
- **Acceptance:** SC-01 rows `ok`.

### SC-02 `CRITICAL` ✔ — A dead identifier named `AES_GCM` downgrades MD5 and silences the unauthenticated-encryption warning
- **Where:** `proofoven-cli/src/bake.rs:767` `has_strong_aead = all_proto_idents.iter().any(|id| is_strong_aead_token(id))` only looks at identifier tokens, not at dataflow; `:339-362` `is_critical_hash_callee` by callee-name substrings (`sign|verify|commit|mac|hmac|kdf|auth|prove`); `proofoven-ir/src/typecheck.rs:2808-2820,2912` `scan_expr_for_integrity` treats any identifier/field named `AES_GCM|MAC|Verify|Sign|tag` as integrity protection; `:2503-2552` classifies `AES_CTR/CFB/OFB/CBC` `.encrypt` as authenticated.
- **Observed:** `sc02_dead_aes_gcm_downgrade.oven` adds `K = AES_GCM` next to `H = std.legacy.MD5("msg")` → `check` only `W_BROKEN_PRIMITIVE`, `bake` ◌ PROOFED and the warning falsely claims "wrapped by an authenticated cipher"; removing the dead line returns 🔥 BURNT. `sc02_unused_aead_silences_an.oven` sends `AES_CTR.encrypt(...)` with a dead `K = AES_GCM` → 0 warnings; removing the line gives `W_AN_ENC_WITHOUT_MAC`.
- **Fix:** compute criticality by dataflow: does the hash value flow into a commitment/MAC/signature/KDF (or is a broken primitive used in an assumed property)? Does the sent ciphertext come from an authenticated cipher? Dead identifiers must not count. `AES_CTR` etc. are not authenticated. Remove name lists; resolve primitives to IDs.
- **Acceptance:** SC-02 rows `ok`.

### SC-03 `HIGH` ✔ — MD5 inside a helper function is hidden from `bake`
- **Where:** `proofoven-cli/src/bake.rs:807` `let applies = f.in_protocol.is_some() || f.is_import;`; findings recorded while scanning top-level `Fn` bodies have neither.
- **Observed:** `wrap_md5.oven` (`fn fingerprint(x) = std.legacy.MD5(x)` called from protocol `P`) → `check` warns only at `fn fingerprint`, `bake` ◌ PROOFED; same call inline → 🔥 BURNT.
- **Fix:** tag every diagnostic with the declaration and call graph; bake must fold findings from reachable helpers too.
- **Acceptance:** SC-03 row `ok`.

### SC-04 `MED` ✔ — Deterministic-encryption detection is silenced by a nonce parameter name or a method named `sample`
- **Where:** `proofoven-ir/src/schemes.rs:3536-3558` suppresses the warning when any parameter name contains `nonce`/`iv`; `:690-700` `is_stdlib_method_probabilistic` treats any call whose method is `sample|commit|prove|keygen|gen|encaps` as randomness regardless of owner.
- **Observed:** `sc04_nonce_param_silences_det.oven` (deterministic XOR with an unused `nonce` param, read via `nonce[0..0]`) → only `W_SCHEME_NO_KEYGEN`; `sc04_sample_method_silences_det.oven` (calls unrelated `Util.sample`) → only `W_SCHEME_NO_KEYGEN`. Baseline `sc04_det_baseline.oven` warns correctly.
- **Fix:** randomness = presence of `<-$` sampling whose value flows into the ciphertext (or a resolved, catalogued randomized primitive call), independent of names; parameter-name matching removed.
- **Acceptance:** SC-04 `absent` rows now match (warning present).

### SC-05 `MED` (read) — Metadata vs runtime mismatches and an over-strong constant-time claim
- `proofoven-ir/src/primitives.rs:552` marks `AES_GCM` `constant_time: true`, but `proofoven-eval/src/stdlib/crypto.rs:5863-5867` GHASH uses table lookups indexed by secret nibbles.
- `primitives.rs:523` says AES_GCM supports 128–256-bit keys; runtime (`crypto.rs:7302-7311`) rejects anything but 16 bytes.
- `primitives.rs:484-516` lists `AES256` as Recommended with `runtime_backed: false`, yet `print(AES256)` → `E_NAME_UNDEFINED` (`sc05_aes256_listed_missing.oven`).
- `lookup_weak_or_broken_primitive` (`:3359-3366`) hardcodes four alias rewrites, not the common `resolve_primitive_alias` (`:2537-2552`), so `TDES`/`DES3`/`AES_CBC`/`SHA-1` resolve in metadata but are not flagged as broken.
- **Fix:** one primitive registry with one resolver; every catalog field backed by the runtime or removed; drop the `constant_time` claim or implement constant-time GHASH.
- **Acceptance:** SC-05 row (`AES256`) `ok`; alias tests added; catalog parity test similar to spec 14's `STD-*` rule.

### SC-06 `MED` ✔ — The default evaluator RNG is a fixed public seed
- **Where:** `proofoven-eval/src/value.rs:108` `seed: 0x5052_4F4F_4630_3031`; `eval.rs:174-176` seeds ChaCha20 from `opts.seed` unless `--seed os`.
- **Observed:** `roast sc06_fixed_default_seed.oven` twice in separate processes prints `0x26d82073e266acb5ee2e656dd935da7b` both times (`sc06_fixed_default_seed.oven`). Every default nonce/keygen/test sample is predictable.
- **Fix:** for `test`/`bake` properties keep reproducibility but print a notice ("deterministic seed; pass `--seed os` for real randomness"); for `attack` probes and any security claim, sample from OS entropy by default. Ensure `reset_for_trial` does not discard `seed_bytes` and `fork_with_seed` respects `--seed os` (`eval.rs:306-308,271-276`; `runner.rs:18-22`).
- **Acceptance:** SC-06 row `ok`.

---

## F. Evaluator semantics (EV)

### EV-01 `HIGH` ✔ — `Pr[...]` is a fixed 1,000-trial Monte Carlo; `tvd` has no statistical test
- **Where:** `proofoven-eval/src/eval.rs:2576-2588` (`trials = 1000`, non-bool mapped to `false` via `unwrap_or(false)`); `proofoven-eval/src/dist.rs:236-254,349-368` (`tvd` = `0.5·Σ|p1−p2|` over empirical frequencies).
- **Observed:** `ev01_monte_carlo_1000.oven`: `tvd` of two 100-sample i.i.d. `uniform(0..2)` draws prints `0.0499999…` and fails `< 0.01`; `Pr[bernoulli(0.000001)]` prints `0` and fails `> 0`. Conversely `assert(Pr[…] <= 2^-128)` passes vacuously.
- **Fix:** define a confidence level and trial budget; report a confidence interval / error bound; for events rarer than 1/trials either compute exactly (small domains) or return "insufficient samples" rather than 0. Never let a test pass on an under-sampled upper bound without a stated confidence.
- **Acceptance:** EV-01 row `ok` (test reports insufficient samples / exact value).

### EV-02 `MED` ✔ — `exec_protocol` silently defines `sk_s = 1`, `sk_l = 1`, `pk = 2g`
- **Where:** `proofoven-eval/src/eval.rs:3683-3707`: missing locals of those names become `Value::Int(1)` / `2·G`.
- **Observed:** `ev02_default_hardcoded_keys.oven` uses `pk`/`sk_s` with no inputs, runs, and `assert(r.A.output == 1)` passes.
- **Fix:** missing protocol inputs are an error; default keys belong to scenario fixtures, never the interpreter.
- **Acceptance:** EV-02 row `ok`.

### EV-03 `MED` (read) — `--random-inputs` shrinks keys to 4 digits
`eval.rs:3925-3970`: EC scalars `gen_range(1..10000)`, `Int`/`BigInt` replaced by `1..10000` / `1..hi`. **Fix:** sample from the declared type/domain (`Scalar` order, `Bits(n)` full width).

### EV-04 `MED` (read) — Sampling has modulo bias and type-unsound fallbacks
`dist.rs:192-199` `sample_bigint_below` uses `mod_norm(random_bytes, modulus)` (not rejection sampling); `:47-49` domain fallbacks return `rng.next_u64() as i128` for `Elem`/`Nat`/`Int` (never negative; not a group element). **Fix:** rejection sampling for all moduli; reject unsupported domains (`E_EVAL_UNSUPPORTED_DOMAIN`) instead of fabricating a value.

### EV-05 `MED` (read) — Claim-gating witness filter is keyword-based; missing advantage defaults to 1.0; tiny bounds become 1e-6
`proofoven-cli/src/witness.rs:124-145` `witness_refutes_claim`: `observed_advantage.unwrap_or(1.0)`; threat model by token substrings (`cca`, `eav`, `semi-honest`, …); `Some(StaticAudit) | None => true`; symbolic bounds fall back to the hardcoded `1e-6` threshold; `parse_concrete_numeric_bound` (`bake.rs:939-980`) only parses decimals/fractions. **Fix:** threat models use the structured grammar (spec 14 PRO-01); missing advantage means "unmeasured", not 1.0; bounds are compared symbolically/exactly (see spec 14 PRF-19); static audits are not witnesses. Cross-ref AT-07, AT-08.

---

## G. Waves and gates

Order is chosen so that nothing can claim `PROOFED`/`certified` on an unsound base. Each wave turns its manifest rows from `BUG` to `ok` and adds the stated negative tests.

- **Wave S0 — Evidence gate (now, no code changes).**
  - Wire `specs/16-soundness-remediation/tools/run_fixtures.py` into CI beside spec 15's `run_must_fail.sh`. It must fail while any row is `BUG`.
  - Block marketing/guide claims until S1–S2: `docs/guide/05-proofs-and-baking.md` gets a one-paragraph "Current limitations" box pointing here.
  - Do not add new features on top of the estimator or certificate paths until S1–S3 land.

- **Wave S1 — Trust base (gate G-S16-1).** PC-01 (typed distributions through lowering and rule side conditions), PC-02 (source-bound certificates), PC-03 (semantic statistical rules or reject), PC-04/05 (no self-reported evidence), PC-06..08 (audit/escape/cache).
  - Exit: all `pc*` rows `ok`; example 12 and the spec-15 fixtures still certify; a width-changing hop is rejected.

- **Wave S2 — Bake verdict fail-closed (gate G-S16-2).** VD-01..09: fold all diagnostics into the verdict; add real forgery/determinism negative tests; make `realizes`/`indiff` proof-only; route scheme-notion reductions through the checker; separate contract from notion (`is Kind` ≠ claim); resolve notion names.
  - Exit: all `vd*` rows `ok`; a "PROOFED" header never co-occurs with a 🔥 diagnostic.

- **Wave S3 — Estimator (gate G-S16-3).** ES-01..15: resolved-ID lookups replacing every `contains`; no user override may raise a bound; missing params/symbols are errors; keyspace cap; fix the estimator crate formulas and quantum minimisation.
  - Exit: all `es*` rows `ok`; CI grep gate that `estimator.rs` contains no `to_ascii_lowercase`/`contains("` family match; `oven estimate` agrees with `bake`.

- **Wave S4 — Attack engine (gate G-S16-4).** AT-01..11: structural detectors (replay, zkp, Frozen Heart, nonce reuse) from IR/dataflow; randomised probes and fresh re-execution; budget ⇒ inconclusive; measured advantage; no `BURNT` for unverified static findings; generic brute force + linear/affine probe + keyspace-aware estimate; per-scheme candidate discovery.
  - Exit: all `at*` rows `ok`, including rename-evasion rows (must still detect) and spoof row (must not verify a non-generalising cipher).

- **Wave S5 — Static checks and stdlib registry (gate G-S16-5).** SC-01..06: resolve index/alias primitives, dataflow-based criticality, reachable-helper findings, randomness by sampling not names, one primitive registry and runtime-backed metadata, seed policy.
  - Exit: all `sc*` rows `ok`; a catalog parity test fails if a listed primitive has no runtime.

- **Wave S6 — Evaluator semantics (gate G-S16-6).** EV-01..05: confidence-bounded probability, no hardcoded protocol secrets, type-true random inputs, unbiased sampling, structured witness filtering.
  - Exit: all `ev*` rows `ok`.

**Suggested immediate sequencing inside S1–S3:** PC-01 (biggest single false proof) → VD-01..04 (cheap fail-closed switches) → PC-02 (source binding) → ES-01..09 → PC-03 (needs design with spec 15) → rest. AT and SC waves are independent and can proceed in parallel after S0.

## H. Overlap with specs 13, 14 and 15

| Spec 16 item | Existing item | Resolution |
|---|---|---|
| PC-01 width erasure | spec 15 §0 C1 (Lean semantics samples ≤16 values; placeholder algebra), spec 14 PRF-16/17 | Spec 15's semantic core must carry types; spec 16's `pc01` fixture is the acceptance test. |
| PC-02/03/04 certificate binding | spec 14 PRF-16, PRF-17, PRF-18; spec 15 §3.4 | PRF-16's "bind source" is here extended to claim/games/hops and made a gate before any slice ships. |
| PC-05/06/07/08 | — (new) | New findings; add to spec 14 §A only after this spec's wave lands. |
| VD-06 reduction check | spec 14 PRF-11j | Same fix; `vd06` gating fixture. |
| VD-05 / runtime equality | spec 14 PRF-14, PRF-21, EVL-26 | Make proof-only now (fail closed); spec 15 slice 3 may add small-instance semantics later. |
| VD-08 `is Kind` | spec 13 §4, spec 15 D12 | Spec 13 is right: kind = contract; security = `claim: S is N`. Remove the implicit notion. |
| ES-04 assumption resolution | spec 14 PRF-06, PRO-03, PRF-07, CHK-04 | Same resolution pass; spec 16 adds the argument-resolution requirement for `PRP(X)`. |
| ES-08 name matching | — (audit finding, root cause of the earlier report; spec 14 has no item) | New; replace all substring decisions with resolved IDs. |
| ES-09 keyspace | spec 04 §399 (planned, unimplemented) | Implement the brute-force bound + generic probe here. |
| AT-01..04, AT-09 | spec 14 PRO-01.. etc. cover protocol DSL structure; no detector dataflow item | New; detectors move to IR dataflow. |
| AT-05/06/07 | spec 14 TOOL-02 (mislabelled re-executed attacks), TOOL-03 | Spec 16 requires randomised probes and `Inconclusive`; TOOL-02's "re-executed" label is not evidence until AT-05 lands. |
| SC-01..04, SC-06 | spec 14 STD-22/23, EVL-28/29 adjacent | New; unified registry and dataflow criticality. |
| EV-01..05 | spec 14 EVL-28/29, PRF-19 | EV-01's statistics belong with spec 15's small-instance execution (§3.5); it may only give feedback, never verdicts. |

Where spec 14 already lists a P0 item, it stays in spec 14's wave plan with **this spec's fixture as the acceptance test** (a wave is not done until the matching manifest rows are `ok`).

## I. Decisions needed

| # | Question | Recommendation |
|---|---|---|
| D1 | Does a 🔥 diagnostic from any stage force the bake verdict to 🔥 BURNT (even with `--no-lean`)? | **Yes.** PROOFED must mean no open defect. |
| D2 | What wording for estimates that rest on admitted/unverified inputs? | Show `conditional on admitted hops` and never `✓ MEETS TARGET`; show the bottleneck name with `unverified` if unresolved. |
| D3 | Brute-force ceiling for the generic detector? | **2^24 keys**, wall-clock capped, with `W_SMALL_KEYSPACE` above it. |
| D4 | Default RNG in `attack` probes and security claims? | OS entropy by default; fixed seed only with `--seed <n>` and labelled deterministic. Keep fixed seed for `test`/properties but print the notice. |
| D5 | Static heuristic findings — what verdict class? | Never `BURNT`; a separate `W_HEURISTIC_*`/suspected finding. `BURNT` requires a verified witness. |
| D6 | Scheme kind vs notion | Follow spec 13: `is Kind` is a contract; only `claim: S is N` claims security. |
| D7 | `realizes` / `indiff` in `test` blocks | Reject with `E_UNIMPLEMENTED_PROOF_ONLY` until spec 15 slice 3 implements real small-instance semantics. |
| D8 | Opaque/unsupported reductions and tactics | `E_PROVER_UNCHECKED` / unsupported, never `✓ verified`; all of spec 14 PRF-11 follows this rule. |

**Decided 2026-12-29 (user):** D1 yes; D2, D6, D7 already implemented as recommended (spec 14 waves); D3 **2^24 keys, wall-clock capped**, `W_SMALL_KEYSPACE` above it (replaces the 2^20 cap implemented in spec 13 Wave 5); D4 OS entropy by default, `--seed <n>` opt-in and labelled deterministic, `test`/properties keep a fixed seed and print it; D5 heuristic findings are never `BURNT`; D8 as recommended.

**Runner integrity note (2026-12-29):** fixtures `es08_*`, `es09_*` and `sc02_unused_aead_silences_an.oven` predated Step 8b's key-first argument order and failed early with `E_AMBIGUOUS_ARG_ORDER`, so the runner reported them `ok` although the bug remained. They were migrated with `scripts/codemod_step8b.py`. A row counts as fixed only if the fixture gets past parsing and checking for the right reason. Before closing a row, confirm that its output contains no unrelated error.

## J. Exit criteria (for the whole spec)

1. `python3 specs/16-soundness-remediation/tools/run_fixtures.py` exits 0 on a release build (all manifest rows `ok`).
2. No verdict in CLI output says `PROOFED`/`MEETS TARGET`/`VERIFIED` while any diagnostics of class 🔥 or `Unsupported` is present.
3. No substring/name-based decision remains in `proofoven-prover/src/estimator.rs`, the cryptanalysis detectors, or broken-primitive/criticality checks (enforced by a CI check + unit tests).
4. All probe inputs and attack re-execution inputs are randomised per run; a fixed `--seed` is opt-in for reproducibility.
5. The full examples/benchmarks corpus is re-baked; every verdict change is reviewed and recorded in this folder (an appendix listing old → new verdict per file).
6. Docs updated: guide 05 §5.2 (kinds vs notions), limitations box, and the estimator/attack chapters describe only what is implemented.

## J.1 Known issues at v0.5.1 (open, found in the v0.5.1 final checks)

All 62 manifest rows are `ok` at v0.5.1. The final checks found two problems outside the manifest:

- ✔ **KI-01 `HIGH` — false 🔥 BURNT on alpha-equivalent games (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`).** `alpha_rename_stmts` (`proofoven-prover/src/game_lower.rs`) numbers every binder, pure `Assign`s included, before `lower_canon_stmts_rec` inlines the pure assignments. Two equal programs with different numbers of inlined assignments therefore keep different binder names, for example an `effect_bind` variable `_v9` against `_v8`, and egg compares them as different symbols. Seen in `stdlib/frontier_advanced.oven` (`Red_FROST_Forking`: the two sides differ only in that name) and likely in correctness case A11. It is fail-closed (it can only reject a correct proof, never accept a wrong one), but the verdict is wrong. *Fix:* renumber binders (`sample`, `LetBind`, `effect_bind`) canonically in pre-order after inlining, keeping the `$t$…` type tag, with a regression test on that pair. Then re-check whether A11's and `Red_BSW07_Pairing`'s mismatches are real. A mismatch where the e-graph saturates without proving equivalence is also not a refutation, so whether it should be BURNT is worth reconsidering. **Fixed (branch `fix-ki01-ki02`):** `canonical_binder_pair` in `check_adjacent_games_equiv_with_params` renumbers generated binders of both sides to `_c<n>` in pre-order, keeping type tags, with names fresh against every identifier on both sides (`tests/ki01_binder_alpha_tests.rs`; the positive test fails without the fix). The FROST reduction in `frontier_advanced.oven` now verifies, and correctness case A10 goes from Burnt to Proofed (its old mismatch was confirmed to be names only). `Red_BSW07_Pairing` and A11 remain Burnt: they need the sample/effect swap rule, which the rewrite rules lack, so they are "not proved", not refuted. That is the open question above.
- **KI-02 `MED` — CI timing gate `gate6_performance_budgets` fails** (`verify_artifact_soundness_tests.rs`): `verify-artifact` on the stdlib directory takes about 2.6 s against a 1 s budget (7.9 s before `ba03a26`). Nearly all of the remainder is Stage 2 in `frontier_advanced.oven` and `frontier_modes.oven`, where one target exhausts `CA_EVAL_MAX_STEPS` (200,000) and is correctly reported INCONCLUSIVE. *Fix:* find which target exhausts the budget and why (a probe that cannot terminate on that target, or a step budget that is too high for `verify-artifact`). Do not just raise the gate's budget. **Partly fixed:** the attack-engine cost in `frontier_modes` came from the Caesar and Vigenère probes calling `complete_subtree_cover(m_leaves: Int, ...)` with `Bytes` (see KI-03); both probes now skip candidates whose declared parameter types cannot take a sequence, and that target is no longer inconclusive. **Still open:** `frontier_advanced.oven` spends about 1.1 s in Stage 3 (the prover) because egg saturates repeatedly on the unprovable `Red_BSW07_Pairing` swap, across orientations and assumption variants. **Measured (v0.5.2):** that cost is 10 egg equivalence queries of about 100 ms each, every one saturating without a proof. They are all distinct pairs (the reduction check compares the real and ideal endpoints in both orientations and across assumption variants), so memoising repeated queries saves nothing; it was tried and removed. **The swap rule alone is not enough:** an egg-only experiment with a guarded `effect_bind`/`sample` swap (both directions, `x ∉ fv(e)`, `y ∉ fv(D)`, `x ≠ y`) still did not prove `Red_BSW07_Pairing`. egg compares bound names literally, and its only allowance for renamed binders (`find_alpha_permuted_match`) is a permutation search capped at 4 binders, while BSW07 has 9 (9! = 362,880). **Design for the fix** (handed to spec 17's trusted-base and Lean metatheory waves, since it extends the trusted rewrite core):
  1. *Swap rule* `rw_effect_sample_swap`: `(effect_bind y e (sample x D b))` ↔ `(sample x D (effect_bind y e b))` when `x ≠ y`, `x ∉ fv(e)` and `y ∉ fv(D)`, with the egg guard, a `replay_trace` validator, the manifest entry, the `certcheck` and Lean-bridge rule tables, and the side-condition audit (`rewrite-side-condition-audit.md`).
  2. *Canonical form modulo independent-sample order:* float independent samples outward past effects that do not use them, then name binders by first use in the body (not declaration order) and order the floated samples by that name. Then the final comparison no longer depends on binder names or order.
  3. *Lean soundness:* `effect_bind` is an uninterpreted `.app` in `ProofOven.Kernel.CryptoExpr`, and `rw_sample_commute_sound` is a counting argument over finite uniform lists. The swap needs a model of adversary effects (at least a commutative probability monad with state threading, where a fresh sample commutes with any computation that does not read it) and a proof in `Metatheory/RewriteSoundness.lean`, registered in `AxiomAudit.lean`.
  This also turns `Red_BSW07_Pairing` and correctness case A11 from "not proved, shown as 🔥" into checked proofs, if their remaining differences are only sample order. `gate6` stays red until then; its budget is deliberately not raised.
- **KI-03 `MED` — `Bytes` arithmetic silently coerces to a big-endian integer.** `2 * Utf8("ABCDEFGH") - 1` evaluates to 9404789842854579855 without an error. This is the arithmetic counterpart of spec 14 CHK-07 (comparisons). Combined with call-time parameter types not being enforced at runtime (an `Int` parameter accepted `Bytes`), it turned a probe call into a 63-bit loop bound. *Fix:* apply the CHK-07 rule to arithmetic (`int(b)` required), and enforce declared parameter types at call time in both the tree-walker and the VM.

## K. What this spec does not cover

- Full semantic soundness of certificates (spec 15) beyond the specific false steps here.
- Completeness of cryptanalysis: the attack engine will still only know a finite set of attacks; the goal is that unknown attacks yield "no verified witness" and never a fabricated or heuristic `BURNT`.
- Verifying native primitive implementations against their specs (they are assumed; see spec 15 §10).
- Side-channel analysis; `constant_time` is metadata only and is removed or made honest (SC-05).
- Statistical/probabilistic soundness of `Pr[...]` beyond confidence reporting (spec 15 §3.5 owns small-instance semantics).
