# Key Freshness: Interprocedural One-Time-Key and Nonce Reuse Checking

> **Status:** Planned, 2026-12-29.
> **Scope:** the static `E_TYPE_NONCE_REUSE` pass (`proofoven-ir/src/typecheck.rs` §14, `check_nonce_freshness_decls` and below, ~L5931–6488).
> **Evidence in this folder:**
> - `fixtures/`: 7 missed-reuse repros (`kf01`–`kf07`) and 3 controls (`ctl01`–`ctl03`) that must stay clean.
> - `manifest.tsv` + `tools/run_fixtures.py`: same format and runner as spec 16. Run `python3 specs/18-key-freshness/tools/run_fixtures.py [oven]`. Today: **8 of 11 rows wrong**, all 3 controls pass.
>
> **Relation to other specs:** spec 16 AT-04 covers the *cryptanalysis* nonce-reuse detector (`proto_falsify.rs`, name heuristics). This spec covers only the *typechecker's* `<-$` freshness pass. The two share no code. Do not merge them.

---

## 1. Problem

The docs say `E_TYPE_NONCE_REUSE` catches two-time pads (`docs/reference/diagnostics.md:32`), and that OTP has a "single-use lint" (`specs/02-.../catalog.md:53`). In practice the pass is **intraprocedural and purely syntactic**. A value sampled with `<-$` is checked only when it appears, as a bare identifier, in one of these places:

- an operand of `xor` / `xor_bytes` in the same body, or
- the nonce/IV/randomness slot of a call that `select_nonce_arg_expr` recognises by callee name (`encrypt`, `sign`, `commit`, …) and argument position.

Any indirection drops the tracking. Each of these runs clean today (`oven check` → `✓ OK`, `oven attack` → `NO WITNESS`):

| ID | Pattern | Why it is missed |
|---|---|---|
| kf01 | `k <-$ Bytes(32)`; `OTP.encrypt(m1, k)`; `OTP.encrypt(m2, k)` (stdlib `std.classical.OTP`) | A 2-argument `encrypt` has no nonce slot (`select_nonce_arg_expr` needs ≥ 3 args) and the key slot is not a sink |
| kf02 | Same with a user `scheme MyPad is SymEnc` whose `encrypt` is `xor_bytes(m, k)` | Scheme method bodies are not summarised; the call site never sees the `xor` |
| kf03 | `fn mask(m, pad): xor_bytes(m, pad)` called twice with one `k` | Same as kf02 for plain functions |
| kf04 | `k2 = k`, then `xor_bytes(m1, k)` and `xor_bytes(m2, k2)` | `Stmt::Assign` calls `env.invalidate` on `k2`; there is no alias tracking |
| kf05 | `n2 = iv`, then `AES_GCM.encrypt(key, iv, …)` and `AES_GCM.encrypt(key, n2, …)` | Same aliasing hole, for nonces |
| kf06 | `[ xor_bytes(m, k) \| m in msgs ]` | Comprehensions (and lambdas) don't raise `loop_depth` |
| kf07 | Two-time pad through a helper `fn` inside a theorem's game | Static pass misses it (kf03). The prover fails closed (`E_PROVER_REWRITE_FAIL`), but Stage 5 still prints `Provable: ∞ (IT) b` |

## 2. Design constraint: keys are not nonces

The naive fix is to make every `key` argument a freshness sink. That would flag the most common correct pattern in the stdlib (`ctl01`):

```oven
key <-$ Bits(128)
c1 = AES_GCM.encrypt(key, iv1, "aad", m1)   // fine
c2 = AES_GCM.encrypt(key, iv2, "aad", m2)   // fine: fresh nonces
```

So the fix has to know **each parameter's usage policy**, and learn it from what the callee does with the value, not from its name.

### Usage policies

| Policy | Meaning | Reuse across two sinks |
|---|---|---|
| `Reusable` | long-term key (AES/ChaCha/HMAC key, signing key) | allowed |
| `OneTimeMask` | value masks data directly (`xor`, `xor_bytes`, additive mask mod n): OTP pads, one-time Poly1305/Wegman–Carter keys | error, unless the second use is the inverse applied to the ciphertext the first use produced (decrypt) |
| `UniqueNonce` | nonce/IV/signing randomness/commitment blinding | error |

Default for unknown parameters is `Reusable`. Missing an annotation can only cause a miss we have today, never a new false positive.

## 3. Plan

### Phase 0: Fixtures and gate (done; in this folder)
- `fixtures/`, `manifest.tsv`, and `tools/run_fixtures.py` (a copy of the spec 16 runner).
- **Acceptance:** the runner reproduces 8/11 today; all rows `ok` once the spec is done.

### Phase 1: Refactor the pass around a "freshness value" model (no behaviour change)
- Lift the §14 code out of `typecheck.rs` into `proofoven-ir/src/freshness.rs` (the file is >12k lines; this pass is self-contained). Keep the `check_nonce_freshness_decls` entry point.
- Replace `NonceSampleInfo` keyed by variable name with a **sample ID** (`SampleId`, one per `<-$` site) plus a `var -> SampleId` binding map. That is what makes aliasing (Phase 2) and summaries (Phase 3) possible.
- Keep the existing uses (`sink_uses`, `otp_plaintexts`, `otp_ciphertexts`), the loop-depth check, and the Even-Mansour / decrypt exemptions as they are.
- **Acceptance:** `cargo test -p proofoven-ir static_safety_affine_nonce_freshness` and the whole `proofoven-ir` suite pass unchanged; the correctness suite stays 69/69.

### Phase 2: Aliasing, comprehensions, lambdas (kf04, kf05, kf06)
- `x = y`, where `y` is bound to a sample, binds `x` to the same `SampleId` instead of invalidating it. Also handle tuple patterns `(a, b) = (k, m)` and `if`-expression results that are bound to a sample on both branches.
- Slices: treat `k[a..b]` as a **sub-range** of the sample. Two uses conflict only if their ranges overlap. Use constant-folded ranges when the bounds are literals or `secparam`-affine expressions. Otherwise treat it as the whole sample, so an unknown overlap is flagged. Keep `ctl03` (disjoint halves) clean.
- Comprehensions `[e | x in xs]`, `map`/`fold` lambdas, and closures that capture a sample: check the body at `loop_depth + 1`, as `for` does today.
- **Acceptance:** kf04–kf06 rows `ok`; ctl03 `ok`.

### Phase 3: Per-parameter function and scheme-method summaries (kf01, kf02, kf03)
- Before checking call sites, compute a `FnFreshnessSummary` for every `fn`, scheme method, `impl` method, and the self-hosted stdlib bodies (`proofoven-eval/stdlib/*.oven`, which are already parsed for `std.classical.OTP`). For each parameter, record:
  - `OneTimeMask` if the parameter (or an alias or slice of it) reaches an `xor`/`xor_bytes` mask position or an additive mask;
  - `UniqueNonce` if it reaches a known nonce sink (today's `select_nonce_arg_expr` table) or a callee parameter whose summary is `UniqueNonce`;
  - `Reusable` otherwise.
  - Also record which parameter is the **data** input and whether the method has an inverse role (`decrypt` per `schemes.rs` role inference / `@inverse`). The decrypt exemption needs this.
- Compute summaries as a fixpoint over the call graph. Recursion and mutual recursion iterate to a fixpoint on the 3-point lattice; it is finite and monotone.
- At call sites, treat a sample passed into a `OneTimeMask` parameter exactly like a direct `xor` with the call's data argument as "the masked value". Treat a `UniqueNonce` parameter like today's nonce slot. Name the sink in the diagnostic with its chain, e.g. `'MyPad.encrypt' → xor_bytes at line 8`.
- Decrypt exemption across calls: the result of an encrypt-role call is recorded in `otp_ciphertexts`. A decrypt-role call whose data argument is that ciphertext, with the same pad, is allowed (`ctl02`).
- Explicit override: add `"pad"` to `ALLOWED_ROLE_KEYS` (`attrs.rs`), so `@roles(pad = "k")` forces `OneTimeMask` and `@roles(key = "k")` forces `Reusable` when inference is wrong. Map `CapTag::StreamOtp` on stdlib primitives to `OneTimeMask` on their key parameter.
- **Acceptance:** kf01–kf03 rows `ok`; ctl01 and ctl02 stay `ok`; every `examples/*.oven` and the `tests/phase*` corpus gives the same `check` result as before (diff the outputs in CI).

### Phase 4: Protocol-level flows
- Treat `A -> B: ct` and `Recv` as the same value for the decrypt exemption. Today `Recv` invalidates its binding, so the exemption works only while sender and receiver share the name (`a01_otp_perfect_it.oven` uses `ct` on both sides). Add a fixture where the receiver renames it (`recv c_in`) and check it stays clean.
- Check the protocol-level `pad <-$` against uses in all party blocks. Two different parties each using the pad once is still one encrypt + one decrypt.
- Carry state across `ManualRound`, mirroring AT-04's fix on the cryptanalysis side.
- **Acceptance:** a01 and a03 in the correctness suite remain clean; new protocol fixtures (renamed recv, two senders sharing a pad) behave as specified.

### Phase 5: Intentional many-time pads and verdict wiring
- Add an allow tag `two_time_pad` (in `ALLOWED_ALLOW_TAGS`) for teaching and attack demos. `@allow(two_time_pad)` downgrades the error to `W_TYPE_KEY_REUSE_ALLOWED` so the program still runs and `oven attack` can target it. The theorem verdict must not change: a theorem whose game contains suppressed reuse can never be `PROOFED`/`BAKED` with a loss of 0.
- Keep the `E_TYPE_NONCE_REUSE` code (it is referenced in docs, tests, and `roast --break-on nonce_reuse`). Change the message prefix from "affine nonce freshness violation" to "one-time key/nonce reused" and the repair text to say which policy was violated.
- kf07 side bug: when any hop of a theorem fails (`E_PROVER_REWRITE_FAIL`), Stage 5 must not print `Provable: ∞ (IT) b`. Report it as spec 16 ES-xx (fail-open bound, RC-2) rather than fixing it here. This spec only adds the manifest row as a guard.
- **Acceptance:** kf07 rows `ok` (static error, plus no ∞ bound after the ES fix lands); an `@allow(two_time_pad)` fixture checks with a warning and bakes no better than `🔥 BURNT`/`◔ UNDERBAKED`.

### Phase 6 (optional): Executed witness
- Under `oven attack`, for a function or game flagged by this pass, run it on two random messages through `proofoven-eval` and check `c1 xor c2 == m1 xor m2` (for an additive mask, `c1 - c2 == m1 - m2`). Emit a re-executed `BRK-TWO-TIME-PAD` witness. This follows spec 16 AT-08: `🔥 BURNT` from the attacker requires an executed witness. Use random inputs, not constants (AT-05).

### Phase 7: Docs and tests
- `docs/reference/diagnostics.md`: update the `E_TYPE_NONCE_REUSE` row (helper calls, scheme methods, aliases, comprehensions, `@roles(pad=…)`, `@allow(two_time_pad)`); add `W_TYPE_KEY_REUSE_ALLOWED`.
- `docs/stdlib/symmetric-encryption.md` OTP section: the "ProofOven Detection" row currently credits `oven attack --pillar proto` (`E_NONCE_REUSE`). It should name the static `E_TYPE_NONCE_REUSE` check and the Phase 6 witness.
- `docs/guide/05-proofs-and-baking.md` current-limitations box: delete the item once fixed.
- Add unit tests in `proofoven-ir/tests/ir_tests.rs` next to `static_safety_affine_nonce_freshness`, one per fixture, plus summary-lattice tests (recursion, a wrapper over a wrapper, a parameter used both as a mask and as a reusable key → `OneTimeMask` wins).
- Run the manifest runner in the same CI job as spec 16's.

## 4. Non-goals

- **Single-call key-space failures** such as Caesar over `Z_26[*]` (one shift for the whole vector) or Vigenère with `|k| < |m|`. These are not cross-call reuse. Within one call the key is masked against positions of a single value, and that is a key-length/entropy mismatch (`|K| < |M|`). They belong to BRK-19/BRK-20 and to a Shannon key-length adequacy check. They could be a later spec using the `PerfectSecrecy + KeyShorterThanMsg` rule already in `resolve.rs:1073`.
- Full value-flow analysis through heap structures (maps, struct fields mutated in loops). Fields of a struct literal containing a sample may be tracked as aliases in Phase 2. Everything else defaults to "not tracked", which is today's behaviour.
- Replacing name-based *nonce slot* detection for stdlib calls (`select_nonce_arg_expr`). Phase 3 makes user code independent of it. Moving stdlib calls to typed role metadata from `stdlib_api.rs` is a natural follow-up.

## 5. Risks

| Risk | Mitigation |
|---|---|
| False positives on legitimate patterns (Even-Mansour whitening, Schnorr `r` used in `g^r` and `r + c*sk`, CTR keystream blocks from one key) | Only `xor`/additive-mask flows count as `OneTimeMask`. Exponent and PRF-input positions are `Reusable`. Corpus-diff gate in Phase 3 |
| Encrypting the same plaintext twice with the same pad (today: allowed, since `prev_pt == other_repr`) | Keep allowing it: identical ciphertexts reveal nothing beyond equality, which is already known |
| Summary blow-up on the large stdlib | Summaries are per parameter on a 3-point lattice. Compute once per compilation unit and cache with the stdlib parse |
| Slice-range folding is unsound when bounds are symbolic | When overlap is unknown, treat it as overlapping (flag). Only provably disjoint ranges are exempt |

## 6. Order and size

Phase 1 → 2 → 3 is the critical path (≈ 1 + 1 + 2–3 days). Phases 4 and 5 can then run in parallel. Phase 6 is optional. Phase 7 closes the work.
