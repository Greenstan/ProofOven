# Gate G-A External Audit Triage — Claude Opus 5.5

- **Source Report:** `specs/17-verified-reliability/auditor/Claude_Opus_5_5_Findings_G-A.md` (56 findings)
- **Baseline Verified Against:** `compiler/target/release/oven` (`oven 0.5.1`, commit `65f8ea3`, `--format plain`, plus live Lean 4.16.0 via `--certify-both` / `--certify-lean` on V3/CLI criticals)
- **Deduplication Baselines:** `specs/17-verified-reliability/reports/gate-G-A.md` §4 and `specs/17-verified-reliability/exploration/severity_calibration.md` (all 311 unique Phase A findings `S17-A-*`, `DEEP-*`, `R2-*`, `R3-*`, `R4-*`, `R5-*`)
- **Severity Rubric:** `specs/17-verified-reliability/orchestrator_prompt.md` §6 (`CRITICAL`: directly changes a security verdict/certificate including false `🔥 BURNT`/`MEETS TARGET`/`✓ ACCEPTED`, unsound Lean theorem, or broken crypto primitive; `HIGH`: misleading output, broken documented feature, live DoS/crash; `MED`: wrong but contained; `LOW`: cosmetic/hygiene)

---

## 1. Summary Counts

| Disposition | Total | Calibrated Sev (`C / H / M / L`) | CORE (`C / H / M / L`) | PERIPHERAL (`C / H / M / L`) |
|---|---:|---|---|---|
| **`CONFIRMED-NEW`** | **32** | `17 / 4 / 9 / 2` | **32** (`17 / 4 / 9 / 2`) | **0** (`0 / 0 / 0 / 0`) |
| **`CONFIRMED-BROADER`** | **16** | `11 / 2 / 2 / 1` | **15** (`11 / 2 / 2 / 0`) | **1** (`0 / 0 / 0 / 1`) |
| **`DUPLICATE`** | **8** | `3 / 2 / 2 / 1` | **6** (`3 / 1 / 1 / 1`) | **2** (`0 / 1 / 1 / 0`) |
| **`NOT-REPRODUCIBLE`** | **0** | `0 / 0 / 0 / 0` | **0** (`0 / 0 / 0 / 0`) | **0** (`0 / 0 / 0 / 0`) |
| **TOTAL** | **56** | **`31 / 8 / 13 / 4`** | **53** (`31 / 7 / 12 / 3`) | **3** (`0 / 1 / 1 / 1`) |

- **Empirical reproduction rate:** **56 / 56 (100%)** independently reproduced against `compiler/target/release/oven --format plain` (and live Lean 4 where applicable).
- **Net new Core findings added to Phase B/D register:** **47 Core items** (`32 CONFIRMED-NEW` + `15 CONFIRMED-BROADER`), including **28 Core `CRITICAL`s** (`17 CONFIRMED-NEW` + `11 CONFIRMED-BROADER`).
- **Severity recalibrations:** **20 upgrades, 0 downgrades** (primarily because the auditor reserved `CRITICAL` for false favorable verdicts only, whereas §6 also classifies false `🔥 BURNT`, false `✓ MEETS TARGET` rounding/union-bound/override flips, and false `✓ ACCEPTED` certificate bindings as `CRITICAL`).

---

## 2. Master 56-Row Triage Table

| External ID | Reported Sev | Calibrated Sev | Scope (CORE W# / PERIPHERAL) | Disposition | Phase A Overlap ID(s) | Reproduction Evidence (exact exit code / key output line) |
|---|---|---|---|---|---|---|
| `AUD-PRV-1` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-NEW` | — | `bake --no-lean`: `rc=0`, `[◌ PROOFED] list_eq_set claimed=0 summed=0 (bound valid)` & `float_eq_str` (`verified 2 certificate(s)`) |
| `AUD-PRV-2` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-NEW` | — | `bake --certify-both`: `rc=0`, `[✓ BAKED] elgamal_cpa claimed=Adv(DDH(G)) summed=Adv(DDH)`, `Dual-Certified (Rust + Lean 4)` |
| `AUD-PRV-3` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-NEW` | — | `bake --certify-both --target-bits 0`: `rc=0`, `[✓ BAKED] prf_mac_euf_cma claimed=Adv(PRF(F)) + q_V / 2^128 + negl(lambda) summed=Adv(PRF(F)) + q / 2^20 + q_V / 2^128 (bound valid)`, `Dual-Certified` |
| `AUD-PRV-4` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-NEW` | — | `bake --no-lean --target-bits 0`: `rc=0`, `[◌ PROOFED] paren_lemma claimed=Adv(DDH(G)) + q * delta^2 / 2^lambda summed=Adv(DDH(G)) + q * delta^2 / 2^lambda (bound valid)` |
| `AUD-PRV-5` | CRITICAL | CRITICAL | CORE W1 | `DUPLICATE` | `DEEP-KRN-06`, `R2-LEAN-10` | `bake --no-lean`: `rc=0` `[✓ BAKED]`; `verify-cert --rust --source`: `rc=0`, `[✓ ACCEPTED] (✓ recompiled CoreV3 digest matched)` |
| `AUD-PRV-6` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-BROADER` | `R3-BRG-01` | `bake --certify-both` (A then B): `rc=0` `[✓ BAKED]` `Dual-Certified` with `[W_SCHEME_UNUSED_PARAM]`; swapped B then A: `rc=3` `[◔ UNDERBAKED]` `found ConstTag(1)` |
| `AUD-CLI-1` | CRITICAL | CRITICAL | CORE W2 | `CONFIRMED-BROADER` | `R3-BRG-10` | Direct V1 alone: `rc=5` `[🔥 BURNT]` `[E_CERT_REDUCTION_ENDPOINT_INVALID]`; with unrelated V3 MAC (`--no-lean` & `--certify-lean`): `rc=0` `[◌ PROOFED] elgamal_ind_cpa` |
| `AUD-EST-4` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `bake --certify-both`: `rc=0` `[✓ BAKED]` `Dual-Certified`, `Proved: ... + 16 / 2^40`, `Provable: 252.0 b · Target: 124.0 b` |
| `AUD-THR-1` | HIGH | CRITICAL | CORE W6 | `CONFIRMED-NEW` | — | `bake --no-lean`: `rc=0` `[✓ BAKED]`, `✓ MEETS TARGET · Regime: Computational`; `verify-cert --rust --source`: `rc=0` `[✓ ACCEPTED]` |
| `AUD-CA-2` | HIGH | CRITICAL | CORE W3 | `CONFIRMED-BROADER` | `R5-VRD-02` | `attack`: `rc=0` `[NO WITNESS]`; `bake --no-lean`: `rc=0` `[◐ PAR-BAKED]`, `Provable: 128.0 b · Target: 128.0 b` on 16-bit hash |
| `AUD-EVAL-6` | HIGH | CRITICAL | CORE W7 | `CONFIRMED-BROADER` | `DEEP-EVAL-14` | `bake --no-lean`: `rc=5` `[🔥 BURNT]`, `[E_SCHEME_ROUNDTRIP_FAILED] ... ✓ VERIFIED (re-executed): expected Byte/Int, got Bytes` |
| `AUD-CA-3` | MED | MED | CORE W4 | `CONFIRMED-NEW` | — | `check`: `rc=0` (`0 error(s), 0 warning(s)`); `attack`: `rc=0` `[NO WITNESS]`; `bake --target-bits 0`: `rc=0` `[◐ PAR-BAKED]` for 8-bit GCM nonce |
| `AUD-DOC-2` | MED | CRITICAL | CORE W2 | `DUPLICATE` | `R2-UX-04`, `R2-UX-10` | `bake examples/15_scheme_security_notions.oven`: `rc=0` `[○ NO CLAIMS]`; `bake examples/17_perfect_secrecy.oven`: `rc=5` `[🔥 BURNT]` `[E_PROVER_PERF_NONZERO_BOUND]` |
| `AUD-PRV-7` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-BROADER` | `DEEP-KRN-12` | `bake --no-lean`: `rc=0`, `6 theorem(s)/lemma(s) → ◌ PROOFED` (`uniform(0..2)===uniform(0..1000)`, `Z(5)===Z(7)`, `bernoulli`, `cbd`, `discrete_gauss`, empty `uniform(5..2)`) |
| `AUD-PRV-8` | HIGH | CRITICAL | CORE W1 | `CONFIRMED-NEW` | — | Looser `q_V/2^64`: `rc=5` `[🔥 BURNT]` `[E_LEAN_BOUND_MISMATCH]`; tighter lemma `q_V/2^256`: `rc=5` `[🔥 BURNT] bad_event loss 'q_V / 2^128' is below justification lemma 'guess_bound' bound 'q_V / 2^256'` |
| `AUD-CA-4` | HIGH | CRITICAL | CORE W4 | `CONFIRMED-NEW` | — | `bake --no-lean --target-bits 0` (`bound: 0.3333334`, `loss: 1/3`): `rc=5` `[🔥 BURNT]` `[RED-FINITE-TVD] ✓ VERIFIED (re-executed) ... claimed bound 333333/1000000` |
| `AUD-EVAL-8` | HIGH | HIGH | CORE W7 | `CONFIRMED-NEW` | — | `eval`: `1 in 0..3` → `false` (`rc=0`), `"start" in 0..3` → `true` (`rc=0`), `len(0..1000)` → `3` (`rc=0`), `\|Z_26\|` → `1` (`rc=0`) |
| `AUD-IR-1` | MED | MED | CORE W6 | `CONFIRMED-NEW` | — | `MyAES is KEM_IND_CPA` (`BlockCipher`): `check` `rc=0` (`0 error(s), 0 warning(s)`); `bake --target-bits 0` `rc=0` `[◐ PAR-BAKED]` |
| `AUD-TEST-1` | MED | HIGH | CORE W2 | `CONFIRMED-BROADER` | `R5-VRD-05` | `test` (`assert(Pr[coin()==1] < 0.5); assert(1 == 2)`): `rc=0`, `[⚠ 1 INCONCLUSIVE (0 passed)]`, `Failed: 0` |
| `AUD-ROB-1` | MED | HIGH | CORE W2 | `CONFIRMED-NEW` | — | `--manifest` (`max_steps=500000`, `falsify_budget_secs=2`): `test` `rc=1` `✗ FAIL E_SCHEME_ROUNDTRIP_FAILED`; `bake` hangs past 8 s timeout |
| `AUD-SIM-1` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-BROADER` | `DEEP-KRN-03`, `R2-LEAN-04` | `sim_ct <-$ Z(2)` / `Bool` / `Bits(1)`: `bake --certify-both` `rc=0` `[✓ BAKED]` `Dual-Certified (Rust + Lean 4)`, `TVD=0`, `axioms: [Quot.sound, propext]` |
| `AUD-SIM-2` | CRITICAL | CRITICAL | CORE W1 | `CONFIRMED-BROADER` | `DEEP-KRN-03`, `R2-LEAN-04` | `output Recv(0)`, `deliver(Sender, Recv(msg))`, deleted `leak(msg_len)`: all 3 `bake --no-lean` `rc=0` `[✓ BAKED]` |
| `AUD-EST-5` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-BROADER` | `R5-PRV-01` | `q_V = -16`, target 126: `bake --certify-both` `rc=0` `[✓ BAKED]` `Dual-Certified`, `Proved: ... + 16 / 2^128`, `Provable: 128.0 b`; `Q_V = 1099511627776`: `rc=0`, `Proved: +16/2^128`, `Provable: 88.0 b` |
| `AUD-EST-6` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `secparam lambda = 20 + 20`: `rc=0` `[◌ PROOFED] Provable: 128.0 b`; undeclared `lambda` at target 256: `rc=0` `[◌ PROOFED] Provable: 256.0 b` |
| `AUD-EST-7` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | Module A (`lambda=128`) + Module B (`lambda=40`): `bake --no-lean` `rc=0` `[◌ PROOFED]` `ta` & `tb` both `Provable: 128.0 b` |
| `AUD-EST-8` | HIGH | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `estimate` on XOR `scheme AES128` + constant `fn SHA256`: `rc=0`, `PRP(AES128) Grover/KeySearch(AES-128) 128.0 ✓ OK`, `CRHF(SHA256) CollisionSearch(128-bit) 128.0 ✓ OK` (no `fn` shadow warning) |
| `AUD-SYN-2` | MED | MED | CORE W6 | `CONFIRMED-NEW` | — | Bidi U+202E/U+2066/U+2069 in `/* */`: `check` `rc=0` (`0 error(s), 0 warning(s)`); `eval 'is_admin("guest")'` `rc=0` `true` |
| `AUD-THR-2` | LOW | MED | CORE W6 | `CONFIRMED-NEW` | — | `shamir_2of3_sim_v3.oven` with `1-of-2`: `bake --no-lean` `rc=0` `[✓ BAKED]`, `Proved: Shamir2of3 realizes F_SecretShare (passive 1-of-3, ...)` |
| `AUD-EST-9` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `bound: q_H^2 / 2^lambda`, `profile: q_H = 2^20, q = 1`: `bake --no-lean` `rc=0` `[◌ PROOFED]`, `Provable: 128.0 b · Target: 128.0 b` |
| `AUD-EST-10` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `bound: q_H * delta` (`q_H=2^20, delta=2^-40`): `bake --no-lean` `rc=0` `[◌ PROOFED]` despite `UnknownTerm(unmodeled) 0.0 ⚠ WEAK`; `estimate` `rc=4` `[⚠ BURNT (WEAK)]` |
| `AUD-EST-11` | MED | MED | CORE W3 | `CONFIRMED-NEW` | — | `MLWE(q=3329, k=1, n=256, eta=2)`: `check` `rc=0` (`0 error(s)`); `estimate` `rc=3`, `MLWE(3329,1,256,2) Unverified(invalid-lattice-params)` |
| `AUD-TEST-2` | MED | MED | CORE W7 | `CONFIRMED-NEW` | — | `test --seed os` printed `0x71e6f892412f671f` (`left: 882334698`); replay `--seed 0x71e6f892412f671f` gave `left: 171381803` |
| `AUD-EST-12` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `assuming RSA(RSA512, 65537)`: `bake --no-lean` `rc=0` `[◐ PAR-BAKED]`, `GNFS(65537) 474.6 / 0.0 ✓ OK`, `Provable: 474.6 b` |
| `AUD-EST-13` | CRITICAL | CRITICAL | CORE W3 | `CONFIRMED-BROADER` | `DEEP-KRN-08`, `DEEP-LAT-13`, `R4-IR-03` | `params: G = MyGroup` & `Z_p_star(512)` → `rc=0` `PollardRho/GGM(256-bit) 128.0 ✓ OK`; `params: N = 512` & bare `Factoring(N)` → `rc=0` `GNFS(assumed N=3072) 132.0 conditional` |
| `AUD-SLV-1` | LOW | LOW | CORE W4 | `CONFIRMED-NEW` | — | `grep` across `compiler/crates`: only 2 non-test references outside `uf_lia.rs` (both `pub use` re-exports in `proofoven-solver/src/lib.rs:76-78`) |
| `AUD-CA-5` | MED | CRITICAL | CORE W4 | `DUPLICATE` | `DEEP-AUX-05`, `R5-VRD-02` | `attack` on `Id` (`encrypt = return m`): `rc=0`, `[NO WITNESS]` |
| `AUD-PRV-9` | LOW | MED | CORE W1 | `CONFIRMED-NEW` | — | `bound: 2^1000000`, `1 / 0`, `0 / 0` with `loss: 1`: all `rc=5` `[🔥 BURNT]` `[E_REDUCTION_FALSIFIED] constant advantage loss 1 exceeds claimed constant 0` |
| `AUD-TYP-1` | MED | MED | CORE W6 | `CONFIRMED-BROADER` | `DEEP-SYN-02` | `-> Byte[16]` returning 4 bytes, `-> Nat` returning `-8`, `-> Int[*]` returning `[1,"a",true]`: `check` `rc=0` (`0 error(s), 0 warning(s)`) |
| `AUD-MUT-1` | MED | MED | PERIPHERAL | `DUPLICATE` | `R4-PRV-09` | `mutate --source` on `pad`→`mask` OTP copy: `rc=0`, `[✓ 3/3 (100.0%)]` (silently shrank from 4/4) |
| `AUD-DIFF-1` | MED | HIGH | PERIPHERAL | `DUPLICATE` | `R4-UI-01` | `diff` OTP vs pad-removed (`ct = msg`): `rc=0`, `[IDENTICAL]` despite different digests (`a40a32281bd4c5a2` vs `cf7e8c372b48e3f7`) |
| `AUD-CRT-1` | HIGH | CRITICAL | CORE W1 | `CONFIRMED-BROADER` | `DEEP-KRN-14`, `R3-BRG-03` | `level L2` MAC with `by admit("todo")`: `bake` `rc=0` `[◐ PAR-BAKED]`, yet `verify-cert --rust --source` `rc=0` `[✓ ACCEPTED]` |
| `AUD-EST-1` | HIGH | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `estimate` on 4 × 128-bit sum: `rc=0`, `Provable: 128.0 b · Target: 128.0 b` (`✓ OK`; true union bound is `126.0 b`) |
| `AUD-CA-1` | HIGH | HIGH | CORE W4 | `CONFIRMED-BROADER` | `DEEP-AUX-01` | `G0 = uniform Bool` vs `G1 = true` (`TVD = 1/2`), `bound: 1/8`: `bake --target-bits 0` `rc=0` `[◐ PAR-BAKED]` (games never evaluated) |
| `AUD-EVAL-1` | HIGH | CRITICAL | CORE W7 | `CONFIRMED-BROADER` | `DEEP-EVAL-04` | `--seed 9 test`: `Pr[coin()==1] < Pr[coin()==1]` `✓ PASS`, `Pr[coin()==1] != 0.5` `✓ PASS`, `Pr[coin()==1] == 0.5` `✗ FAIL` (`95% CI [0.475049, 0.53690...]`) |
| `AUD-STD-1` | HIGH | HIGH | CORE W7 | `CONFIRMED-NEW` | — | `roast` `ntt([0,1,0,...])`: `rc=0`, `first8 [1, 939, 2865, 403, 2240, 2761, 2617, 561]` (cyclic DFT, not FIPS 203 `[0,1,0,1,0,1,0,1]`) |
| `AUD-EST-2` | MED | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `estimate` on `1.03 * Adv(PRF(AES128))` (`127.957 b`): `rc=0`, `Provable: 128.0 b · Target: 128.0 b`, while row prints `⚠ WEAK` |
| `AUD-EST-3` | MED | CRITICAL | CORE W3 | `CONFIRMED-NEW` | — | `DDH(P384)` w/ `DDH(P256)=P-192` override: `rc=4` `96.0 b ⚠ WEAK`; bare `DDH` w/ `DDH(P384)` override: `rc=0` `192.0 b ✓ OK` |
| `AUD-EVAL-2` | MED | MED | CORE W7 | `CONFIRMED-NEW` | — | `test` `tvd(s1, s2) < 0.001` on identical fair coins: `rc=1` `✗ FAIL` (`left: 0.015500 (95% CI [0.001000, 0.04550...`) |
| `AUD-EVAL-3` | MED | MED | CORE W7 | `DUPLICATE` | `DEEP-EVAL-18` | `eval -- "(1 << 127) - 1"`: `rc=0`, `-170141183460469231731687303715884105729` |
| `AUD-EVAL-4` | MED | MED | CORE W7 | `CONFIRMED-BROADER` | `DEEP-EVAL-19` | `roast`: `rc=0`, `F256: GF(2^8)(0x00) mix: GF(2^8)(0x05) nonmonic: GF(2^8)(0x01)` |
| `AUD-SYN-1` | MED | MED | CORE W6 | `CONFIRMED-NEW` | — | Duplicate/missing/extra struct literal fields: `check` `rc=0` (`0 error(s), 0 warning(s)`); `roast` `rc=0` |
| `AUD-VRD-1` | MED | HIGH | CORE W2 | `DUPLICATE` | `R5-VRD-04`, `R2-UX-11` | `bake --no-lean`: `rc=3`, `[W_UNCLAIMED_ATTACK_FOUND] (warning · ✓ BAKED) ... advantage 1.00`, paired with `Status : NO ATTACK FOUND WITHIN MODEL` |
| `AUD-EVAL-5` | LOW | LOW | CORE W7 | `DUPLICATE` | `DEEP-EVAL-14` | `eval -- 'hex"ff" & hex"0f0f"'`: `rc=0`, `0x000f` |
| `AUD-CLI-2` | MED | HIGH | CORE W2 | `CONFIRMED-NEW` | — | `a ^ k`: `check` `rc=1` `[E_SYN_AMBIGUOUS_XOR]`; `eval` `rc=0` `0xe1`; `attack` `rc=0` `[NO WITNESS]` |
| `AUD-EVAL-7` | LOW | LOW | CORE W7 | `CONFIRMED-NEW` | — | `roast` undeclared `Z_q`: `rc=0`, `max: 7096954620288320855778661900117256517105650485294135233099947247832584474641` (Ristretto255 order) |
| `AUD-DOC-1` | LOW | LOW | PERIPHERAL | `CONFIRMED-BROADER` | `R2-UX-10` | `GF(2^128)` `rc=1` (`1 <= n <= 64`); `gf_mul` 3-arg `rc=1` (`expects 2`); `DES.encrypt(pt, k)` gives classic vector `0x85e813540f0ab405` (doc order reversed); `AES_CBC_NoMAC` pads 3 bytes to `16` |

---

## 3. Concise Notes

### 3.1 `CONFIRMED-NEW` Findings (32 — all `CORE`)

- **Wave W1 — Trust Base, Prover & Bound Algebra (6: 5C, 1M):**
  - `AUD-PRV-1` (`CRITICAL`): `compiler/crates/proofoven-prover/src/game_lower.rs:931-939, 989-991` maps `List`/`Tuple`/`Set` to one `CanonExpr::Tuple` and `Float`/`Str` to `CanonExpr::Str`, letting `by egg` prove distinguishable games (`[x, 1]` vs `{x, 1}`, `(x, 1.5)` vs `(x, "1.5")`) `===` (`◌ PROOFED`, `rc=0`).
  - `AUD-PRV-2` (`CRITICAL`): `prover.rs:7384-7397` (`assump_matches`) and `bound_algebra.rs:862-876` (`AdvKey::matches_claim`) treat omitted parameters as a wildcard (and fold argument case), letting a reduction `for DDH(H)` discharge `assuming DDH(G)` via `by reduce DDH` (`✓ BAKED`, dual-certified in live Lean 4!).
  - `AUD-PRV-3` (`CRITICAL`): `bound_algebra.rs:1609-1612` (`check_le`) lets claimed `negl(lambda)` absorb fixed-denominator terms like `q / 2^20`, yielding `✓ BAKED` dual-certified in live Lean 4 (under `--target-bits 0`) while the certified V3 statement drops `q / 2^20`.
  - `AUD-PRV-4` (`CRITICAL`): `bound_algebra.rs:2245-2263` drops parentheses around single-term product bases, normalizing `(q * delta)^2` to `q * delta^2` and accepting a bound too small by factor `q` (`◌ PROOFED`, `rc=0`).
  - `AUD-PRV-8` (`CRITICAL`, recalibrated from `HIGH`): `bound_algebra.rs:1508` (`check_le`) requires identical term shapes, falsely burning valid looser bounds (`q_V / 2^64` ≥ `q_V / 2^128` → `🔥 BURNT`, `rc=5`) and burning tighter `bad_event` justification lemmas (`q_V / 2^256`) with a mathematically false diagnostic message.
  - `AUD-PRV-9` (`MED`, recalibrated from `LOW`): `bound_algebra.rs:1233-1285` silently coerces overflowing/undefined bound constants (`2^1000000`, `1/0`, `0/0`) to `0`, falsely burning `bound: 2^1000000` (`loss: 1`) and failing to parse-reject division by zero.

- **Wave W2 — Verdicts & Bake CLI (2: 2H):**
  - `AUD-ROB-1` (`HIGH`, recalibrated from `MED`): Default `max_steps = 0` (unlimited) has no CLI flag; `bake` ignores both `[exec] max_steps` and `[security] falsify_budget_secs` and hangs indefinitely on non-terminating scheme methods, while `test` reports step-budget exhaustion as a definite `✗ FAIL E_SCHEME_ROUNDTRIP_FAILED`.
  - `AUD-CLI-2` (`HIGH`, recalibrated from `MED`): `cmd_eval` (`roast.rs:342`) and `cmd_attack` (`bake.rs:6637`) skip the pre-heat static gate, evaluating `a ^ k` as exponentiation (`rc=0`) and returning `NO WITNESS` (`rc=0`) on `✗ RAW` files.

- **Wave W3 — Estimator Parameter Environment & Cost Aggregation (11: 10C, 1M):**
  - `AUD-EST-1` (`CRITICAL`, recalibrated from `HIGH`): `estimator.rs:976-1106` combines distinct advantage terms via `min` instead of union-bound summation (`-log2(Σ 2^{-b_i})`), rating 4 × 128-bit terms as `128.0 b ✓ OK` instead of `126.0 b ⚠ WEAK`.
  - `AUD-EST-2` (`CRITICAL`, recalibrated from `MED`): `estimate.rs:75-77, 1005-1007` compares 1-decimal-rounded `overall_provable_bits` against the target, awarding `MeetsTarget` (`rc=0`) to `1.03 * Adv(PRF(AES128))` (`127.957 b`) even as the component row prints `⚠ WEAK`.
  - `AUD-EST-3` (`CRITICAL`, recalibrated from `MED`): `estimator.rs:1852-1864` falls back to matching `estimators:` overrides by base family name, applying a `DDH(P256)` override to `DDH(P384)` (`96 b ⚠ WEAK`) and letting a `DDH(P384)` override bypass ES-06 on bare `assuming DDH` (`192 b ✓ OK`).
  - `AUD-EST-4` (`CRITICAL`): `estimator.rs:179-181` lets `refine profile: lambda = 256` override `secparam lambda = 40`, yielding `✓ BAKED` (dual-certified in Lean 4) with `Provable: 252.0 b` on a 40-bit MAC whose own certified statement prints `+ 16 / 2^40` (36 b).
  - `AUD-EST-6` (`CRITICAL`): `estimator.rs:922` (`profile.lambda.unwrap_or(target_bits)`) defaults unresolvable `lambda` expressions (`20 + 20`, `40 + 0`, `kappa`) or undeclared `lambda` to `target_bits` (`128 b` / `256 b`, `◌ PROOFED`, `rc=0`) — incomplete Spec 16 ES-07 fix.
  - `AUD-EST-7` (`CRITICAL`): `estimator.rs:171-183` merges the first module's `secparam` into a file-wide `RefineProfile`, making module B (`lambda = 40`) inherit module A's `128 b` (`◌ PROOFED`, `rc=0`) and making verdicts depend on module declaration order.
  - `AUD-EST-8` (`CRITICAL`, recalibrated from `HIGH`): `estimator.rs:581-585` looks up assumption arguments in the stdlib catalog without checking user declarations in scope, rating XOR `scheme AES128` and constant `fn SHA256` as `128.0 b ✓ OK` (and `typecheck.rs` emits no shadowing warning for `fn`) — incomplete Spec 16 ES-08 fix.
  - `AUD-EST-9` (`CRITICAL`): `estimator.rs:318, 1501` folds `q`, `q_H`, `Q_H`, `qh`, `QH` into one slot with silent last-write-wins, turning 88-bit `q_H^2 / 2^lambda` (`q_H = 2^20, q = 1`) into `◌ PROOFED 128.0 b` (`rc=0`).
  - `AUD-EST-10` (`CRITICAL`): `prover.rs:2405-2412` skips the below-target check when `all_unestablished` is true, so unmodeled-but-declared terms like `q_H * delta` (`20 b`) bake `◌ PROOFED` (`rc=0`) while `estimate` exits `4`.
  - `AUD-EST-11` (`MED`): Named assumption arguments (`MLWE(q=3329, k=1, n=256, eta=2)`) pass `check` with `0 error(s)` but are stripped and parsed positionally as `MLWE(3329,1,256,2)` (`Unverified`, fail-closed).
  - `AUD-EST-12` (`CRITICAL`): `estimator.rs:2377-2382` takes the last numeric argument `>= 16` as RSA modulus bits, reading `RSA(RSA512, 65537)` as `GNFS(65537) 474.6 b ✓ OK` (`◐ PAR-BAKED`, `rc=0`) instead of `57.2 b ⚠ BURNT (WEAK)`.

- **Wave W4 — Cryptanalysis & Solvers (3: 1C, 1M, 1L):**
  - `AUD-CA-4` (`CRITICAL`, recalibrated from `HIGH`): `reduction_falsify.rs:499-507` rounds float bounds to `10^-6`, fabricating a `✓ VERIFIED (re-executed)` `[RED-FINITE-TVD]` `🔥 BURNT` (`rc=5`) on identical games with valid `bound: 0.3333334`, `loss: 1/3`.
  - `AUD-CA-3` (`MED`): `schemes.rs:3500-3529` checks only presence of `<-$` flowing into ciphertext, silently accepting 1-bit IVs and 8-bit AES-GCM nonces with 0 warnings and `NO WITNESS`.
  - `AUD-SLV-1` (`LOW`): `solve_lra` and `solve_uflia` (`proofoven-solver/src/uf_lia.rs`) have zero product callers outside `proofoven-solver` (only re-exported in `lib.rs:76-78`) despite `docs/guide/05-proofs-and-baking.md:766` advertising `QF_LRA`/`QF_UFLIA` as built-in Tier-0 theories.

- **Wave W6 — Syntax, Types, Threat & IR (5: 1C, 4M):**
  - `AUD-THR-1` (`CRITICAL`, recalibrated from `HIGH`): `threat.rs:1140` parses `unbounded` into `AdversaryClass::Unbounded`, which has zero consumers anywhere; a PRF-MAC claimed secure against an `unbounded` adversary gets `✓ BAKED` + `✓ MEETS TARGET`, and V3 `verify-cert --source` ignores `threat` edits.
  - `AUD-THR-2` (`MED`, recalibrated from `LOW`): `adequacy.rs:2227-2243` accepts `n < |parties|` (`passive 1-of-2` on 3-party Shamir) and V3 Slice 3 silently rewrites the certified statement to `passive 1-of-3`.
  - `AUD-IR-1` (`MED`): No pass validates claim notion applicability against scheme kind (`BlockCipher is KEM_IND_CPA` / `IND_CPA` / `EUF_CMA` passes `check` with 0 errors and `bake` `◐ PAR-BAKED`).
  - `AUD-SYN-1` (`MED`): Struct literals accept duplicate fields (first wins), missing declared fields, and unknown extra fields with 0 errors in `check`/`compile` and run cleanly.
  - `AUD-SYN-2` (`MED`): Lexer (`lexer.rs:475, 488-529`) silently accepts Unicode bidi control characters (Trojan Source, CVE-2021-42574) in `//`, `/* */`, and string literals.

- **Wave W7 — Evaluator, Stdlib & Test Runner (5: 2H, 2M, 1L):**
  - `AUD-EVAL-8` (`HIGH`): Ranges (`0..3`) and domains (`Z_26`, `Bits(8)`) are represented as runtime `Map`s, so `1 in 0..3` is `false`, `"start" in 0..3` is `true`, `len(0..1000)` is `3`, and `|Z_26|` is `1`, silently breaking range guards like `if r in 0..1`.
  - `AUD-STD-1` (`HIGH`): `std.poly.ntt`/`intt`/`NTT_trace` (`gpu_kernels.rs:1985-2068`) compute a cyclic DFT with `17^13 mod 3329`, contradicting docs claiming bit-for-bit FIPS 203 ML-KEM negacyclic NTT parity.
  - `AUD-EVAL-2` (`MED`): `bootstrap_tvd_interval` (`stdlib/dist.rs:503`) uses an upward-biased percentile bootstrap whose "95% CI" excludes `0` on identical distributions, causing false definite `✗ FAIL` on `tvd(s1, s2) < 0.001`.
  - `AUD-TEST-2` (`MED`): `--seed os` drives the RNG from 256-bit `seed_bytes` but prints only a 64-bit `seed` field (`roast.rs:1701-1709`), making os-seeded failures non-replayable.
  - `AUD-EVAL-7` (`LOW`): Undeclared `Z_q` silently resolves to the Ristretto255 order (`stdlib/mod.rs:1176`), unlike bare `g` which errors (`E_NAME_UNDEFINED`).

---

### 3.2 `CONFIRMED-BROADER` Findings (16: 15 `CORE`, 1 `PERIPHERAL`)

- `AUD-PRV-6` (`CRITICAL`, CORE W1; extends `R3-BRG-01`): `R3-BRG-01` covered multi-module unqualified shadowing in V3 Slice 1 (`certcheck_v3_bridge.rs`) and V1 (`game_lower.rs`). `AUD-PRV-6` extends it to Slices 2/3/4 (`certcheck_v3_slices234.rs:802-805, 1694-1715, 1977, 2256`), dual-certifying a `verify = true` MAC in live Lean 4 (`✓ BAKED`, `rc=0`).
- `AUD-CLI-1` (`CRITICAL`, CORE W2; extends `R3-BRG-10`): `R3-BRG-10` noted `bake.rs:3558-3560` skips V1 certification on mixed V3+V1 files and rated it `MED` (valid V1 theorem omitted). `AUD-CLI-1` demonstrates that adding an unrelated V3 theorem flips a **V1-certcheck-rejected `🔥 BURNT` (`rc=5`)** theorem into `◌ PROOFED` (`rc=0`, even under `--certify-lean`), escalating `R3-BRG-10` to `CRITICAL`.
- `AUD-CA-2` (`CRITICAL`, CORE W3; extends `R5-VRD-02`): `R5-VRD-02` already documented zero collision probes for `Hash` in `runner.rs`/`proto_falsify.rs`. `AUD-CA-2` adds the missing generic `n/2` output-width cap in `estimator.rs` for `Hash`/`CR` (16-bit hash rated `Provable: 128.0 b`).
- `AUD-EVAL-6` (`CRITICAL`, CORE W7; extends `DEEP-EVAL-14`): `DEEP-EVAL-14` covered `Bits(8)` sampling as `Int`. `AUD-EVAL-6` exposes the separate return-coercion special case (`eval.rs:8735-8791` `is_scalar_byte_type_with_aliases` → `as_u8()` rejecting 1-byte `Bytes`) and shows `bake` turning that evaluator error into a false `🔥 BURNT` (`✓ VERIFIED (re-executed)`, Advantage 1.0) on a valid `Hash`.
- `AUD-PRV-7` (`CRITICAL`, CORE W1; extends `DEEP-KRN-12`): `DEEP-KRN-12` covered `game_lower` parameter width erasure and `to_lean()` `"BitVec"` erasure. `AUD-PRV-7` demonstrates `normalize_canon_dist` (`game_lower.rs:2486-2523`) collapsing 6+ non-width distribution families (`uniform(lo..hi)`, `Z(n)`, `{...}`, `bernoulli(p)`, `cbd(eta)`, `discrete_gauss(sigma)`, and empty `uniform(5..2)`) to `◌ PROOFED` under `by egg`.
- `AUD-TEST-1` (`HIGH`, CORE W2; extends `R5-VRD-05`): `R5-VRD-05` covered `oven test` exiting `0` on `INCONCLUSIVE`. `AUD-TEST-1` shows `ControlFlow::Inconclusive` (`eval.rs:9564`) unwinds the entire test body early so subsequent definite `assert(1 == 2)` failures never run (`Failed: 0`, `rc=0`).
- `AUD-SIM-1` (`CRITICAL`, CORE W1; extends `DEEP-KRN-03`, `R2-LEAN-04`): `DEEP-KRN-03` covered *protocol*-side `pad <-$ Z(1)` ignored in Slice 3 Rust lowering. `AUD-SIM-1` shows the *simulator*'s own sampling domain (`sim_ct <-$ Z(2)` / `Bool` / `Bits(1)`) is discarded in BOTH Rust lowering AND `CoreV3Sim.lean` (`SimCertV3` stores only one global `modulus`), dual-certifying TVD = 255/257 as `TVD=0` (`✓ BAKED`) in live Lean 4.
- `AUD-SIM-2` (`CRITICAL`, CORE W1; extends `DEEP-KRN-03`, `R2-LEAN-04`): `DEEP-KRN-03` already covered Rust Slice 3 ignoring `output Recv(0)` and `R2-LEAN-04` covered Lean `CoreV3Sim` omitting honest outputs. `AUD-SIM-2` extends this to functionality `deliver(Sender, ...)` misrouting, deleted `leak(...)`, and Shamir Slice 3b `output 0`.
- `AUD-EST-5` (`CRITICAL`, CORE W3; extends `R5-PRV-01`): `R5-PRV-01` covered `parse_u64_param` dropping `q_V = 2^40`/`2^128` to `16`. `AUD-EST-5` adds the opposite-direction verdict forgery: `q_V = -16` / `0.5` is certified as `16` (`124 b`) in Slice 2 but clamped to `1` (`128 b`) by `estimator.rs:1216`, yielding `✓ BAKED` dual-certified at a 126-bit target, plus `Q_V` case-sensitivity split-brain.
- `AUD-EST-13` (`CRITICAL`, CORE W3; extends `DEEP-KRN-08`, `DEEP-LAT-13`, `R4-IR-03`): Beyond `DummyTinyGroup` (`DEEP-KRN-08`), `Z_p_star` (`DEEP-LAT-13`), and `RSA(8)`/`RSA(SMALL_N)` (`R4-IR-03`), `AUD-EST-13` shows `estimate_pollard_rho` (`estimator.rs:685-700`) gives a definite non-conditional `128.0 b ✓ OK` for ANY unknown/typo group name (`MyGroup`, `P1922`), `apply_param_pair` (`:430`) ignores `params: N = 512`, and bare `Factoring(N)`/`DDH(G)` pass `bake` `rc=0` via `all_unestablished`.
- `AUD-TYP-1` (`MED`, CORE W6; extends `DEEP-SYN-02`): Adds unenforced fixed-length arrays (`Byte[16]`/`T[n]`), negative `Nat` returns, and heterogeneous list literals (`[1, "a", true]` as `Int[*]`) to `DEEP-SYN-02`'s type-erasure inventory.
- `AUD-CRT-1` (`CRITICAL`, CORE W1; extends `DEEP-KRN-14`, `R3-BRG-03`): `DEEP-KRN-14` covered V3 `verify-cert --source` omitting broken second theorems; `R3-BRG-03` covered V1/V2 allowing `level L0` downgrades. `AUD-CRT-1` closes the matrix: V3 `check_cert_v3_source_binding` (`bake.rs:8069-8205`) accepts a `level L2` source containing an open `by admit("todo")` (`✓ ACCEPTED`, `rc=0`).
- `AUD-CA-1` (`HIGH`, CORE W4; extends `DEEP-AUX-01`): `DEEP-AUX-01` covered name-based false `BURNT` `RED-PSI-QUARTER` in `reduction_falsify.rs`. `AUD-CA-1` exposes the broader defect in `inspect_theorem`: game bodies are *never* evaluated at all (only declared `loss:` vs `bound:` are compared) while `witness.rs:443` claims `"finite-domain exact rational TVD"` coverage.
- `AUD-EVAL-1` (`CRITICAL`, CORE W7; extends `DEEP-EVAL-04`): `DEEP-EVAL-04` covered `Pr[e1] == Pr[e2]` / `!=` / `<` at `eval.rs:9631-9641`. `AUD-EVAL-1` extends it to `Pr[...] == 0.5` / `!= 0.5` against constants at `eval.rs:9557` (false `FAIL` even when `0.5` lies inside the printed 95% CI, and false `PASS` on `!= 0.5`).
- `AUD-EVAL-4` (`MED`, CORE W7; extends `DEEP-EVAL-19`): `DEEP-EVAL-19` covered non-monic `GF` promotion and foreign `GfElem` coercion. `AUD-EVAL-4` adds `F(256) => 0x00` silent bit-mask truncation instead of polynomial reduction and `F(3) + Z(7)(6)` silent `ModInt`-to-`GF` coercion.
- `AUD-DOC-1` (`LOW`, PERIPHERAL; extends `R2-UX-10`): Adds 5 concrete stdlib doc-vs-runtime mismatches (`GF(2^128)` cap at 64, `gf_mul` 2-arg arity, reversed `DES.encrypt` arg order, undefined `PolyRing`, and `AES_CBC_NoMAC` applying PKCS#7 despite "no padding" docs).

---

### 3.3 `NOT-REPRODUCIBLE` Findings (0)

None. Every single finding (56 / 56) in `Claude_Opus_5_5_Findings_G-A.md` reproduced cleanly on `oven 0.5.1` (`65f8ea3`).

---

### 3.4 Severity Recalibrations (20 Upgrades, 0 Downgrades)

All 20 recalibrations align the auditor's ratings strictly with `orchestrator_prompt.md` §6 and `exploration/severity_calibration.md`:

| ID | Reported → Calibrated | §6 Calibration Rationale |
|---|---|---|
| `AUD-THR-1` | `HIGH → CRITICAL` | Directly yields false `✓ BAKED` + `✓ MEETS TARGET` on a computational PRF-MAC against an `unbounded` adversary, and `verify-cert --source` ignores `threat`. |
| `AUD-CA-2` | `HIGH → CRITICAL` | Directly yields `Provable: 128.0 b` on a 16-bit `Hash` (`CR` birthday bound is 8 bits) with `NO WITNESS`. |
| `AUD-EVAL-6` | `HIGH → CRITICAL` | Directly produces a false `🔥 BURNT` (`rc=5`, `✓ VERIFIED (re-executed)`, Advantage 1.0) on a valid deterministic `Hash`. |
| `AUD-DOC-2` | `MED → CRITICAL` | Duplicate of `R2-UX-04` (`CRITICAL` in `severity_calibration.md`): `examples/17_perfect_secrecy.oven` falsely returns `🔥 BURNT` (`rc=5`) on a valid Shamir perfect-secrecy claim. |
| `AUD-PRV-8` | `HIGH → CRITICAL` | Directly produces false `🔥 BURNT` (`rc=5`) on mathematically valid looser bounds (`q_V/2^64`) and tighter `bad_event` lemmas (`q_V/2^256`). |
| `AUD-CA-4` | `HIGH → CRITICAL` | Directly emits false `🔥 BURNT` (`rc=5`) with a fabricated `✓ VERIFIED (re-executed)` TVD witness on identical games (`bound: 0.3333334`, `loss: 1/3`). |
| `AUD-TEST-1` | `MED → HIGH` | Misleading test verdict masking a definite `assert(1 == 2)` failure as `Failed: 0` (`rc=0`), matching `R5-VRD-05` (`HIGH`). |
| `AUD-ROB-1` | `MED → HIGH` | Live infinite-loop DoS in `bake` ignoring configured `falsify_budget_secs`/`max_steps`, plus misleading definite `✗ FAIL` in `test` (matches `R2-CMP-02` `[DoS]`, `HIGH`). |
| `AUD-EST-8` | `HIGH → CRITICAL` | Directly awards definite `128.0 b ✓ OK` (`rc=0`) to a broken XOR `AES128` scheme and constant `SHA256` function (matches `S17-A-08`/`S17-A-10`/`R4-IR-03`). |
| `AUD-THR-2` | `LOW → MED` | Silently alters the certified threat statement from `1-of-2` to `1-of-3` (wrong but contained, not merely cosmetic). |
| `AUD-CA-5` | `MED → CRITICAL` | Duplicate of `DEEP-AUX-05` & `R5-VRD-02` (`CRITICAL`): identity cipher `return m` claiming `IND_CPA` gets `NO WITNESS` (`rc=0`). |
| `AUD-PRV-9` | `LOW → MED` | Overflows valid `bound: 2^1000000` to `0` (`🔥 BURNT`) and silently accepts `1/0`, `0/0` as `0` (contained arithmetic edge case, not merely cosmetic). |
| `AUD-DIFF-1` | `MED → HIGH` | Duplicate of `R4-UI-01` (`HIGH` in `severity_calibration.md`): misleading peripheral diff tool reporting `[IDENTICAL]` on sabotaged specs. |
| `AUD-CRT-1` | `HIGH → CRITICAL` | Directly yields false `✓ ACCEPTED` (`rc=0`) on V3 `verify-cert --source` against an L2 admitted (`◐ PAR-BAKED`) source (matches `DEEP-KRN-14`/`R3-BRG-03`). |
| `AUD-EST-1` | `HIGH → CRITICAL` | Directly flips `⚠ BURNT (WEAK)` (`rc=4`, `126.0 b`) to `✓ MEETS TARGET` (`rc=0`, `128.0 b`) on multi-term bounds. |
| `AUD-EVAL-1` | `HIGH → CRITICAL` | Extends `DEEP-EVAL-04` (`CRITICAL`): directly flips statistical `Pr[...]` assertions to false `PASS` (`Pr < Pr`, `!= 0.5`) and false `FAIL` (`== 0.5` inside 95% CI). |
| `AUD-EST-2` | `MED → CRITICAL` | Directly flips `⚠ BURNT (WEAK)` (`rc=4`, `127.957 b`) to `✓ MEETS TARGET` (`rc=0`, `128.0 b`) via 1-decimal rounding. |
| `AUD-EST-3` | `MED → CRITICAL` | Directly flips `DDH(P384)` from `192 b OK` to `96 b ⚠ WEAK` (`rc=4`) and bypasses ES-06 on bare `DDH` (`0 b` → `192 b ✓ OK`, `rc=0`). |
| `AUD-VRD-1` | `MED → HIGH` | Misleading output reporting `Status : NO ATTACK FOUND WITHIN MODEL` and `(warning · ✓ BAKED)` alongside an advantage-1.00 verified key-recovery witness. |
| `AUD-CLI-2` | `MED → HIGH` | Fail-open `oven attack` returning `NO WITNESS` (`rc=0`) and `oven eval` executing rejected `a ^ k` on `✗ RAW` files (misleading security tool output). |
