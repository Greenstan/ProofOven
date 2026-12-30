# Independent Audit — Gate G-A — Claude Opus 5.5

- **Commit audited:** `65f8ea3a3d2f3e7479321355af7d3fed6d01f63c` (branch `spec17-verified-reliability`; no code changes vs `488acf9`, binary reports `oven 0.5.1`)
- **Auditor model:** Claude Opus 5.5 (`claude-opus-5-5`), plus 3 read-only exploration subagents with separate scopes: (a) stdlib KATs, (b) estimator/lattice, (c) prover/bake/certificates. I re-ran every subagent finding listed below myself.
- **Binary:** `compiler/target/release/oven`, always run with `--format plain`. Scratch files are in `/tmp/opencode/po-audit/{me,me2,r3,r4,r5,w,w7,w8,w9,w10,w11,prv,est,kat}/`; the solver harness is in `/tmp/opencode/po-audit/solv/` (outside the repo).
- **Not read (per instructions):** `specs/17-verified-reliability/exploration/`, `models/`, `literature/`.
- I checked every finding against gate-G-A §4, the Spec 16 manifest/plan (ES-*, PC-*, …), and Spec 14/15 open items. Where a finding is related to a known item, I say so and explain why I still count it as new or broader. Findings marked **(overlaps known)** in the summary need an orchestrator decision.
- **Severity convention.** I use CRITICAL only for a false *favourable* verdict (false `✓ BAKED`/`◌ PROOFED`/`MEETS TARGET`, or an accepted certificate). The prompt's literal definition ("can change a security verdict or certificate") would also cover false *unfavourable* flips; under it, AUD-PRV-8, AUD-CA-4, AUD-EVAL-6 and AUD-EST-1 would also be CRITICAL. AUD-EST-1 is a false `MEETS TARGET` but is listed as HIGH because the gap is ≤ log2(#terms) bits.
- **Binary freshness.** `compiler/target/release/oven` was built at 22:00, after the last change under `compiler/`/`lean/` (19:11, `91b32ae`). `65f8ea3` has no code changes relative to `488acf9`, so I did not rebuild.

## 1. Summary

| ID | Class | Sev | One-line | Status |
|---|---|---|---|---|
| AUD-PRV-1 | SOUND-FP, TYPE-ERASURE | CRITICAL | `game_lower` maps List/Tuple/Set to one constructor and Float/Str to one, so `by egg` proves `return [x,1] === return {x,1}` → `◌ PROOFED` | confirmed |
| AUD-PRV-2 | SOUND-FP, NAME-BASED | CRITICAL | `assump_matches` accepts a match when one side has no parameters: a reduction `for DDH(H)` discharges `assuming DDH(G)` via `by reduce DDH` → `✓ BAKED` | confirmed |
| AUD-PRV-3 | SOUND-FP | CRITICAL | `check_le`: a claimed `negl(lambda)` absorbs any `x / 2^k` with fixed `k` (e.g. `q/2^20`) → `(bound valid)`, `✓ BAKED` | confirmed |
| AUD-PRV-4 | SOUND-FP | CRITICAL | Bound normalizer drops parentheses: `(q*delta)^2` becomes `q*delta^2`, so a bound too small by a factor of `q` is accepted → `◌ PROOFED` | confirmed |
| AUD-PRV-5 | SELF-ASSERTED, SOUND-FP | CRITICAL | V3 Slice-2 MAC certification only checks that the reduction syntactically contains `not (_ in _)`; a reduction body that ignores the PRF still gives `✓ BAKED`, and `verify-cert --source` accepts the edited source (same digest) | confirmed |
| AUD-PRV-6 | NAME-BASED, SOUND-FP | CRITICAL | V3 Slice-2/3/4 lowering takes the *first* same-named scheme in the file across all modules; the verdict depends on module order (`✓ BAKED` vs `◔ UNDERBAKED`) — **broader** than the known "Slice 1 & V1" shadowing | confirmed |
| AUD-CLI-1 | FAIL-OPEN | CRITICAL | Stage 4: if *any* theorem targets V3, V1 certcheck is skipped for *all* other theorems; a V1-rejected `🔥 BURNT` theorem becomes `◌ PROOFED` once an unrelated V3 theorem is added | confirmed |
| AUD-EST-4 | SOUND-FP, HARDCODED | CRITICAL | A `refine profile: lambda = 256` silently overrides `module M(secparam lambda = 40)`. A MAC with 40-bit keys and tags (40 bits at runtime; certified statement `≤ Adv_PRF + 16/2^40`) gets `✓ BAKED` with "Provable: 252.0 b" | confirmed |
| AUD-THR-1 | LABEL-ONLY, SOUND-FP | HIGH | `threat unbounded adversary` is parsed (`AdversaryClass::Unbounded`) but never used: a PRF-based MAC claimed secure against unbounded adversaries gets `✓ BAKED`, "Regime: Computational", `✓ MEETS TARGET` | confirmed |
| AUD-CA-2 | INCOMPLETE-SILENT, SOUND-FP | HIGH | No generic output-width bound and no collision search for `Hash`/`CR`: a 16-bit hash claimed CR at 2^-128 has "Provable 128 b", `NO WITNESS`; ProofOven itself confirms a collision after 443 messages | confirmed |
| AUD-EVAL-6 | SOUND-FN, TYPE-ERASURE | HIGH | `-> Bits(8)` is special-cased to `Byte` at runtime, so returning a 1-byte `Bytes` raises an error (every other width accepts any length). For a correct `Hash` scheme, bake turns that error into `🔥 BURNT` "✓ VERIFIED (re-executed)", Advantage 1.0 | confirmed |
| AUD-CA-3 | NAME-BASED, INCOMPLETE-SILENT | MED | The determinism/nonce check is binary: 1 or 8 bits of sampled IV/nonce entropy silence `W_SCHEME_DETERMINISTIC_ENCRYPT`; an 8-bit random AES-GCM nonce gets no warning and no attack | confirmed |
| AUD-DOC-2 | DRIFT, SOUND-FN | MED | Shipped examples contradict their own `Expected:` headers: `17_perfect_secrecy` (Shamir 2-of-5 perfect privacy, which is true) is `🔥 BURNT` because of a tactic-restriction error (header: PAR-BAKED); `15_scheme_security_notions` is `○ NO CLAIMS` (header: BURNT with BRK-20) | confirmed |
| AUD-PRV-7 | SOUND-FP, TYPE-ERASURE | CRITICAL | `game_lower::normalize_canon_dist` erases sampling-distribution parameters: `uniform(0..2) === uniform(0..1000)`, `Z(5) === Z(7)`, `{0,1} === {0,1,2}`, `bernoulli(0.5) === bernoulli(0.1)`, `Byte[16] === Byte[32]`, `cbd(2) === cbd(3)`, `discrete_gauss(3.0) === discrete_gauss(30.0)` are all `◌ PROOFED` by `egg` | confirmed |
| AUD-PRV-8 | SOUND-FN | HIGH | `check_le` only matches terms with identical shape: a claimed bound *looser* than the proof (`q_V/2^64` ≥ `q_V/2^128`, `1/2^100`, `q_V^2/2^128`) gives `🔥 BURNT`. A `bad_event` lemma *tighter* than the loss gives `🔥 BURNT` "loss … is below justification lemma" (the inequality in the message is false) | confirmed |
| AUD-CA-4 | SOUND-FN, SELF-ASSERTED | HIGH | The L1 falsifier rounds decimal bounds to 10^-6 and fabricates a "✓ VERIFIED (re-executed) exact finite-domain TVD" counterexample: two *identical* games with a valid `bound: 0.3333334`, `loss: 1/3` → `🔥 BURNT` exit 5; `bound: 0.0000004`, `loss: 1/4000000` → `🔥 BURNT` | confirmed |
| AUD-EVAL-8 | SOUND-FN, SOUND-FP, TYPE-ERASURE | HIGH | Ranges and domains are `Map`s at runtime: `1 in 0..3` → `false`, `"start" in 0..3` → `true`, `len(0..1000)` → `3`, `\|Z_26\|` → `1`. A guard `if r in 0..1: return false` never fires, so `r = 0` is accepted | confirmed |
| AUD-IR-1 | LABEL-ONLY, INCOMPLETE-SILENT | MED | Notion/kind applicability is never checked: a deterministic `BlockCipher` claimed `IND_CPA`, `EUF_CMA`, `CR`, `KEM_IND_CPA` or `Hiding`, or a `SymEnc` claimed `sUF_CMA`, gets `check` 0 errors and `bake` PAR-BAKED. The docs' kind table lists the "Applicable notions" | confirmed |
| AUD-TEST-1 | FAIL-OPEN | MED | An INCONCLUSIVE `Pr` assertion aborts the test body, so a later definite `assert(1 == 2)` never runs and the result is `⚠ INCONCLUSIVE (0 passed)` with exit 0 (broader than R5-VRD-05) | confirmed |
| AUD-ROB-1 | ROBUSTNESS, FAIL-OPEN, SOUND-FN | MED | The step budget defaults to unlimited, with no CLI flag: a `while x >= 0` method hangs `test`/`bake`. With `[exec] max_steps` set, `test` reports budget exhaustion as a definite `✗ FAIL E_SCHEME_ROUNDTRIP_FAILED`, and `bake` still hangs despite `max_steps` and `falsify_budget_secs = 5` | confirmed |
| AUD-SIM-1 | SOUND-FP, TYPE-ERASURE | CRITICAL | Slice 3 ignores the simulator's own sampling domain: the simulator samples from `Bool`, `Bits(1)` or `Z(2)` while the real ciphertext is uniform over Z_257, yet the result is certified "TVD=0", `✓ BAKED` | confirmed |
| AUD-SIM-2 | SOUND-FP, LABEL-ONLY | CRITICAL **(overlaps known)** | Slice 3 never models honest outputs or `deliver`: a receiver that outputs `Recv(0)`, a receiver with no output, or a functionality that delivers to the wrong party all give `OTPChannel realizes F_SMT` `✓ BAKED`. §4 already says the *Lean* `CoreV3Sim.checkSimCertV3` ignores honest outputs; this shows the same gap end to end through the Rust lowering | confirmed |
| AUD-EST-5 | SOUND-FP, FAIL-OPEN | CRITICAL | A `q_V` below 1 (`-16`, `0.5`) is certified as 16 queries (`parse_u64_param(..).unwrap_or(16)`) but estimated as 1 query (`numer.max(1.0)`): `✓ BAKED`, `Provable: 128.0 b` at a 126-bit target, while the printed certified statement (`+ 16 / 2^128`) is only 124 bits | confirmed |
| AUD-EST-6 | SOUND-FP, HARDCODED | CRITICAL (ES-07 fixed incompletely) | An unresolvable `lambda` silently becomes the *target*: `secparam lambda = 40 + 0` / `20 + 20` / `2^5 + 8` / `kappa`, or a `lambda` that is never declared, gives `◌ PROOFED`, `Provable = Target` (128 b, or 256 b at a 256-bit target) for a bound of 2^-40. An undeclared `kappa` or `q` fails closed | confirmed |
| AUD-EST-7 | SOUND-FP, NAME-BASED | CRITICAL | The estimator uses the *first* module's `secparam` for every theorem in the file: module A (λ=128) followed by B (λ=40) → B's 2^-40 theorem gets `◌ PROOFED` 128 b; swapping the module order flips both theorems to 40 b | confirmed |
| AUD-EST-8 | SOUND-FP, NAME-BASED | HIGH (ES-08 fixed incompletely) | A user-defined scheme or fn that reuses a stdlib name inherits the catalog's security: XOR `scheme AES128` → `Grover/KeySearch(AES-128) 128.0 ✓ OK`; a constant-output `fn SHA256` → `CollisionSearch(128-bit) ✓ OK` (with no shadowing warning for fns) | confirmed |
| AUD-SYN-2 | ROBUSTNESS, INCOMPLETE-SILENT | MED | Bidi control characters (Trojan Source, CVE-2021-42574) are accepted in `/* */` comments and string literals with no diagnostic from `check` or `lint` | confirmed |
| AUD-THR-2 | DRIFT, INCOMPLETE-SILENT | LOW | `threat passive (1-of-2, …)` on a 3-party protocol is accepted (`✓ BAKED`) and the certificate restates it as `passive 1-of-3`, while `1-of-4` is rejected | confirmed |
| AUD-EST-9 | SOUND-FP, NAME-BASED | CRITICAL | The estimator folds `q`, `q_H`, `Q_H`, `qh` into one slot, and the last profile write wins silently: `q_H^2/2^lambda` with `profile: q_H = 2^20, q = 1` (or `q_H = 2^20, q_H = 1`) → `◌ PROOFED 128 b` (true 88 b); reordering the keys flips the verdict | confirmed |
| AUD-EST-10 | SOUND-FP, FAIL-OPEN | CRITICAL | When every bound component is "unknown/unmodeled" (`q_H * delta`, `q_H * 2^-40`, bare `delta`, all symbols declared), `bake` skips the below-target check → `◌ PROOFED` exit 0 at target 128 for a 2^-20 bound, while `estimate` exits 4 and `q_H / 2^40` burns | confirmed |
| AUD-EST-11 | DRIFT, INCOMPLETE-SILENT | MED | Named assumption arguments (`MLWE(q=3329, k=1, n=256, eta=2)`) are validated by the parser, then read positionally by the estimator (`MLWE(3329,1,256,2)` → invalid, unverified); fail-closed in every case tried | confirmed |
| AUD-TEST-2 | LABEL-ONLY, ROBUSTNESS | MED | `--seed os` prints a 64-bit seed but runs on 256 bits of entropy; re-running with the printed seed gives different values, so an os-seeded failure cannot be replayed | confirmed |
| AUD-EST-12 | SOUND-FP, HARDCODED | CRITICAL | The RSA/factoring estimator takes the last numeric argument ≥ 16 as the modulus: `RSA(RSA512, 65537)` → `GNFS(65537) 474.6 b ✓ OK`, `◐ PAR-BAKED` exit 0, versus `RSA(RSA512)` → 57.2 b `⚠ BURNT (WEAK)` | confirmed |
| AUD-EST-13 | SOUND-FP, HARDCODED, FAIL-OPEN | CRITICAL (ES-06 fixed incompletely) | Unknown/missing group or modulus parameters default to secure presets: `params: G = MyGroup`/`Z_p_star(512)`/typo `P1922` → definite `128.0 ✓ OK`; `params: N = 512` is ignored → `GNFS(assumed N=3072)`; both `◐ PAR-BAKED` exit 0 (lattice families fail closed correctly) | confirmed |
| AUD-SLV-1 | ELEGANCE, DRIFT | LOW | The docs list `QF_LRA`/`QF_UFLIA` as built-in theories; `solve_lra`/`solve_uflia` have no caller outside the solver crate, and LRA `Unsat` carries no certificate | confirmed |
| AUD-CA-5 | INCOMPLETE-SILENT, UNCERTAINTY-HIDDEN | MED | The attack engine finds no witness for an identity "cipher" (`encrypt` returns `m`) claimed IND-CPA (`NO WITNESS`, exit 0; receipt `NO ATTACK FOUND WITHIN MODEL`), although it burns `m xor k`, and the static `W_SCHEME_DETERMINISTIC_ENCRYPT` already says the scheme is not IND-CPA | confirmed |
| AUD-PRV-9 | SOUND-FN, INCOMPLETE-SILENT | LOW | Degenerate bound constants silently become 0: `bound: 2^1000000` (trivially true) → "claimed constant 0" `🔥 BURNT`; `bound: 1/0` and `0/0` are accepted syntactically and treated as 0 instead of being rejected | confirmed |
| AUD-TYP-1 | TYPE-ERASURE, INCOMPLETE-SILENT | MED | The typechecker does not enforce fixed-length `T[n]`/`Byte[n]`, `Nat` sign, list element types or literal widths: a `-> Byte[16]` key returning 4 bytes, a `-> Byte[12]` nonce returning 1 byte, a `-> Nat` returning −8, `Int[*]` = `[1,"a",true]`, and `Bits(96)` = `hex"00"` all pass `check` with 0 errors and are never checked at runtime | confirmed |
| AUD-MUT-1 | SELF-ASSERTED, INCOMPLETE-SILENT | MED **(overlaps known?)** | `oven mutate --source` operators are literal string replacements of the benchmark text (`"(msg + pad) % 257"`). Renaming `pad` → `mask` silently removes operators, yet the gate still prints `✓ 2/2 (100.0%)`. On the canonical OTP file it reports `✓ 4/4 (100.0%)` while ≥10 single-line semantic mutants survive with `✓ BAKED` (AUD-SIM-1/2) | confirmed |
| AUD-DIFF-1 | LABEL-ONLY, FAIL-OPEN | MED **(overlaps known?)** | `oven diff` says `[IDENTICAL]` (exit 0) for semantically different specs: OTP pad removed, OTP pad `Z(257)`→`Z(3)`, ElGamal ideal mask `Z_q`→`Z(2)`, theorem `bound: 0`→`1/2`, and `fn` body `x`→`x + 1`, even though it prints different digests | confirmed |
| AUD-CRT-1 | FAIL-OPEN | HIGH | V3 `verify-cert --source` does not check source level or admits: an `L2` source with `by admit` is `✓ ACCEPTED` against a V3 cert (may overlap known "L0 downgrades"; this is the V3 path) | confirmed |
| AUD-EST-1 | SOUND-FP | HIGH | `estimate` combines distinct advantage terms with `min` instead of a sum (union bound): `Adv(A)+Adv(B)+Adv(C)+Adv(D)`, each 128-bit, is reported as 128 b and `MeetsTarget` (true value 126 b) | confirmed |
| AUD-CA-1 | LABEL-ONLY, UNCERTAINTY-HIDDEN | HIGH | The L1 "finite-domain exact rational TVD" theorem falsifier never evaluates the games; `G0 = uniform Bool` vs `G1 = true` (TVD 1/2) with bound 1/8 is not falsified, yet the receipt says 1 theorem was checked | confirmed |
| AUD-EVAL-1 | UNCERTAINTY-HIDDEN, SOUND-FN | HIGH | `Pr[..]` comparisons: `==`/`!=` compare point estimates; `<`/`>` between two `Pr` treat the right-hand estimate as exact. `Pr[coin]<Pr[coin]` gives a definite PASS on 17 of 200 seeds; `Pr[coin]!=0.5` PASSES — **broader** than DEEP-EVAL-04 | confirmed |
| AUD-STD-1 | DRIFT, HARDCODED | HIGH | `std.poly.ntt`/`intt`/`NTT_trace` are a cyclic DFT with root `17^13`, not the FIPS 203 negacyclic NTT, though the docs say "match FIPS 203 ML-KEM ring arithmetic bit-for-bit" | confirmed |
| AUD-EST-2 | SOUND-FP | MED | The verdict compares 1-decimal-rounded bits against the target: `1.03·Adv(PRF(AES128))` (127.957 b) shows `MeetsTarget`, while the component row says `⚠ WEAK` | confirmed |
| AUD-EST-3 | NAME-BASED, TYPE-ERASURE | MED | `estimators:` overrides match on family name and ignore parameters: `DDH(P256)=…` is applied to `DDH(P384)`; an override for `DDH(P384)` also gets bare `assuming DDH` past the ES-06 missing-parameter guard | confirmed |
| AUD-EVAL-2 | UNCERTAINTY-HIDDEN, SOUND-FN | MED | `tvd(samples, samples)`: the bootstrap "95% CI" excludes the true value 0 for identical distributions; `tvd(...) < 0.001` gives a definite FAIL on 22 of 60 seeds | confirmed |
| AUD-EVAL-3 | TYPE-ERASURE | MED | `Int << k` wraps at signed 128 bits, while `*` and `^` are unbounded: `(1<<127)-1` is negative, `(2^126)<<2 == 0`, but `(2^127)<<1 == 2^128` | confirmed |
| AUD-EVAL-4 | TYPE-ERASURE, INCOMPLETE-SILENT | MED | GF(2^n) coercion truncates instead of reducing (`F(256)=0`, but x^8 = 0x1b) and silently accepts `Z(7)` elements (`F(3)+Z(7)(6)` works); `GF(2^8, 0x1B)` (degree 4) is accepted | confirmed |
| AUD-SYN-1 | INCOMPLETE-SILENT | MED | Struct literals: duplicate field (first wins), missing field, and unknown extra field all pass `check` with 0 errors and run | confirmed |
| AUD-VRD-1 | UNCERTAINTY-HIDDEN, DRIFT | MED | After `bake` moves unclaimed witnesses to warnings, the receipt says `Status : NO ATTACK FOUND WITHIN MODEL` and the warning is tagged `(warning · ✓ BAKED)`, even though a key-recovery attack was found | confirmed |
| AUD-EVAL-5 | INCOMPLETE-SILENT | LOW | `Bytes & Bytes` and `Bytes \| Bytes` silently left-pad unequal lengths, while `xor` rejects them | confirmed |
| AUD-CLI-2 | FAIL-OPEN | MED | `oven eval` and `oven attack` skip the pre-heat static gate: `eval` evaluates `a ^ k` as exponentiation (exit 0), and `attack` reports `NO WITNESS`, exit 0, on a file that `check`/`bake` reject as `✗ RAW` | confirmed |
| AUD-EVAL-7 | HARDCODED | LOW | An undeclared `Z_q` silently defaults to the Ristretto255/Ed25519 group order ℓ ≈ 2^252, with no warning | confirmed |
| AUD-DOC-1 | DRIFT | LOW | Doc/API drift: `GF(2^128)` (GHASH) advertised but n ≤ 64; documented `gf_mul(a,b,poly)` rejects 3 arguments; `DES.encrypt(key, block)` order in the docs is reversed; `AES_CBC_NoMAC` documented as "no padding" but applies PKCS#7 | confirmed |

---

## 2. Findings

### AUD-PRV-1 — `game_lower` conflates container and literal kinds; `by egg` proves type-distinct games equal
- **Class/Sev:** SOUND-FP, TYPE-ERASURE / CRITICAL
- **Where:** `compiler/crates/proofoven-prover/src/game_lower.rs:931-939, 989-991`
  ```rust
  Expr::Float(f) => CanonExpr::Str(format!("{f}")),
  Expr::Str(s) => CanonExpr::Str(s.clone()),
  Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => CanonExpr::Tuple(...)
  ```
- **Observed vs expected:** A game returning the list `[x, 1]` and a game returning the set `{x, 1}` are proven perfectly equal (`===`). They are distinguishable: when `x == 1`, the set has one element and the list has two. `oven check` itself treats these as different types (`Int[2]` vs `Set<Int>`, `E_TYPE_MISMATCH`). The same happens for `(x, 1.5)` vs `(x, "1.5")`. Ground truth is the textbook definition of perfect indistinguishability (identical output distributions; e.g. Bellare–Rogaway, "Code-based game-playing proofs", EUROCRYPT 2006).
- **Repro** (`/tmp/opencode/po-audit/prv/list_set_equiv.oven`):
  ```oven
  level L3
  module M(secparam lambda = 128):
    game GList:
      x <-$ Bits(8)
      return [x, 1]
    game GSet:
      x <-$ Bits(8)
      return {x, 1}
    theorem list_eq_set
      claim: GList === GSet
      bound: 0
    proof:
      GList ~> GSet by egg
  ```
  `oven --format plain bake --no-lean list_set_equiv.oven` →
  ```
  == ProofOven Bake [◌ PROOFED [315ms]] ==
    [◌ PROOFED] list_eq_set  claimed=`0`  summed=`0`  (bound valid)
      ✓ verified GList ~> GSet by egg | loss: 0
  ```
  exit 0. `str_float_equiv.oven` gives the same: `✓ verified GF ~> GS by egg | loss: 0`.
- **Control:** `list_vs_int_control.oven` (second element changed to `2`) → `🔥 BURNT … [E_PROVER_REWRITE_FAIL] direct game lowering failed to equate 'GTuple' and 'GList'`, exit 5.
- **Family:** the same `game_lower.rs` lowering of untyped `Bits`/`HexBytes` → `Str`; `BigInt` outside the i128 range → `Str(s)` (could collide with a string literal); `Stmt::Output`/`Stmt::Yield` → `Return` (`game_lower.rs:1069-1071`).
- **Fix:** give `CanonExpr` a distinct, typed constructor for every literal and container kind, and carry the type checker's types into the canonical form, so that equality of canonical forms implies equal values.

### AUD-PRV-2 — Assumption matching treats omitted parameters as a wildcard
- **Class/Sev:** SOUND-FP, NAME-BASED / CRITICAL
- **Where:** `compiler/crates/proofoven-prover/src/prover.rs:7384-7397`
  ```rust
  (Some(ap), Some(bp)) if !ap.is_empty() && !bp.is_empty() => ap == bp,
  _ => true,
  ```
  and `bound_algebra.rs:862-876` (`AdvKey::matches_claim`: if only one side has parentheses and the base names are equal, it returns `true`).
- **Observed vs expected:** The theorem assumes `DDH(G)`, but the reduction is declared `for DDH(H)` (a different group). The hop `by reduce DDH using R` is accepted, giving `✓ BAKED`, and `summed=Adv(DDH)` is considered to match `claimed=Adv(DDH(G))`. A reduction to DDH in group H says nothing about group G.
- **Repro:** `/tmp/opencode/po-audit/prv/elgamal_assump_mismatch.oven` (ElGamal over `G`; `reduction R(A) for DDH(H)`; `assuming DDH(G)`; `proof: by reduce DDH using R`; `refine … params: G = P256`). Full source is in the scratch file. Key lines:
  ```oven
    algebra G : PrimeOrderGroup(secparam = lambda)
    algebra H : PrimeOrderGroup(secparam = lambda)
    ...
    reduction R(A) for DDH(H):
    ...
    theorem elgamal_cpa
      assuming DDH(G)
      claim: MyElGamal is IND_CPA
      bound: Adv(DDH(G))
    proof:
      by reduce DDH using R
  ```
  `bake --no-lean` →
  ```
  == ProofOven Bake [✓ BAKED [211ms]] ==
    [✓ BAKED] elgamal_cpa  claimed=`Adv(DDH(G))`  summed=`Adv(DDH)`  (bound valid)
  ```
  exit 0.
- **Control:** hop written as `by reduce DDH(G) using R` → `[E_PROVER_REDUCTION_ENDPOINT_MISMATCH] reduction 'R' is declared for 'DDH(H)', not 'DDH(G)'`.
- **Family:** every caller of `assump_matches` (reduction header check at `prover.rs:3784`, assumption-cone checks, `synthesize_v3_for_theorem`) and `AdvKey::matches_claim` (bound comparison). The free-standing-game variant `reduce_mismatch_param.oven` also gives `◌ PROOFED`. A third instance is **case folding of the arguments**: `bound_algebra.rs:863` compares full names (parameters included) with `eq_ignore_ascii_case`. On the canonical V3 MAC, `bound: Adv(PRF(f)) + q_V / 2^128` (lowercase `f`, an undeclared identifier) → `✓ BAKED  claimed=Adv(PRF(f)) + … summed=Adv(PRF(F)) + … (bound valid)`. Control: variables are otherwise case-sensitive, so `Q_v / 2^128` → `🔥 BURNT E_LEAN_BOUND_MISMATCH`, and `assuming prf(F)` → `E_ADEQ_UNDECLARED_ASSUMPTION` (`/tmp/opencode/po-audit/w/c.oven` variants).
- **Fix:** resolve every assumption reference to a fully instantiated signature, using the theorem's `assuming` list to fill in omitted arguments. Compare base name and arguments exactly, and reject a reference that is ambiguous.

### AUD-PRV-3 — Claimed `negl(lambda)` dominates any fixed-denominator statistical term
- **Class/Sev:** SOUND-FP / CRITICAL
- **Where:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1609-1612`
  ```rust
  StatTerm::Negl(p) => p == pow2_sym || p == "lambda",
  ```
- **Observed vs expected:** A hop loss of `q / 2^20` is "covered" by a claimed `negl(lambda)`. The term `q/2^20` is not negligible in λ (for `q = 2^16` it is 1/16). The V3 statement printed afterwards drops the term altogether. (This is distinct from ES-14, which is about the *estimator* turning `negl` into λ bits; this is the prover's bound check `check_le`.)
- **Repro:** `/tmp/opencode/po-audit/prv/mac_bound_hidden_t0.oven`. This is the canonical PRF-MAC (`tests/phase11_slices234/prf_mac_euf_cma_v3.oven` shape) with:
  ```oven
      bound: Adv(PRF(F)) + q_V / 2^128 + negl(lambda)
    proof:
      by reduce PRF(F) using R_Mac | loss: Adv(PRF(F)) + q / 2^20
      by bad_event(forge_guess) | loss: q_V / 2^128
  ```
  `bake --no-lean --target-bits 0` →
  ```
  == ProofOven Bake [✓ BAKED [258ms]] ==
    [✓ BAKED] prf_mac_euf_cma  claimed=`Adv(PRF(F)) + q_V / 2^128 + negl(lambda)`  summed=`Adv(PRF(F)) + q / 2^20 + q_V / 2^128`  (bound valid)
  ```
- **Control:** without `+ negl(lambda)` (`mac_bound_hidden_ctl.oven`) → `🔥 BURNT … [E_LEAN_BOUND_MISMATCH] statistical term '1 * q / 2^20' is missing or exceeds claimed bound`, exit 5.
- **Family:** every `check_le` caller (`bound:`, `check_bound`, `bad_event using lemma`, `h_coeff`); the `p == pow2_sym` branch (`negl(20)` covers `/2^20`).
- **Fix:** `negl(λ)` may only absorb terms whose exponent depends on λ and whose numerator is polynomial in declared query bounds. Better still, refuse to compare concrete bounds against `negl`: it is an asymptotic statement and is not a concrete bound.

### AUD-PRV-4 — `(a*b)^k` is normalized to `a*b^k` in bound comparison
- **Class/Sev:** SOUND-FP / CRITICAL
- **Where:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:2245-2263`
  ```rust
  let base_str = if terms.len() == 1 { terms[0].clone() } else { format!("({})", terms.join(" + ")) };
  ```
  When the single term is the product `q * delta`, it is not parenthesized, so `(q*delta)^2` becomes the string `q * delta^2`.
- **Observed vs expected:** A hop loss of `Adv(DDH(G)) + (q*delta)^2/2^lambda` is accepted under a claimed bound of `Adv(DDH(G)) + q*delta^2/2^lambda`. These differ by a factor of `q`: with `q = 4096`, `delta = 4`, the loss term is `2^28/2^λ` and the claimed term is `2^16/2^λ`.
- **Repro:** `/tmp/opencode/po-audit/prv/paren_lemma_only.oven` (the ElGamal `Real_EG`/`H_Blind`/`Ideal_EG` games from `examples/12_ind_cpa_game_elgamal.oven`, as a `lemma`):
  ```oven
    lemma paren_lemma
      assuming DDH(G)
      claim: Real_EG ~=_c Ideal_EG
      bound: Adv(DDH(G)) + q * delta^2 / 2^lambda
    proof:
      Real_EG
        ~> H_Blind  by egg | loss: 0
        ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G)) + (q * delta)^2 / 2^lambda
  ```
  `bake --no-lean` →
  ```
  == ProofOven Bake [◌ PROOFED [163ms]] ==
    [◌ PROOFED] paren_lemma  claimed=`Adv(DDH(G)) + q * delta^2 / 2^lambda`  summed=`Adv(DDH(G)) + q * delta^2 / 2^lambda`  (bound valid)
      ✓ verified H_Blind ~> Ideal_EG by reduce | loss: Adv(DDH(G)) + q * delta^2 / 2^lambda
  ```
  The displayed loss has already lost the parentheses that are in the source.
- **Control:** `bound_paren_control.oven`, which compares against a bound that is too small by a constant factor, gives `(bound INVALID)` / `E_LEAN_BOUND_MISMATCH`.
- **Family:** any bound compared by its formatted string (`normalize_numer_expr`), including `bad_event`, `h_coeff` and `check_bound`. The V1 certificate carries the same malformed string. Display instance: source `bound: Adv(PRF(F)) + q_V / (2^128 * q_T)` is printed as `claimed=`Adv(PRF(F)) + q_V / 2^128 * q_T`` (sed variants of the canonical MAC, written to `/tmp/opencode/po-audit/w7/p.oven`), which reads as a value q_T² times larger. In that case the comparison itself was correct: it was rejected against `q_T * q_V / 2^128`.
- **Fix:** represent numerators as structured polynomials (a monomial map with exponents) and compare them algebraically, never as formatted strings.

### AUD-PRV-5 — V3 Slice-2 MAC reduction body is not checked; source binding cannot see edits to it
- **Class/Sev:** SELF-ASSERTED, SOUND-FP / CRITICAL (related to the known "Slice 2 lowers any 2-arg call to PrfEval", but this is a different defect: the *reduction* is never lowered at all)
- **Where:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:582-599` (the freshness check):
  ```rust
  Expr::Unary { op: UnaryOp::Not, expr: inner } => matches!(inner.node, Expr::Binary { op: BinOp::In, .. }),
  ```
  The whole reduction contributes a single boolean, `checks_fresh_msg`. `bake.rs:8069-8205` (`check_cert_v3_source_binding`) compares only `rust_accepted` and `core_blake3`.
- **Repro:** `/tmp/opencode/po-audit/prv/mac_mut_reduction.oven` is identical to `tests/phase11_slices234/prf_mac_euf_cma_v3.oven` except that the reduction ends `return not (m in Q)` instead of `return t == f(m) and not (m in Q)`.
  ```
  $ oven --format plain bake --no-lean mac_mut_reduction.oven
  == ProofOven Bake [✓ BAKED [252ms]] ==
  $ oven --format plain bake --no-lean --emit-cert mac_orig.json tests/phase11_slices234/prf_mac_euf_cma_v3.oven
  $ oven --format plain verify-cert --rust --source mac_mut_reduction.oven mac_orig.json
  == ProofOven Verify-Cert V3 (Rust-Checked: proofoven-certcheck) [✓ ACCEPTED] ==
  Source   mac_mut_reduction.oven (✓ recompiled CoreV3 digest matched)
  ```
  Both certificates have `core_blake3 = 15b76bb1…f018`.
- **Control:** `return false` → `◔ UNDERBAKED … checks_fresh_msg = false`.
- **Expected:** the PRF→MAC reduction must actually use the oracle (`t == f(m)`), as in the standard PRF-MAC proof (Katz–Lindell, *Introduction to Modern Cryptography*, 2nd ed., Thm 4.6). A reduction that ignores `f` has no link to PRF security.
- **Family:** the `And` case returns true if *either* conjunct matches; `fresh_vars` is never consulted, so `not (dummy in Q)` also passes. `mac_no_badevent.oven` (the `bad_event` hop removed) also verifies against `mac_orig.json`.
- **Lean kernel (Round 12):** the kernel trusts the lowering's boolean. `lean/ProofOven/Kernel/CoreV3Mac.lean:855-862`: `checkEufCmaCertV3` requires `cert.checksFreshMsg` (a field written by the Rust syntactic check), and `checkEufCmaCertV3_sound` (`:875`) is stated over `cert.toScheme` with no reduction term at all. `bake --certify-both prv/mac_mut_reduction.oven` → `✓ BAKED`, "Dual-Certified (Rust + Lean 4)", exit 0.
- **Fix:** lower the reduction body into CoreV3 and certify it as a term, include its digest in `core_blake3`, and have `--source` compare the full lowered term.

### AUD-PRV-6 — V3 Slice-2/3/4 resolve the first same-named scheme in the file (broader than the known Slice-1/V1 shadowing)
- **Class/Sev:** NAME-BASED, SOUND-FP / CRITICAL
- **Where:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:802-805` (also `1694-1715`, `1977`, `2256`):
  ```rust
  TopDecl::Scheme { name, body, .. } if name == &claim.scheme_name => Some(body.as_slice()),
  ```
  This is a `find_map` over `flatten_top_decls` across all modules.
- **Repro:** `/tmp/opencode/po-audit/prv/shadow_mac_ab.oven` has module `A` with a correct PRF-MAC `S`, and module `B` with `S` whose `verify` is `return true`, plus the theorem `claim: S is EUF_CMA` (inside `B`).
  ```
  == ProofOven Bake [✓ BAKED [181ms]] ==
    [✓ BAKED] t  claimed=`Adv(PRF(F)) + q_V / 2^128`  ...  (bound valid)
  [W_SCHEME_UNUSED_PARAM] (warning · ✓ BAKED) scheme 'S': required parameter `k` in `verify` is never referenced
  ```
  The warning itself shows that the theorem's `S` is the broken one.
- **Control:** same file with the modules swapped (`shadow_mac_ba.oven`) → `◔ UNDERBAKED … verify_expr must be canonical EqTag(...), found ConstTag(1)`, exit 3.
- **Ground truth:** `verify = true` accepts every forgery, so EUF-CMA advantage is 1.
- **Family:** the same `find_map`-by-name lookup in `certcheck_v3_slices234.rs:802-805` (schemes), `:1694-1715` (functionality/protocol/simulator for Slice 3), `:1977` and `:2256` (Slice 4 scheme/reductions).
- **Why broader:** §4 lists the shadowing bug for "V3 Slice 1 & V1" only. Here it is Slices 2/3/4 (schemes, functionalities, protocols, simulators), and it ends in `✓ BAKED`.
- **Fix:** bind the lowering to the exact resolved `TopDecl` id from the IR, not to a fresh name lookup.

### AUD-CLI-1 — One V3 theorem disables V1 certcheck for every other theorem in the file
- **Class/Sev:** FAIL-OPEN / CRITICAL
- **Where:** `compiler/crates/proofoven-cli/src/bake.rs:3574-3578`
  ```rust
  if !opts.cert_v2 && prover_report.theorems.iter().any(theorem_targets_v3) {
      return certify_prover_report_v3(ir, prover_report, eff_level, stem, opts);
  }
  ```
  and `bake.rs:2831-2835`, where non-V3 theorems are simply `continue`d past.
- **Repro:**
  ```
  $ oven --format plain bake --no-lean /tmp/opencode/po-audit/prv/direct_only.oven
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [161ms]] ==
  [E_CERT_REDUCTION_ENDPOINT_INVALID] ... certcheck rejected certificate #0 (`direct_thm`): ... rule `rw_gexp_mul` failed to apply
  (exit 5)
  $ oven --format plain bake --no-lean /tmp/opencode/po-audit/prv/mixed_direct_v3.oven     # same theorem + unrelated V3 PRF-MAC theorem
  == ProofOven Bake [◌ PROOFED [228ms]] ==
    [◌ PROOFED] direct_thm  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
  (exit 0)
  ```
  The second repro (`mixed_v3_skips_v1.oven` vs `mixed_v1_only.oven`) turns `E_CERT_BOUND_EXCEEDED` `🔥 BURNT` into `◌ PROOFED` the same way.
- **Control:** the first command above (`direct_only.oven`, the same theorem without the V3 neighbour) is the control: V1 certcheck runs and rejects it.
- **Expected:** a file verdict is the meet of its theorems' verdicts. Adding an unrelated, independently valid theorem must not upgrade another theorem whose certificate is rejected.
- **Family:** `bake.rs:2831-2835` (per-theorem `continue` for non-V3 theorems inside the V3 path) and every Stage-4 consumer of `certify_prover_report_v3` (receipt, JSON verdict, `--emit-cert`).
- **Fix:** route certification per theorem. Every non-V3 theorem still goes through V1 certcheck, and its result feeds into the file verdict.

### AUD-EST-4 — `refine profile:` overrides the module's `secparam`, so the estimate describes a different instance from the one certified and executed
- **Class/Sev:** SOUND-FP, HARDCODED / CRITICAL (gives `✓ BAKED` + `MEETS TARGET` for a 40-bit MAC)
- **Where:** `compiler/crates/proofoven-prover/src/estimator.rs:179-181`
  ```rust
  "lambda" if self.lambda.is_none() => self.lambda = v,
  "delta" if self.delta.is_none() => self.delta = v,
  ```
  The profile is filled in first, so the module default is ignored whenever the profile sets `lambda`. Module instantiation is not supported (`E_MODULE_INSTANTIATION_UNSUPPORTED`), so the runtime, the V3 certificate and the attack engine all keep using the declared `lambda = 40`. No diagnostic is emitted.
- **Repro:** `/tmp/opencode/po-audit/me2/mac40.oven`, which is `tests/phase11_slices234/prf_mac_euf_cma_v3.oven` with these changes:
  ```
  sed 's/secparam lambda = 128/secparam lambda = 40/; s/Bits(128)/Bits(lambda)/g; s#q_V / 2^128#q_V / 2^lambda#g; s/profile: q_T = 16, q_V = 16/profile: lambda = 256, q_T = 16, q_V = 16/'
  ```
  `oven --format plain bake --no-lean mac40.oven` →
  ```
  == ProofOven Bake [✓ BAKED [282ms]] ==
    [✓ BAKED] prf_mac_euf_cma  claimed=`Adv(PRF(F)) + q_V / 2^lambda`  summed=`Adv(PRF(F)) + q_V / 2^lambda`  (bound valid)
    Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^40
    Provable: 252.0 b  ·  Target: 124.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: LinearStat/q_V / 2^lambda
  ```
  exit 0. Runtime key width: `oven eval mac40.oven "kb()"` (where `kb` returns `len(PrfMac.keygen())*8`) → `40`.
- **Control:** the same scheme with literal `Bits(40)` / `2^40` (`mac40_lit.oven`) → `⚠ BURNT (WEAK) … provable 36.0 b < target 124.0 b`, exit 4. The free-standing-game version (`sp.oven`: `secparam lambda = 40`, `bound: 1/2^lambda`, `profile: lambda = 256`) gives `Provable: 256.0 b`, versus `40.0 b` without the profile line (`sp2.oven`).
- **Ground truth:** the printed certified statement itself gives 16/2^40 = 2^-36, i.e. 36 bits. A generic tag-guessing forger also wins with probability 2^-40 per verification query (Katz–Lindell, Thm 4.6 bound).
- **Family:** the same `is_none()` precedence applies to `delta`. The keyspace check (ES-09) is also bypassed this way, since the 40-bit key is never flagged. A second instance is the group declaration: `examples/12_ind_cpa_game_elgamal.oven` with `algebra G : PrimeOrderGroup(secparam = 32)` (and its existing `params: G = P256`) → `◌ PROOFED`, `DDH(G) PollardRho/GGM(P-256) 128.0 / 0.0 ✓ OK`, with no conflict diagnostic (`/tmp/opencode/po-audit/r3/eg32.oven`). The theorem's `Bits(lambda)` widths are evaluated at 40 everywhere except in the estimator.
- **Fix:** profile values must agree with the declared `secparam`/module parameters, or be rejected (`E_REFINE_PARAM_CONFLICT`). Alternatively, instantiate the module at the profile value and re-run checking, certification and falsification at that instance. The estimator must use the same parameter environment as the certificate (here the certified statement already contains the concrete `2^40`).

### AUD-THR-1 — `threat … unbounded` adversary class is ignored
- **Class/Sev:** LABEL-ONLY, SOUND-FP / HIGH
- **Where:** `compiler/crates/proofoven-ir/src/threat.rs:1140` (`"unbounded" => Some(AdversaryClass::Unbounded)`). Grepping the workspace (excluding tests) finds no other use of `AdversaryClass::Unbounded`. `AdversaryClass::Qpt` *is* used (`threat.rs:1460`).
- **Repro:** `/tmp/opencode/po-audit/me2/th_unb.oven` is the canonical PRF-MAC with `threat chosen-message adversary (PPT)` replaced by `threat unbounded adversary`:
  ```
  == ProofOven Bake [✓ BAKED [286ms]] ==
    [✓ BAKED] prf_mac_euf_cma  claimed=`Adv(PRF(F)) + q_V / 2^128`  ...  (bound valid)
  prf_mac_euf_cma  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
  ```
  exit 0. `threat passive eavesdropper` also bakes `✓ BAKED` for an EUF-**CMA** claim.
- **Control:** `(QPT)` → `⚠ BURNT (WEAK) … Provable: 62.0 b` (the quantum class is applied). An unknown token such as `known-message adversary` → `E_THREAT_INVALID`.
- **Expected:** an unbounded adversary breaks any PRF, so a PRF-based bound gives no security against it and 128-bit "MEETS TARGET" is false. A statistical regime (`~=_s`) with computational assumptions already raises `E_PROVER_STAT_COMPUTATIONAL_ASSUMP` (`prover.rs:1951`); the same rule should apply when the threat's adversary class is `unbounded`. Likewise, a threat that is weaker than the notion (eavesdropper for EUF-CMA) should be rejected or should weaken the stated notion.
- **Certificate binding:** the V3 certificate does not contain the threat. A certificate emitted from the PPT source (`oven bake --emit-cert orig.json tests/phase11_slices234/prf_mac_euf_cma_v3.oven`) is `✓ ACCEPTED` by `verify-cert --rust --source c6.oven orig.json` where `c6.oven` says `threat unbounded adversary`. Controls: renaming the theorem or scheme, changing the notion to `sUF_CMA`, changing the refine target or `q_V`, and setting `secparam` to 40 are all rejected with `E_CERT_SOURCE_MISMATCH`.
- **Family:** `threat passive eavesdropper` on an EUF-CMA claim (above); the certificate digest omits the threat (above); `AdversaryClass::Unbounded` has no consumer anywhere outside `threat.rs:1140`.
- **Fix:** derive the allowed assumption regime from the parsed adversary class, check threat/notion consistency (the documented purpose of the structured threat grammar), and include the normalized threat in the certificate digest.

### AUD-CA-2 — No generic output-width bound or collision search for `Hash` / `CR`
- **Class/Sev:** INCOMPLETE-SILENT, SOUND-FP / HIGH (conditional result, but the estimator shows `128 b ✓` and the falsifier claims coverage)
- **Where (read-only, absence):** the estimator derives `CR` bits only from the named assumption/primitive (`compiler/crates/proofoven-prover/src/estimator.rs`, statistical/assumption terms at `:1129-1370`), never from the scheme's declared output width. The only width-based cap is the ES-09 keyspace check. Grepping `proofoven-cryptanalysis/src` finds no birthday/collision search for user-defined `Hash` kinds.
- **Repro** (`/tmp/opencode/po-audit/me2/h16.oven`):
  ```oven
  level L1

  scheme H16 is Hash:
    hash(m: Bytes) -> Bits(16):
      d = SHA256(m)
      return d[0..2]

  theorem t
    claim: H16 is CR
    bound: 2^-128
  proof:
    by admit("assume CR") | loss: 2^-128
  ```
  `check` → 0 errors; `attack` → `== ProofOven Attack [NO WITNESS [235ms]] ==`; `bake --no-lean` → `◐ PAR-BAKED … Provable: 128.0 b · Target: 128.0 b`, exit 0.
- **Ground truth:** a birthday search over 2^16 outputs needs about 2^8 evaluations. A Python search over 4-byte counters found `0000016f`/`000001bb` (both `f8d2`), and ProofOven confirms it: `oven eval h16.oven 'H16.hash(hex"0000016f") == H16.hash(hex"000001bb")'` → `true`, with `H16.hash(hex"0000016f")` → `0xf8d2`. Generic collision bound: ≈ q²/2^(n+1) (e.g. Boneh–Shoup, *A Graduate Course in Applied Cryptography*, §8.3, birthday attack).
- **Family:** the same gap applies to MAC tag width when no V3 certificate is involved (V3 Slice 2 does catch a 16-bit tag: `tag16.oven` → `◔ UNDERBAKED … claimed guessing bound … is sm[aller]`). In both cases the generic width-based bound is missing from the estimator and from the L1 falsifier.
- **Control:** the V3 Slice-2 path does apply a width bound (`tag16.oven` → `◔ UNDERBAKED`), as noted under Family.
- **Extreme instance:** a *constant* hash (`/tmp/opencode/po-audit/w8/fakesha.oven`: user `fn SHA256` returning `hex"00"`), where *every* pair of inputs collides, also gets `oven attack` → `NO WITNESS` (see AUD-EST-8 for the estimator side).
- **Fix:** for every claim, use the generic attacks given by the declared widths as an upper bound on bit security: `CR` ≤ n/2 from the hash output width, forgery ≤ tag width, key recovery ≤ key width (ES-09 already does the last of these). Add a bounded birthday-collision search for `Hash` kinds with small outputs to the L1 falsifier.

### AUD-EVAL-6 — `-> Bits(8)` return is special-cased as `Byte`; the resulting runtime error becomes a "verified" `🔥 BURNT`
- **Class/Sev:** SOUND-FN, TYPE-ERASURE / HIGH
- **Where:** `compiler/crates/proofoven-eval/src/eval.rs:8735-8741` (`is_scalar_byte_type_with_aliases` treats `Bits(Some(Int(8)))` as a scalar byte), `eval.rs:8789-8791` (`coerce_for_type_expr` → `Value::Byte(val.as_u8()?)`), and `value.rs:252-273` (`as_u8`: rejects `Bytes`; *reduces* Int/BigInt/ModInt mod 256 silently).
- **Repro:** width sweep, `fn f(d: Bytes) -> Bits(w): return d` called with `hex"6e"` (`check`: 0 errors for every `w`):
  ```
  Bits(1)   <- hex"6e"  => 0x6e
  Bits(7)   <- hex"6e"  => 0x6e
  Bits(8)   <- hex"6e"  => error: expected Byte/Int, got Bytes
  Bits(9)   <- hex"6e"  => 0x6e
  Bits(16)  <- hex"6e0011223344" => 0x6e0011223344
  ```
  Verdict impact: `/tmp/opencode/po-audit/me2/h8.oven`
  ```oven
  level L2
  scheme H8 is Hash:
    hash(m: Bytes) -> Bits(8):
      d = SHA256(m)
      return d[0 : 8]
  theorem t
    claim: H8 is CR
    bound: 2^-128
  proof:
    by admit("assume") | loss: 2^-128
  ```
  `bake --no-lean` →
  ```
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [244ms]] ==
  Defect #1 · [E_SCHEME_ROUNDTRIP_FAILED] SchemeCorrectnessFailure · target `H8` · ✓ VERIFIED (re-executed)
    Summary: E_SCHEME_ROUNDTRIP_FAILED: H8 round-trip check failed on trial 1 (...): expected Byte/Int, got Bytes | m = 0x83f2…
    Goal: SoundnessBreak · Access: ChosenPlaintext · Queries: 1
    Code: E_SCHEME_ROUNDTRIP_FAILED · ... · Advantage: 1.0000 (bound: 0.0000)
  ```
  exit 5. The hash is deterministic and correct (the Hash contract only requires that repeated calls agree). The expression `SHA256(hex"00")[0 : 8]` evaluates fine inline (`0x6e`).
- **Control:** in the width sweep above, `Bits(7)`, `Bits(9)` and `Bits(16)` accept the same value. Only `Bits(8)` fails.
- **Family:** every `Bits(8)` return or parameter boundary that goes through `coerce_for_type_expr` (`eval.rs:8789-8791`); every caller of `as_u8` (`value.rs:252-273`), which reduces mod 256; and every property runner that maps evaluator errors to `✓ VERIFIED` witnesses (round-trip/determinism checks in `bake`).
- **Also:** a `Bits(8)` parameter silently accepts a `Z(7)` element (`f(Z(7)(6)*Z(7)(5))` → `0x02`), because `as_u8` reduces `ModInt` mod 256.
- **Expected:** `Bits(8)` should behave like every other `Bits(n)` (and like the canonical `Byte` the docs say it equals: `Bytes -> Byte` *is* rejected statically with `E_TYPE_MISMATCH`). More importantly, an evaluator type error is not a correctness counterexample and must not be shown as "✓ VERIFIED (re-executed)" with Advantage 1.0.
- **Fix:** classify property outcomes as `mismatch` (a real counterexample) vs `evaluator error` (UNDERBAKED / internal), and only the former may burn. Give `Bits(8)` the same width check as other `Bits(n)` (reject width mismatches consistently); `as_u8` must not reduce mod 256.

### AUD-CA-3 — Randomness entropy size is ignored by the determinism/nonce checks
- **Class/Sev:** NAME-BASED (presence of `<-$`), INCOMPLETE-SILENT / MED. This is related to SC-04 (an irrelevant `<-$` silences the warning), but here the randomness *does* flow into the ciphertext; it is just 1–8 bits.
- **Where:** `compiler/crates/proofoven-ir/src/schemes.rs:3500-3529` (`W_SCHEME_DETERMINISTIC_ENCRYPT`: checks only that *some* sampled value flows into the ciphertext, not its width).
- **Repro:** `/tmp/opencode/po-audit/me2/gcm.oven` is a `SymEnc` whose encrypt draws `n <-$ Bits(8)` and uses `nonce = hex"0000000000000000000000" || bits(int(n), 8)` with `AES_GCM.encrypt(k, nonce, "", m)`, and claims `IND_CPA` with `bound: 2^-100`. `check` → `0 error(s), 0 warning(s)`; `test` → `✓ PASS`; `attack` → `NO WITNESS`; `bake --target-bits 0` → `◐ PAR-BAKED`. The 1-bit-IV variant (`ctr1.oven`: `r <-$ Bits(1)`, pad `HMAC_SHA256(k, r)`) gives the same result.
- **Control:** a constant nonce (`gcm0.oven`) → `W_SCHEME_DETERMINISTIC_ENCRYPT`.
- **Ground truth:** with an 8-bit nonce, a collision is expected after about 2^4 encryptions (birthday bound). A GCM nonce repeat reveals the XOR of plaintexts and the GHASH key (Joux, "Authentication failures in NIST version of GCM", 2006). For the 1-bit IV, an IND-CPA adversary that queries `m0` a few times sees the challenge's IV repeated with probability ≥ 1/2, giving advantage ≥ 1/2.
- **Family:** the same presence-only test covers nonces for `AES_GCM`/`ChaCha20_Poly1305`/CTR-style constructions and IVs for CBC. The attack engine's nonce-reuse detector (`proofoven-cryptanalysis/src/proto_falsify.rs:1936` `detect_nonce_reuse_in_fn`, `:2149` for scenarios) looks for syntactic reuse and did not flag the sampled 8-bit nonce (`attack gcm.oven` → `NO WITNESS`). See also AUD-CA-5.
- **Fix:** compute the min-entropy of the randomness that reaches the ciphertext (from sampled widths) and warn or fail when `q²/2^H` exceeds the claimed bound; add a bounded nonce-collision falsifier.

### AUD-DOC-2 — Shipped examples contradict their `Expected:` verdicts; a true perfect-secrecy claim burns
- **Class/Sev:** DRIFT, SOUND-FN / MED
- **Repro:** `oven --format plain bake --no-lean examples/<f>` compared with each file's own `Expected:` header:
  ```
  15_scheme_security_notions.oven | Expected: `🔥 BURNT` | actual [○ NO CLAIMS
  17_perfect_secrecy.oven         | Expected: `◐ PAR-BAKED` | actual [🔥 BURNT
  ```
  For example 17:
  ```
  [🔥 BURNT] shamir_2_of_5_privacy  claimed=`0`  summed=`0`  (bound valid)
  [E_PROVER_PERF_NONZERO_BOUND] (error · 🔥 BURNT) perfect indistinguishability claim (`===`) in 'shamir_2_of_5_privacy' only accepts AST/rule-replay tactics (`egg` / `canonicalize`); found `stat_tvd`
  ```
- **Where:** `compiler/crates/proofoven-prover/src/prover.rs:1860-1900`: `E_PROVER_PERF_NONZERO_BOUND` is emitted with `OvenVerdict::Burnt` both for nonzero bounds *and* for `bad_perf_tactics` (a tactic-class restriction). Headers: `examples/15_scheme_security_notions.oven` and `examples/17_perfect_secrecy.oven` (`Expected:` comment lines).
- **Control:** the other 20 `examples/*.oven` match their `Expected:` headers (sweep in §3).
- **Family:** the same three `OvenVerdict::Burnt` emissions at `prover.rs:1867/1881/1896`; any other tactic/regime-misuse diagnostic mapped to `Burnt`.
- **Expected:** Shamir t-of-n sharing is perfectly private for any t−1 shares (Shamir, CACM 1979), so `🔥 BURNT` ("broken") is the wrong verdict class for a disallowed tactic. It should be an error or UNDERBAKED, not a falsification. Example 15's header still describes the pre-VD-08 "default notion" behaviour.
- **Fix:** map tactic/regime misuse to `◔ UNDERBAKED` / `✗ RAW`, and reserve `🔥 BURNT` for counterexamples or bound violations. Run every example's `Expected:` header as a CI assertion.

### AUD-EVAL-7 — Undeclared `Z_q` silently uses the Ristretto255 order (LOW)
- **Where:** `compiler/crates/proofoven-eval/src/stdlib/mod.rs:1176`: `env.insert("Z_q", make_domain("Z_q", Some(crypto::ristretto_order())))`.
- **Repro:** `fn main(): xs = [ int(<-$ Z_q) | _ in 0..2000 ]; print(max(xs))` → `check` 0 errors; output `7226776820822277545963452383814573257742026422464532766989650730332139003452` (< ℓ = 2^252 + 27742317777372353535851937790883648493 = 7237005577332262213973186563042994240857116359379907606001950938285454250989).
- **Control:** the bare generator `g` in the same position → `E_NAME_UNDEFINED` (`/tmp/opencode/po-audit/w/g.oven`).
- **Expected:** `Z_q` is the scalar ring of a declared group (`algebra G : PrimeOrderGroup`). Without one, `q` is undefined, so the user gets a silently chosen 252-bit modulus.
- **Family:** `stdlib/mod.rs:1177-1178`: `Z_p` and `F_p` are likewise pre-bound to `default_field_prime()` (the 256-bit default field prime) with no declaration.
- **Fix:** without an in-scope group/algebra, `Z_q` should be `E_NAME_UNDEFINED` (as the bare generator `g` already is), or at least emit a warning naming the default.

### AUD-PRV-7 — Game lowering erases sampling-distribution parameters
- **Class/Sev:** SOUND-FP, TYPE-ERASURE / CRITICAL. This is distinct from AUD-PRV-1 (literals). It is **broader than** the known "`game_lower` … erases widths to `"BitVec"`": `Bits(8)` vs `Bits(16)` *is* distinguished, while the erased parameters here are mostly not widths (range bounds, set contents, `Z(n)` modulus in call form, `bernoulli` p, `cbd` η, `discrete_gauss` σ). The `Byte[16]` vs `Byte[32]` row alone is arguably inside the known width item.
- **Where:** `compiler/crates/proofoven-prover/src/game_lower.rs:2486-2523`
  ```rust
  fn normalize_canon_dist(dist: &CanonExpr) -> String {
      ...
      if low == "uniform" { return args.first().map(normalize_canon_dist).unwrap_or_else(|| "BitVec".to_string()); }
      ...
          } else {
              callee.clone()          // bernoulli / cbd / discrete_gauss / Z: arguments dropped
          }
      ...
      _ => "BitVec".to_string(),      // ranges, set literals, arrays (Byte[16]) all become "BitVec"
  ```
- **Repro template** (`/tmp/opencode/po-audit/r3/<id>.oven`):
  ```oven
  level L3
  module M(secparam lambda = 128):
    game A:
      k <-$ <DIST_A>
      return k
    game B:
      k <-$ <DIST_B>
      return k
    theorem t
      claim: A === B
      bound: 0
    proof:
      A ~> B by egg
  ```
  `oven --format plain bake --no-lean <id>.oven`:
  ```
  u1  uniform(0..2)        vs uniform(0..1000)      => == ProofOven Bake [◌ PROOFED [238ms]] ==
  u2  uniform(0..2)        vs uniform(5..7)         => == ProofOven Bake [◌ PROOFED [232ms]] ==
  z1  Z(5)                 vs Z(7)                  => == ProofOven Bake [◌ PROOFED [235ms]] ==
  z3  uniform(Z(5))        vs uniform(Z(7))         => == ProofOven Bake [◌ PROOFED [227ms]] ==
  s1  {0, 1}               vs {0, 1, 2}             => == ProofOven Bake [◌ PROOFED [226ms]] ==
  b1  bernoulli(0.5)       vs bernoulli(0.1)        => == ProofOven Bake [◌ PROOFED [227ms]] ==
  by1 Byte[16]             vs Byte[32]              => == ProofOven Bake [◌ PROOFED [228ms]] ==
  cb  cbd(2)               vs cbd(3)                => == ProofOven Bake [◌ PROOFED [257ms]] ==
  dg  discrete_gauss(3.0)  vs discrete_gauss(30.0)  => == ProofOven Bake [◌ PROOFED [241ms]] ==
  ```
  The two-line `uniform(0..2)` vs `uniform(0..3)` case (`rangeu.oven`) prints `✓ verified A ~> B by egg | loss: 0`, exit 0.
- **Controls (correctly rejected):** `Bits(8)` vs `Bits(16)` → `🔥 BURNT E_PROVER_REWRITE_FAIL`; `Z_5` vs `Z_7`, `Bits(lambda)` vs `Bits(lambda+1)`, and `Bool` vs `Bits(1)` → fail-closed `E_PROVER_UNCHECKED_TACTIC`.
- **Ground truth:** for example, TVD(U{0,1}, U{0,1,2}) = 1/3, and TVD(Bern(½), Bern(0.1)) = 0.4. Perfect equivalence (`===`) requires identical distributions.
- **Crypto impact:** "noise vs bigger noise" (`cbd(2)` vs `cbd(3)`, `discrete_gauss(3)` vs `discrete_gauss(30)`) is exactly the kind of hop that lattice proofs (noise flooding, Rényi/TVD arguments) must justify. Here it is closed with zero loss. A chained attempt (`prf_chain.oven`: reduce hop then `egg` to a `uniform(0..2)` mask) was stopped by the symbolic-width guard, so exploiting it needs both sides in an erased form. The equivalence proof itself is still false.
- **Family:** every consumer of `normalize_canon_dist`/`normalize_sample_dist` (`egg`, `canonicalize`, reduction-endpoint matching, V1 certificate emission, which re-checked these as valid). An extreme instance: a game sampling from the **empty** range `uniform(5..2)` (a runtime error: `cannot sample from empty range 5..2`) is proven `=== uniform(0..2)` → `◌ PROOFED` (`/tmp/opencode/po-audit/w8/emp.oven`). By contrast `bernoulli(1.5)`, `discrete_gauss(-1.0)` and `Z(0)` fail closed (`E_PROVER_UNCHECKED_TACTIC`).
- **Fix:** represent a distribution as a typed term with all its parameters (`Uniform(Range(lo,hi))`, `Uniform(ZMod q)`, `Bernoulli(p)`, `CBD(η)`, `DGauss(σ, c)`, `Uniform(Array(T, n))`, `Uniform(Set{…})`). Make the default arm fail closed (an unknown distribution is never equal to anything but itself, syntactically including its arguments).

### AUD-PRV-8 — `check_le` rejects true-but-looser bounds; a tighter `bad_event` lemma burns with a false message
- **Class/Sev:** SOUND-FN / HIGH (false `🔥 BURNT` on valid proofs)
- **Where:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1508` (`pub fn check_le`, term-by-term structural match) and `prover.rs:4320-4330`:
  ```rust
  let mms = lem_b.check_le(exp_b);
  if !mms.is_empty() { ... "bad_event loss '{}' is below justification lemma '{}' bound '{}'" ...
  ```
- **Repro 1** (canonical PRF-MAC `tests/phase11_slices234/prf_mac_euf_cma_v3.oven`, only the `bound:` line changed; `bake --no-lean --target-bits 0`):
  ```
  Adv(PRF(F)) + q_V / 2^64     => 🔥 BURNT  [E_LEAN_BOUND_MISMATCH] statistical term '1 * q_V / 2^128' is missing or exceeds claimed bound
  Adv(PRF(F)) + q_V / 2^127    => 🔥 BURNT  (same)
  Adv(PRF(F)) + q_V^2 / 2^128  => 🔥 BURNT  (same)
  Adv(PRF(F)) + 1 / 2^100      => 🔥 BURNT  (same)
  2 * Adv(PRF(F)) + q_V / 2^128 => ✓ BAKED   (control: a coefficient-looser bound works)
  ```
  For q_V ≥ 1, q_V/2^128 ≤ q_V/2^64 ≤ q_V²/2^64, so every claimed bound above is implied by the proof.
- **Repro 2** (`/tmp/opencode/po-audit/r3/mac_lemma_l2.oven`: the same MAC at `level L2`, plus `lemma guess_bound … bound: <LB>` and `by bad_event(forge_guess) using guess_bound | loss: q_V / 2^128`):
  ```
  lemma bound q_V / 2^256    loss q_V/2^128 => 🔥 BURNT [E_LEAN_BOUND_MISMATCH] bad_event loss 'q_V / 2^128' is below justification lemma 'guess_bound' bound 'q_V / 2^256'
  lemma bound q_V / 2^64     loss q_V/2^128 => 🔥 BURNT (same message; this direction *should* be rejected)
  lemma bound q_V / 2^128    loss q_V/2^128 => ◐ PAR-BAKED
  ```
  Only exact equality is accepted. In the first line the message itself is false: 2^-128 > 2^-256, so the loss is *not* below the lemma bound.
- **Expected/ground truth:** a claimed bound B is valid when the proven bound P satisfies P ≤ B pointwise. For q_V ≥ 1 and k ≤ 128, q_V/2^128 ≤ q_V/2^k ≤ q_V²/2^k. A justification lemma bounding Pr[bad] by L ≤ loss justifies the loss.
- **Family:** every `check_le` caller: the claimed-bound check, `bad_event … using` (`prover.rs:4324`), `check_bound`, `h_coeff`. The same quantity written two ways also burns: `bound: … + q_V / 2^128` with hop `loss: q_V / 2^2^7` → `🔥 BURNT (bound INVALID)`, although 2^2^7 = 2^128 (the evaluator gives `2^2^3` → `256`, right-associative). A self-referencing hop (`using prf_mac_euf_cma` inside that theorem, `/tmp/opencode/po-audit/w/self.oven`) is also rejected through this message rather than through a cycle diagnostic.
- **Fix:** decide `≤` between bounds as an inequality over monotone polynomial/exponential terms, using a sound partial order: compare exponents of 2 and polynomial degrees in the query variables, assuming query bounds ≥ 1. Return "unknown" (UNDERBAKED, not BURNT) when the order cannot be decided. Reserve `🔥 BURNT` for real counterexamples.

### AUD-CA-4 — The falsifier rounds decimal bounds to 10^-6 and fabricates "verified" TVD counterexamples
- **Class/Sev:** SOUND-FN, SELF-ASSERTED / HIGH (a mechanism separate from AUD-CA-1, which is about missed coverage)
- **Where:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:499-507`
  ```rust
  Expr::Float(f) if *f >= 0.0 && f.is_finite() => {
      let scaled = (*f * 1_000_000.0).round() as u128;
      Rat::new(scaled, 1_000_000)
  ```
  plus `witness_from_rat_violation` (`:439`), which turns "loss > bound" into a synthetic distribution pair labelled `reexecuted_verified: true`.
- **Repro** (`/tmp/opencode/po-audit/r3/fake_burn.oven`):
  ```oven
  level L2
  game G0:
    x <-$ Bits(8)
    return x
  game G1:
    x <-$ Bits(8)
    return x
  theorem t
    claim: G0 ~=_s G1
    bound: 0.3333334
  proof:
    G0 ~> G1 by admit("x") | loss: 1/3
  ```
  `oven --format plain bake --no-lean --target-bits 0 fake_burn.oven` →
  ```
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [252ms]] ==
  Defect #1 · [RED-FINITE-TVD] ReductionCounterexample · target `t` · ✓ VERIFIED (re-executed)
    Summary: Reduction bound falsified on `t`: exact finite-domain TVD = 1/3 (0.3333) strictly exceeds
             claimed bound 333333/1000000 (0.3333).
    Trace:
      2. Optimal distinguisher event T = [0]: Pr[T|Real] = 1/3, Pr[T|Ideal] = 0
      3. Exact check 1/3 > 333333/1000000 -> COUNTEREXAMPLE VERIFIED!
  ```
  exit 5. Also `bound: 0.0000004`, `loss: 1/4000000` → `🔥 BURNT`, because 4·10^-7 rounds to 0.
- **Ground truth:** G0 and G1 are identical (TVD 0), and 0.3333334 ≥ 1/3 and 4·10^-7 ≥ 2.5·10^-7, so both claimed bounds are valid. The distribution `Pr[T|Real] = 1/3, Pr[T|Ideal] = 0` is invented. The prover parses the same decimals differently: `0.0000004` is shown as `claimed=1/2500000`, and with `loss: 0.0000003` it prints `(bound valid)`. There are therefore three inconsistent decimal parsers: prover rational, falsifier 10^-6, and an f64 path. On the f64 path, `bound: 0.1, loss: 0.10000000000000001` is `(bound valid)` because both parse to the same double.
- **Control:** `bound: 0.0000004`, `loss: 0.0000003` (`3/10000000` ≤ `1/2500000` in the prover's exact view) → `◐ PAR-BAKED … (bound valid)`, and the falsifier stays silent because both round to 0.
- **Family:** every path through `eval_exact_rat` (`reduction_falsify.rs:499`), i.e. all theorem/lemma bound checks in the L1 falsifier, plus the f64 comparison path described above. The same synthetic-witness construction (`witness_from_rat_violation`, `:439`) underlies AUD-CA-1.
- **Fix:** parse decimal literals exactly (as `digits / 10^k`) in one shared bound parser. Never emit a "re-executed/verified" witness that was not obtained by executing the user's games; an arithmetic bound mismatch is a proof error, not a counterexample.

### AUD-EVAL-8 — Ranges and type domains are records at runtime: `in`, `len` and `|·|` give wrong answers
- **Class/Sev:** SOUND-FN, SOUND-FP, TYPE-ERASURE / HIGH (silently wrong; security guards evaluate wrongly)
- **Where:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:1286-1295`
  ```rust
  Value::Map(m) => Ok(m.keys().filter(|k| !k.starts_with("__")).count()),
  ```
  A range evaluates to `{__type: "Range", end, inclusive, start}` (`5..2` prints exactly that), and `Z_26`/`Bits(8)`/`Z(7)` are domain maps. `in` on a `Map` tests key membership.
- **Repro:** `oven --format plain eval -- e.oven "<expr>"`:
  ```
  1 in 0..3          => false
  "start" in 0..3    => true
  5 in Z_26          => false
  "modulus" in Z(7)  => true
  len(0..1000)       => 3
  len(range(0, 10))  => 10         (control)
  |Z_26|             => 1
  |Bits(8)|          => 1
  |{1, 2, 3}|        => 3          (control)
  ```
  `rng.oven` (`check`: 0 errors) → `✗ FAIL` for `valid_scalar(1)` (`x in 1..7`), `|Z_26| == 26` (left: 1) and `len(0..10) == 10` (left: 3), under both the tree-walker and `--vm-strict`. Security-relevant (`rng2.oven`):
  ```oven
  fn sig_component_ok(r: Int, n: Int) -> Bool:
    // reject r == 0 (ECDSA requires 1 <= r < n)
    if r in 0..1:
      return false
    return r < n
  ```
  `oven eval rng2.oven "sig_component_ok(0, 97)"` → `true`, so the zero component is accepted (cf. the ECDSA verification precondition `r, s ∈ [1, n−1]`, SEC 1 v2 §4.1.4).
- **Control:** `len(range(0, 10))` → `10` and `|{1, 2, 3}|` → `3` (rows marked above); `5 in 0..3` → `false` is correct only by accident.
- **Expected:** `x in lo..hi` ⇔ lo ≤ x < hi (the same half-open set that comprehensions iterate), and `|Z_n|` = n.
- **Family:** `eval_bin_in` (`compiler/crates/proofoven-eval/src/eval.rs:10917`, `Value::Map` arm at `:10922`: key membership); `math::value_len` (`stdlib/math.rs:1292`) used by both `len` and `|·|` (`eval.rs:4019-4022`); `sum(0..10)` → `error: sum(xs) expects iterable`, while a comprehension over the same kind of range works (`[ x | x in 0..5 if x % 2 == 0 ]` → `[0, 2, 4]`).
- **Fix:** give ranges and domains real value types with `contains`/`cardinality` semantics (or reject `in`/`len`/`|·|` on them statically); never fall back to map-key semantics for non-map values.

### AUD-IR-1 — Claim notion is never checked against the scheme kind
- **Class/Sev:** LABEL-ONLY, INCOMPLETE-SILENT / MED
- **Repro:** `/tmp/opencode/po-audit/me2/aesprp.oven` (`scheme MyAES is BlockCipher` wrapping real AES-128) with `claim: MyAES is <N>`, `by admit | loss: 2^-100`, `bake --target-bits 0`:
  ```
  IND_CPA      => ◐ PAR-BAKED
  IND_CCA2     => ◐ PAR-BAKED
  EUF_CMA      => ◐ PAR-BAKED
  CR           => ◐ PAR-BAKED
  KEM_IND_CPA  => ◐ PAR-BAKED
  Hiding       => ◐ PAR-BAKED
  ```
  `oven check` with `KEM_IND_CPA` → `0 error(s), 0 warning(s)`. `SymEnc` + `sUF_CMA` → `◐ PAR-BAKED`. Grepping the workspace finds no notion/kind applicability check.
- **Where (absence):** notions are resolved by name only (`E_PROVER_UNKNOWN_NOTION`, registered at `compiler/crates/proofoven-ir/src/diag_registry.rs:3056`). Grepping `proofoven-prover/src` and `proofoven-ir/src` finds no kind/notion applicability check.
- **Control:** an unregistered notion is rejected: `claim: MyAES is FOO_BAR` → `◔ UNDERBAKED [E_PROVER_UNKNOWN_NOTION] unknown security notion 'FOO_BAR'` (`/tmp/opencode/po-audit/w/ir.oven`).
- **Family:** every notion/kind pair; observed for `BlockCipher` × {IND_CPA, IND_CCA2, EUF_CMA, CR, KEM_IND_CPA, Hiding} and `SymEnc` × sUF_CMA.
- **Expected:** the documented kind table (`docs/guide/02-functions-and-pipelines.md` §Kinds & contracts, "Applicable notions"; "`BlockCipher` admits `PRP` or `SPRP`") should be enforced. Spec 15 §3.3 says "A kind … states which notions apply: PKE ↔ IND-CPA/CCA/OW" (`specs/15-semantic-core-and-security-notions/plan.md:176`), and Spec 14 marks "Each kind also lists its applicable notions" as done (`specs/14-language-audit-remediation/plan.md:692`), so this is a LABEL-ONLY completed item. A deterministic cipher cannot be IND-CPA (Goldwasser–Micali 1984; Katz–Lindell §3.4). EUF-CMA or KEM notions on a block cipher have no defined game.
- **Fix:** have the notion registry declare the required kind and method signature for each notion; return `E_PROVER_NOTION_KIND_MISMATCH` otherwise.

### AUD-TEST-1 — An inconclusive statistical assertion hides later definite failures
- **Class/Sev:** FAIL-OPEN / MED (broader than R5-VRD-05, which is about the exit code only)
- **Repro** (`/tmp/opencode/po-audit/r3/mask.oven`):
  ```oven
  fn coin() -> Bits(1):
    b <-$ Bits(1)
    return b

  test "masked failure":
    assert(Pr[coin() == 1] < 0.5)
    assert(1 == 2)
  ```
  → `== ProofOven Test [⚠ 1 INCONCLUSIVE (0 passed)] ==`, `Failed: 0`, exit 0.
- **Where:** `compiler/crates/proofoven-eval/src/eval.rs:9564`: an undecidable `Pr` comparison returns `Err(ControlFlow::Inconclusive(..))`, which unwinds the whole test body like an exception (rendered at `:159`).
- **Control:** the same test without the `Pr` line (`/tmp/opencode/po-audit/w/t1c.oven`: `assert(1 == 2)`) → `== ProofOven Test [✗ 1 FAILED] ==`, exit 1.
- **Expected:** a test containing a definitely false assertion is FAILED regardless of other assertions' uncertainty.
- **Family (by reading):** any statement after an inconclusive `Pr` comparison in the same body is skipped, because `ControlFlow::Inconclusive` propagates like any other `ControlFlow` error. This includes `Pr` comparisons inside helper functions called from the test. Known R5-VRD-05 (exit 0 on INCONCLUSIVE) compounds it.
- **Fix:** an inconclusive statistical assertion should record its status and *continue*. A test is FAIL if any definite assertion fails, and INCONCLUSIVE only otherwise.

### AUD-ROB-1 — `bake` ignores the configured step/time budgets; under `test`, budget exhaustion becomes a definite correctness FAIL
- **Class/Sev:** ROBUSTNESS, FAIL-OPEN, SOUND-FN / MED
- **Where:**
  - The step budget exists but defaults to unlimited: `compiler/crates/proofoven-eval/src/value.rs:122` (`max_steps: 0`) and `vm.rs:2965-2966` (`0` → `usize::MAX`). It can only be set through `ProofOven.kitchen` `[exec] max_steps` (`proofoven-cli/src/kitchen.rs:272-273`, documented at `docs/cli/pantry-and-kitchen.md:34`, "0 = unlimited (native CLI)"). There is no CLI flag.
  - The exhaustion error (`vm.rs:3074-3075` / `eval.rs:770-773`, `"step limit exceeded"`) is then caught by the scheme round-trip property and reported as `E_SCHEME_ROUNDTRIP_FAILED`.
- **Repro** (`/tmp/opencode/po-audit/r3/loop.oven`): a `SymEnc` whose `encrypt` runs `x = 0; while x >= 0: x = x + 1` before returning.
  1. Defaults: `time timeout 120 oven --format plain test loop.oven` → `real 2m0.008s` with no output. `bake --no-lean` → `real 2m0.006s` with no output.
  2. With a budget (`/tmp/opencode/po-audit/w/kit/ProofOven.kitchen`: `[security] falsify_budget_secs = 5`, `[exec] max_steps = 20_000_000`, passed via `--manifest`):
     ```
     $ oven --format plain --manifest ProofOven.kitchen test loop.oven          (real 0m2.191s, exit 1)
     == ProofOven Test [✗ 1 FAILED] ==
      loop.oven   S: SymEnc correctness (auto)   property   1   1936.89   ✗ FAIL   E_SCHEME_ROUNDTRIP_FAILED: S round-trip check failed on tri…
     ```
     The JSON shows `"error": "E_SCHEME_ROUNDTRIP_FAILED: S round-trip check failed on trial 1 (...): step limit exceeded (20000000 steps) | k = 0xff, m = 0x83", "inconclusive": false`, plus a `shrunk_counterexample`.
     ```
     $ time timeout 100 oven --format plain --manifest ProofOven.kitchen bake --no-lean loop.oven
     real 1m40.008s        (no output: still hangs despite max_steps and a 5 s falsify budget)
     ```
- **Control:** the same file without the loop (`/tmp/opencode/po-audit/w/noloop.oven`): `test` finishes in `real 0m0.305s`, and `bake --no-lean` in `0m0.278s`. Recursion is bounded even by default (`f(100000)` → `error: call stack overflow`).
- **Expected:** a verifier must terminate with a verdict. Budget exhaustion is INCONCLUSIVE/UNDERBAKED, never a definite "round-trip failed" counterexample, since the scheme was never shown to decrypt incorrectly (compare Lean's `maxHeartbeats`, which reports a timeout rather than a false theorem). A documented `falsify_budget_secs` must bound the bake run.
- **Family:**
  - every property runner that turns evaluator errors into counterexamples (AUD-EVAL-6 is the `Bits(8)` instance of the same mapping);
  - every `bake` stage that runs user code (round-trip/correctness, the L1 attack battery) without the configured budgets.
- **Fix:**
  - default to a finite step budget in all commands, with a `--max-steps`/`--timeout` CLI flag;
  - thread `max_steps` and `falsify_budget_secs` into bake's evaluation sessions;
  - classify `step limit exceeded` (and other evaluator errors) as INCONCLUSIVE, separate from genuine mismatches.

### AUD-SIM-1 — Slice 3 replaces the simulator's sampling domain with the protocol modulus
- **Class/Sev:** SOUND-FP, TYPE-ERASURE / CRITICAL (false `✓ BAKED`). This is distinct from the known "Slice 3 drops `pad <-$ Z(1)` / `% 2`", which concerns the *protocol* side. Here the protocol is untouched and only the simulator is wrong.
- **Where:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1820-1823`
  ```rust
  if modulus.is_none() { modulus = sim_mod; }   // sim's own Z(q) used only if the protocol has none
  let q = modulus.unwrap_or(257);               // one q for both the real and simulated views
  ```
  `extract_z_modulus` (`:1035`) returns `None` for `Bool`/`Bits(n)`, and `lower_sim_body` (`:1318`) records the sample variable but not its domain. `eval_sim_view_dist_rust(cert.modulus, …)` then evaluates *both* views over Z_q.
- **Repro:** `tests/phase11_slices234/otp_f_smt_sim_v3.oven` with one line changed in `Sim_OTP` (`/tmp/opencode/po-audit/r4/`), `oven --format plain bake --no-lean`:
  ```
  a_sim_z2         sim_ct <-$ Z(2)     => == ProofOven Bake [✓ BAKED [238ms]] ==
  l_sim_const_bits sim_ct <-$ Bits(1)  => == ProofOven Bake [✓ BAKED [239ms]] ==
  l2_sim_bool      sim_ct <-$ Bool     => == ProofOven Bake [✓ BAKED [233ms]] ==
  ```
  For `a_sim_z2`: `Proved : OTPChannel realizes F_SMT (passive 1-of-2, q=257, TVD=0 across 2 corruption cases)`, `✓ verified Start ~> Goal by stat_tvd | loss: 0`.
- **Second instance (Slice 3b):** `tests/phase11_slices234/shamir_2of3_sim_v3.oven` with `sim_share <-$ Bool` / `Z(2)` / `Bits(4)` (`/tmp/opencode/po-audit/r4/shs_Bool.oven`, `shs_Z2.oven`, `shs_Bits4.oven`) → `✓ BAKED`, `Proved : Shamir2of3 realizes F_SecretShare (passive 1-of-3, q=17, TVD=0 across 3 corruption cases)`. By contrast, Shamir *protocol-side* mutations (`r <-$ Z(16)`, `r * 0`, `secret * r`, `s2 = secret`, `r = 5`) are all correctly rejected (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`), and dropping proof cases is caught by `E_PROVER_MISSING_CORRUPT_CASE`.
- **Controls:** `output (msg_len, 0)` (simulator ignores its sample) → `◔ UNDERBAKED E_PROVER_REDUCTION_ENDPOINT_MISMATCH`; leaking `(ct, msg)` → UNDERBAKED.
- **Ground truth:** the real corrupted-receiver view is `ct = msg + pad mod 257` with pad uniform in Z_257, so `ct` is uniform over 257 values. A simulator output uniform over {0,1} gives TVD = 1 − 2/257 = 255/257. A trivial distinguisher ("is ct ≥ 2?") wins with probability ≈ 0.99.
- **Family:** `extract_z_modulus` (`:1035`) is also used for protocol samples (`:1143`, `:1154`); the known "drops `pad <-$ Z(1)`" item is the protocol-side face of the same "one global `q`" design. The final certificate stores a single `modulus` field (`:1873-1880`), and the Rust checker evaluates both views with it (`eval_sim_view_dist_rust(cert.modulus, …)`, `:1648-1649`). Any checker consuming this certificate format therefore cannot see the simulator's real domain. I did not run the Lean checker.
- **Lean kernel (Round 12):** the gap is in the kernel's *statement* too, not only in the Rust lowering. `lean/ProofOven/Kernel/CoreV3Sim.lean:495-503`: `structure SimCertV3` has a single `modulus : Nat` and no per-sample domain. `SimCertHolds` (`:596-617`) sums both the real and the simulator sample over `sumR cert.modulus`. A simulator sampling from Z(2) therefore cannot be expressed. With the real kernel enabled, `bake --certify-both r4/a_sim_z2.oven` and `r4/l2_sim_bool.oven` → `✓ BAKED`, "Dual-Certified (Rust + Lean 4) … axioms: [Quot.sound, propext]", exit 0.
- **Fix:** carry the declared distribution of every simulator sample into `SimExpr` (domain plus parameters) and evaluate each view over its own domain. Fail closed when a simulator sample's domain is not a supported finite `Z(q)`.

### AUD-SIM-2 — Slice 3 never checks honest outputs or functionality delivery
- **Class/Sev:** SOUND-FP, LABEL-ONLY / CRITICAL. "Realizes F" requires the *joint* distribution of the adversary's view and the honest parties' outputs to match the ideal world (Canetti 2001, UC; Lindell 2017 "How to Simulate It" §4, which states correctness as part of the real/ideal definition).
- **Overlap with known (needs orchestrator decision):** gate-G-A §4 already lists "`CoreV3Sim.checkSimCertV3` ignores `corruptedParties`/protocol AST/honest outputs" (Lean metatheory). This finding is the same gap seen from the Rust side: the Rust lowering never extracts outputs or `deliver`, so `--no-lean` gives `✓ BAKED` as well, and fixing only the Lean checker would not close it. I count it as **broader**, not new.
- **Where:** `certcheck_v3_slices234.rs`: `Stmt::Output` is matched only inside `lower_sim_body` (`:1344`). `collect_proto_view_info` (`:1138`) records samples, assignments and sends but never party `output`. Functionality handlers (`deliver(...)`) are never read; grepping the file for `deliver`/`Deliver` finds nothing.
- **Repro:** the same canonical file with one line changed:
  ```
  d_recv_wrong          pt = ct                          => ✓ BAKED
  k_recv_const          output Recv(0)                   => ✓ BAKED
  k2_no_output          (receiver `output` line deleted) => ✓ BAKED
  n_deliver_wrong_party deliver(Sender, Recv(msg))       => ✓ BAKED
  i_noleak              (functionality `leak(...)` deleted, simulator still outputs msg_len) => ✓ BAKED
  ```
- **Control:** changes to the *corrupted party's view* are caught: removing the pad (`ct = msg % 257`) or sending `(ct, msg)` → `◔ UNDERBAKED E_PROVER_REDUCTION_ENDPOINT_MISMATCH`.
- **Family:** Shamir (Slice 3b): `tests/phase11_slices234/shamir_2of3_sim_v3.oven` with `output s2` → `output 0` → `== ProofOven Bake [✓ BAKED [294ms]] ==` (`/tmp/opencode/po-audit/w/sh_out.oven`). Also the functionality's `leak(...)` (`i_noleak` row).
- **Ground truth:** in the ideal world the receiver outputs `msg`. In `k_recv_const` the real receiver always outputs 0, so the environment distinguishes with advantage 1 − 1/257 whenever it picks `msg ≠ 0`. The protocol does not realize F_SMT.
- **Fix:** lower honest-party outputs and functionality `deliver`/`leak` into the certificate. Check (a) real honest outputs = ideal deliveries as a function of the inputs and samples (exact evaluation over Z_q), and (b) the simulator's leakage inputs ⊆ the leakage the functionality actually emits on that input path. Fail closed when outputs cannot be lowered.

### AUD-TYP-1 — Fixed-length arrays, `Nat` and list element types are not enforced
- **Class/Sev:** TYPE-ERASURE, INCOMPLETE-SILENT / MED
- **Repro** (`/tmp/opencode/po-audit/r5/keylen.oven`, `natneg.oven`):
  ```oven
  fn derive_key() -> Byte[16]:
    return hex"00112233"
  fn make_nonce() -> Byte[12]:
    return hex"00"
  fn count(xs: Int[*]) -> Nat:
    return len(xs) - 10
  ```
  `oven --format plain check` → `0 error(s), 0 warning(s)` for both files. `oven test` → `✗ FAIL assertion failed (left: 4 == right: 16)`, `(left: 1 == right: 12)`, `(left: -8 >= right: 0)`. So the declared return type is enforced neither statically nor at the return site.
  Other cases that also pass `check` with 0 errors: `fn f() -> Int[*]: return [1, "a", true]`; `fn n96() -> Bits(96): return hex"00"` (`len(n96())` → `1`); `f(999)` for `x: Bits(8)` (runtime error only).
- **Controls (correctly rejected):** `-> Bits(8)` returning `300`, `-> Int` returning a string, `-> Bool` returning `1 + 1`, a 3-tuple for `(Int, Int)`, and `Bits(256)` returned as `Bits(128)` all give `E_TYPE_MISMATCH`.
- **Ground truth:** `docs/guide/01-syntax-and-basics.md:137` documents `T[n]` as "Fixed-length arrays", and `Nat` is the non-negative integers. Wrong key and nonce lengths are a classic real bug class (e.g. truncated keys, short GCM nonces).
- **Family:** under `eval` (AUD-CLI-2: no static gate) the same `Bits(8)` return of `300` silently becomes `0x2c`.
- **Fix:** unify array length as a type-level natural (with literal byte strings typed `Byte[len]`), and treat `Nat` as a refinement checked on literals/constant folding statically and at return/parameter boundaries at runtime. A heterogeneous list literal must not unify with `Int[*]`.

### AUD-MUT-1 — The source-mutation gate's "100% kill rate" is computed over text-matched operators
- **Class/Sev:** SELF-ASSERTED, INCOMPLETE-SILENT / MED. The gate itself is a soundness-assurance claim (Spec 15 §2, `--require-kill-rate`).
- **Where:** `compiler/crates/proofoven-cli/src/mutate.rs:1396-1420`
  ```rust
  // SRC-MUT-SIM-01: OTP pad removal (`(msg + pad) % 257` -> `msg`)
  if source.contains("(msg + pad) % 257") { ... }
  // SRC-MUT-SIM-02: Shamir drop mask (`(secret + r * 2) % 17` -> `secret`)
  if source.contains("(secret + r * 2) % 17") { ... }
  ```
  Operators whose text does not occur are skipped without any diagnostic, and the denominator shrinks.
- **Repro:**
  ```
  $ oven --format plain mutate --source tests/phase11_slices234/otp_f_smt_sim_v3.oven
  == ProofOven Source-Level Mutation Testing (Spec 15 §2) [✓ 4/4 (100.0%)] ==
  $ sed 's/\bpad\b/mask/g; s/case corrupt(/case  corrupt(/' …otp_f_smt_sim_v3.oven > otp_renamed.oven
  $ oven --format plain bake --no-lean otp_renamed.oven | head -1
  == ProofOven Bake [✓ BAKED [236ms]] ==
  $ oven --format plain mutate --source otp_renamed.oven
  == ProofOven Source-Level Mutation Testing (Spec 15 §2) [✓ 2/2 (100.0%)] ==     exit=0
  ```
- **Ground truth:** on the unmodified canonical file, the following single-line mutants survive (`/tmp/opencode/po-audit/r4/`, all `✓ BAKED`): `sim_ct <-$ Z(2)`/`Bool`/`Bits(1)`, `output Recv(0)`, no receiver output, `pt = ct`, `deliver(Sender, …)`, `leak` removed, `pad <-$ Z(3)`/`Z(256)`, and `% 256`. The true kill rate on semantic single-statement mutants is therefore well under 50%, not 100%.
- **Control:** on the canonical spelling, the four operators that do apply are all killed (`SRC-MUT-SIM-01/03/04/05`), so the operators themselves work; only their applicability is text-bound.
- **Family:** every source operator in `mutate.rs` is text-gated on the canonical benchmark spelling: Slice 1 ElGamal/Saffron (`:1161-1222`, e.g. `" * (pk ^ r)"`, `"(G.g ^ sk, sk)"`), Slice 2 MAC (`:1341-1380`, `"return F(k, m)"`, `" and not (m in Q)"`, `"q_V / 2^128"`), Slice 3 (`:1397-1499`), and Slice 4 hybrid (`:1525-1564`, `"D.encrypt(ss, m)"`, `"Adv(IND_CPA(K)) + Adv(OT_IND(D))"`).
- **Overlap note:** §4 lists `mutate` among peripheral CLI items (`DEEP-AUX-12/13/15`, `R3-CLI-…`) without describing them, so the orchestrator should check whether one of them is this.
- **Fix:** define operators over the AST (any `Sample` in protocol/simulator → shrink the domain; any `output`/`deliver` → constant; any `% q` → `% q'`). Report "N operators not applicable" explicitly, and make an empty or reduced operator set fail `--require-kill-rate`.

### AUD-DIFF-1 — "Semantic diff" reports IDENTICAL for changed bodies, distributions and bounds
- **Class/Sev:** LABEL-ONLY, FAIL-OPEN / MED. A review tool that says "IDENTICAL" invites approving a security-breaking change.
- **Where:** `compiler/crates/proofoven-cli/src/diff.rs:374-381`
  ```rust
  let has_changes = level_changed || !added.is_empty() || !removed.is_empty()
      || !protocol_diffs.is_empty() || !bigo_shifts.is_empty()
      || security_deltas.iter().any(|d| d.delta_bits.is_some_and(|x| x.abs() > 1e-6));
  ```
  It looks only at declaration *names*, level, protocol threat metadata, Big-O and estimated bits, never at bodies, claims or bounds.
- **Repro** (`/tmp/opencode/po-audit/r5/`, `oven --format plain diff <base> <mutant>`):
  ```
  otp_f_smt_sim_v3.oven vs ct = msg (pad removed)            => == ProofOven Semantic Diff [IDENTICAL] ==
  otp vs pad <-$ Z(3)                                        => [IDENTICAL]
  otp vs sim_ct <-$ Z(2) / Bits(128)                         => [IDENTICAL]
  otp vs theorem bound: 1/2                                  => [IDENTICAL]
  12_ind_cpa_game_elgamal vs Ideal_EG `c <-$ Z(2)`           => [IDENTICAL] (digest 373dcd4c5c8e3acf vs b7ab17252adf9774), exit 0
  fn f(x) = x  vs  fn f(x) = x + 1                           => [IDENTICAL]
  ```
- **Control:** `threat unbounded passive` → `threat PPT passive` → `[DIFF DETECTED]`.
- **Expected:** the command's own help says "Compute semantic cryptographic diff", and its JSON exposes `has_changes`. A change of the sampled pad or the claimed bound is the most important semantic change a reviewer needs to see.
- **Family:** every consumer of `has_changes` (`diff.rs:390` JSON field, `:551` badge, `:563` badge colour). The command returns `0` unconditionally (end of `cmd_diff`), so it cannot gate CI either way.
- **Overlap note:** §4 lists `diff.rs` as a peripheral surface and names `oven … diff` among items `DEEP-AUX-12/13/15`/`R2-CMP-09..13` without details. This may be one of them, and it is lower priority by the gate's own note.
- **Fix:** compute `has_changes` from a per-declaration normalized-IR hash (bodies, sample distributions with arguments, claims, bounds, proof steps). List changed declarations as "modified". Fail with a nonzero exit, or at least print `CHANGED (unclassified)`, whenever the source digests differ.

### AUD-EST-5 — A `q_V` below 1 is certified as 16 queries but estimated as 1 query
- **Class/Sev:** SOUND-FP, FAIL-OPEN / CRITICAL (false `✓ BAKED` + target met). This is related to, but distinct from, the known "Slice 2 … drops `q_V = 2^128` / `u64`-overflowing `q_V` to `16`". That item makes the certificate *weaker* than the source; here the estimator is *stronger* than the certificate, and the combination flips the verdict.
- **Where:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:873-874`: `let qv = parse_u64_param(&profile, &["q_V", "q_v"]).unwrap_or(16);`. Any non-`u64` value (negative, fractional) silently becomes 16.
  - `compiler/crates/proofoven-prover/src/estimator.rs:1216`: `let bits = (-(coeff_log2 + numer_val.max(1.0).log2() - base_lam)).max(0.0);`. Any numerator below 1 is clamped to 1 query.
  - No validation of profile query bounds anywhere (`q_V = 0` is rejected only by V3).
- **Repro** (`/tmp/opencode/po-audit/w/qneg.oven`: `tests/phase11_slices234/prf_mac_euf_cma_v3.oven` with `profile: q_T = 16, q_V = -16` and `target: classical 126 bits`):
  ```
  $ oven --format plain bake --no-lean qneg.oven
  == ProofOven Bake [✓ BAKED [268ms]] ==
    Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
    Provable: 128.0 b  ·  Target: 126.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(F)
  exit=0
  ```
  `q_V = 0.5` gives the same result (`✓ BAKED`, certified `+ 16 / 2^128`, `Provable: 128.0 b`).
- **Controls:**
  - `q_V = 16`, same target → `⚠ BURNT (WEAK)`, `Provable: 124.0 b < target 126.0 b`, exit 4.
  - `q_V = 1` → `✓ BAKED` with a consistent certificate `+ 1 / 2^128` and 128 b.
  - `q_V = 0` → `◔ UNDERBAKED` (V3 rejects it).
  - `q_V = -2^100` → 28 b, `⚠ BURNT (WEAK)`.
- **Ground truth:** the certified statement printed in the same run, Adv ≤ Adv_PRF + 16·2^-128, gives at most −log2(16·2^-128) = 124 bits from the statistical term, which is below the 126-bit target. A query bound is a non-negative integer by definition (Bellare–Rogaway; Katz–Lindell Thm 4.6 uses q ≥ 1).
- **Family:**
  - both `parse_u64_param(...).unwrap_or(16)` call sites in `certcheck_v3_slices234.rs` (`q_T` at `:873`, `q_V` at `:874`);
  - both `numer_val.max(1.0)` sites in the estimator's statistical branch (`estimator.rs:1216` and `:1220`);
  - `q_V = 1.5` is also accepted and estimated as 127.4 b.
  - **Round 10, in-range spellings:** values that *fit* in `u64` but are not a bare decimal literal are also certified as 16. These are `q_V = 2^40`, `Q_V = 1099511627776` (the estimator case-folds the key, `parse_u64_param` matches `q_V`/`q_v` exactly) and `q_V = 1099511627776.0`. For each, the estimator uses 2^40 (`Provable: 88.0 b`), while the certificate binds `q_v = 16` (`/tmp/opencode/po-audit/w10/qv40.oven`, target 80: `✓ BAKED`, `Proved: … + 16 / 2^128`, and `verify-cert --rust --source` → `✓ ACCEPTED`). This is the known "drops `q_V` to 16" direction (certificate weaker than the source), but for ordinary in-range values, so it is broader than the u64-overflow case. The control, `q_V = 1099511627776`, gives a consistent certificate `q_v = 1099511627776`.
- **Fix:** validate profile query bounds as integers ≥ 1 at parse time (`E_REFINE_PARAM_INVALID`). Make certificate lowering and the estimator read the *same* validated value; never default a malformed user parameter.

### AUD-EST-6 — An unresolvable `lambda` defaults to the target bits (ES-07 fixed incompletely)
- **Class/Sev:** SOUND-FP, HARDCODED / CRITICAL (false `◌ PROOFED` + `MEETS TARGET`). Spec 16 **ES-07** (✔) states "an unbound factor or symbol in a bound is an error". It holds for every symbol except `lambda`, so I report it as **fixed incorrectly**.
- **Where:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:922`: `let lambda = profile.lambda.unwrap_or(target_bits);`
  - `estimator.rs:1743-1761` (`eval_numeric_str`): understands only `n`, `a^b` and `a/b`, and returns `None` for `+`, `-`, `*`, parentheses or identifiers.
  - `estimator.rs:176-181`: module defaults are read through `eval_numeric_str(&format_expr_compact(..))`. A related default is at `:289`: `algebra_secparam = Some(self.lambda.unwrap_or(128.0))`.
- **Repro** (`/tmp/opencode/po-audit/w7/sp_<L>.oven`):
  ```oven
  level L3
  module M(secparam lambda = <L>):
    game G0:
      k <-$ Bits(lambda)
      return k
    game G1:
      k <-$ Bits(lambda)
      return k
    theorem t
      claim: G0 ~=_s G1
      bound: 1 / 2^lambda
    proof:
      G0 ~> G1 by egg | loss: 0
    refine t:
      target: classical 128 bits
  ```
  `oven --format plain bake --no-lean`:
  ```
  40       => ⚠ BURNT (WEAK)  Provable: 40.0 b  · Target: 128.0 b   exit=4      (control)
  20 + 20  => ◌ PROOFED       Provable: 128.0 b · Target: 128.0 b   exit=0
  2^5 + 8  => ◌ PROOFED       Provable: 128.0 b · Target: 128.0 b   exit=0
  40 + 0   => ◌ PROOFED       Provable: 128.0 b · Target: 128.0 b   exit=0
  ```
  More variants:
  - **Undeclared λ** (`nolam.oven`: no module/secparam, `Bits(40)` games, `bound: 1 / 2^lambda`, target 256) → `◌ PROOFED`, `Provable: 256.0 b · Target: 256.0 b`, exit 0.
  - **Constant λ** (`kap.oven`: `const kappa = 40`, `secparam lambda = kappa`) → `◌ PROOFED`, 128 b.
  - **Canonical V3 MAC** with `secparam lambda = 20 + 20` and `q_V / 2^lambda` (`tag_2020.oven`) → `Provable: 120.0 b` (= 124 − 4), versus `36.0 b` for literal `40` (`tag_40.oven`). There, V3 also fails closed (`claimed guessing bound 0/1`), so the verdict is UNDERBAKED.
- **Controls:**
  - The same bound with an undeclared `kappa` (`nokap.oven`) → `◔ UNDERBAKED [E_NAME_UNDEFINED] statistical term '1 / 2^kappa' references undefined exponent symbol 'kappa'`, `Provable: 0.0 b`, exit 3.
  - `q / 2^lambda` with `q` undeclared (`noq.oven`) → `E_NAME_UNDEFINED`.
  - Other components evaluate the same expression correctly. The runtime gives `const L = 20 + 20` → `40`, and `len(bytes(k))` for `k <-$ Bits(L)` → `5` bytes (`lenchk.oven`). The keyspace check also handles it: with *keys* typed `Bits(lambda)`, `keys_2020.oven` → `Provable: 40.0 b · Bottleneck: PRF(F)`, `⚠ BURNT (WEAK)`. Only the λ-symbolic bound terms use the fallback.
- **Ground truth:** the theorem's own bound is 2^-40 (or, for `nolam.oven`, it mentions a symbol that does not exist), i.e. at most 40 bits. A Provable figure equal to whatever target is requested is circular.
- **Family:** every `profile.lambda`/`self.lambda` consumer (`estimator.rs:922`, `:1162` `base_lam`, `:289` algebra default); `delta` uses the same `eval_numeric_str` path (`:180`). **Code read:** a second resolver has its own default, `assumption_resolve.rs:805` `let lambda_default = profile.lambda.unwrap_or(128.0);`. It also uses a *different* evaluator for module parameters (`keyspace::eval_expr_numeric`, which handles `+ - * / ^ % << >>`, at `assumption_resolve.rs:647-649`), while the estimator profile uses `eval_numeric_str`. This is why `20 + 20` is 40 for key-space capping but not for λ-symbolic bound terms.
- **Fix:** evaluate secparams with the language's own constant evaluator (as the runtime already does). Treat an unresolved `lambda` exactly like any other undefined symbol (`E_NAME_UNDEFINED`, 0 bits). Never default an instance parameter to the target.

### AUD-EST-7 — The estimator applies the first module's `secparam` to every theorem in the file
- **Class/Sev:** SOUND-FP, NAME-BASED / CRITICAL (false `◌ PROOFED`; the verdict depends on module order). This is the cross-module face of the `is_none()` first-wins precedence in AUD-EST-4, triggered here without any `refine profile`.
- **Where:** `compiler/crates/proofoven-prover/src/estimator.rs:171-183` (`merge_from_decl_defaults`). It loops over *all* `TopDecl::Module` params with `"lambda" if self.lambda.is_none() => self.lambda = v`, so the first module's value is used for the whole file's profile.
- **Repro** (`/tmp/opencode/po-audit/w8/`):
  - `twomod_distinct.oven`: module `A(secparam lambda = 128)` with theorem `ta`, then module `B(secparam lambda = 40)` with theorem `tb`. Both theorems are `G ~=_s G` with `bound: 1 / 2^lambda`, by `egg`, each refined at `target: classical 128 bits`. Result:
    ```
    == ProofOven Bake [◌ PROOFED] ==
      Provable: 128.0 b  ·  Target: 128.0 b   (ta)
      Provable: 128.0 b  ·  Target: 128.0 b   (tb)
    exit=0
    ```
  - `twomod_swapped.oven` (B first) → both theorems `Provable: 40.0 b`, `⚠ BURNT (WEAK)`, exit 4. Here theorem `ta` (λ = 128) is now falsely weak.
  - `twothm.oven` (the same pair but both named `t`, with one `refine t`) → both `◌ PROOFED` 128 b.
- **Control:** `modB_alone.oven` (module B only) → `⚠ BURNT (WEAK) Provable: 40.0 b`, `E_COMPLEX_BELOW_TARGET`, exit 4.
- **Ground truth:** in module B, `Bits(lambda)` is 40 bits and the stated bound is 2^-40, so 40 bits.
- **Family:** every module-scoped parameter merged into the file-wide `RefineProfile` (`lambda`, `delta`, `algebra` secparams at `:289`); AUD-PRV-6 (first same-named scheme) is the analogous first-wins bug in V3 lowering.
- **Fix:** build the estimator profile per theorem from the theorem's enclosing module scope, and reject cross-module ambiguity, e.g. a `refine t` that matches theorems in two modules.

### AUD-EST-8 — A user declaration that reuses a stdlib name inherits the stdlib's security estimate (ES-08 fixed incompletely)
- **Class/Sev:** SOUND-FP, NAME-BASED / HIGH. Both repros below are `◐ PAR-BAKED` (admitted hop), but the estimator line is a definite `✓ OK` with a non-"unverified" Provable figure. Spec 16 ES-08 (✔) required that user-defined primitives get an "unverified, generic λ" label.
- **Where:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:581-585`: `lookup_primitive_or_alias(trimmed)` on the assumption *argument text*, with no check of whether that name resolves to a user declaration in scope.
  - The shadowing diagnostic exists only for schemes (`proofoven-ir/src/typecheck.rs:11973`, `W_SCHEME_SHADOWS_STDLIB`), not for `fn`.
- **Repro 1** (`/tmp/opencode/po-audit/w8/fakeaes.oven`: `scheme AES128 is BlockCipher` with `encrypt = m xor k`, `assuming PRP(AES128)`, `claim: AES128 is PRP`, `by admit | loss: Adv(PRP(AES128))`, target 128):
  ```
  == ProofOven Bake [◐ PAR-BAKED] ==
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRP(AES128)
   PRP(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0   0.0 b   128.0 / 64.0   ✓ OK
  [W_SCHEME_SHADOWS_STDLIB] (warning · ◐ PAR-BAKED) user-defined scheme 'AES128' shadows stdlib primitive 'AES128'
  ```
- **Repro 2** (`fakesha.oven`: `fn SHA256(m: Bytes) -> Bytes: return hex"00"`, `scheme H is Hash` calling it, `assuming CRHF(SHA256)`, `claim: H is CR`):
  ```
   CRHF(SHA256)   CollisionSearch(128-bit)   128.0 / 85.0   0.0 b   128.0 / 85.0   ✓ OK
  ```
  No shadowing warning is printed. `oven eval fakesha.oven 'H.hash(hex"01") == H.hash(hex"02")'` → `true`, and `oven attack fakesha.oven` → `NO WITNESS`.
- **Control:** the identical XOR cipher named `MyBC` (`ctlname.oven`) → `Provable: unverified (nominal 128.0 b)`, `GenericSymmetric/Grover … conditional`.
- **Ground truth:** XOR with a key is not a PRP (E(m1) ⊕ E(m2) = m1 ⊕ m2, a 2-query distinguisher), and a constant function has collisions on any two inputs.
- **Family:** every catalog lookup on assumption arguments (`estimator.rs:581-585`, and the symmetric/hash/group estimators that consume it); the missing `fn` shadow diagnostic.
- **Fix:** resolve assumption arguments through the name-resolution scope first. If the name binds to a user declaration, use the "unverified, generic" path and emit `W_*_SHADOWS_STDLIB` for every declaration kind. Only a reference that resolves to the stdlib item may use catalog metadata.

### AUD-SYN-2 — Bidi control characters (Trojan Source) are accepted silently
- **Class/Sev:** ROBUSTNESS, INCOMPLETE-SILENT / MED (a human-review integrity issue for security specifications)
- **Repro** (`/tmp/opencode/po-audit/w7/trojan.oven`, generated with U+202E RLO, U+2066 LRI, U+2069 PDI):
  ```
  fn is_admin(role: Str) -> Bool:
    ok = false
    /*<RLO> <LRI>if role == "admin"<PDI> <LRI>*/
    ok = true
    return ok
  ```
  `oven --format plain check trojan.oven` → `0 error(s), 0 warning(s)`; `oven lint trojan.oven` → `0 error(s), 0 warning(s)`; `oven eval trojan.oven 'is_admin("guest")'` → `true`. In a bidi-aware viewer, line 3 can render as though the `if` guards the following assignment. A string literal containing U+202E (`bidistr.oven`) also passes `check` with 0 warnings.
- **Control:** every other non-ASCII character in code is rejected (`/tmp/opencode/po-audit/w7/u.oven` variants): Cyrillic `а` in identifiers, U+200B and U+00A0 in bounds, fullwidth digits and U+2212 minus all give `E_SYN_UNEXPECTED_TOKEN`. An RLO inside a `//` comment of the canonical MAC also bakes `✓ BAKED` silently.
- **Ground truth:** Boucher & Anderson, "Trojan Source: Invisible Vulnerabilities" (USENIX Security 2023; CVE-2021-42574). rustc denies `text_direction_codepoint_in_comment` / `…_in_literal` by default.
- **Where:** `compiler/crates/proofoven-syntax/src/lexer.rs:475` (`skip_line_comment`) and `:488-529` (`skip_block_comment`) consume arbitrary bytes without checking for bidi controls. String-literal scanning has the same gap.
- **Family:** both comment forms (`//` verified on the canonical MAC, `/* */` in `trojan.oven`) and string literals (`bidistr.oven`).
- **Fix:** reject (or at least warn on) U+202A–U+202E and U+2066–U+2069 anywhere in source, as rustc does.

### AUD-THR-2 — Threat party count below the protocol's party count is accepted and rewritten (LOW)
- **Class/Sev:** DRIFT, INCOMPLETE-SILENT / LOW
- **Repro:** `tests/phase11_slices234/shamir_2of3_sim_v3.oven` with both threats changed to `passive (1-of-2, unbounded)` → `✓ BAKED`, `Proved : Shamir2of3 realizes F_SecretShare (passive 1-of-3, …)`.
- **Control:** `1-of-4` → `E_ADEQ_THREAT_PARTY_COUNT … exceeds its 3 declared/inherited`; `4-of-3`, `1-of-0` → `E_ADEQ_THREAT_PARTY_COUNT`; `-1-of-3` → `E_THREAT_INVALID`.
- **Expected:** `t-of-n` must have n equal to the protocol's party count. The certified statement should not silently differ from the source text.
- **Where:** `compiler/crates/proofoven-ir/src/adequacy.rs:2227-2243` (`E_ADEQ_THREAT_PARTY_COUNT`: rejects `t > n`, `n = 0` and `n > parties`, but not `n < parties`).
- **Family:** the V3 Slice-3 certificate's restated threat (`Proved : … (passive 1-of-3 …)`), which is derived from the protocol rather than the source threat.
- **Fix:** require `n == |parties|`.

### AUD-EST-9 — `q` and `q_H` are one parameter in the estimator, and the last profile assignment wins silently
- **Class/Sev:** SOUND-FP, NAME-BASED / CRITICAL (false `◌ PROOFED` + target met; the verdict depends on the order of profile keys).
- **Where:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:318` (`apply_profile_pair`): `"qh" | "q" => self.q_h = eval_numeric_str(val),`. `q`, `q_H`, `Q_H`, `qh` and `QH` all write the same slot (keys go through `key_norm`), and each later write replaces the earlier one with no diagnostic.
  - `estimator.rs:1501` (`lookup_symbol_value`): `"qh" | "q" => { if q_h_defined { Some(q_h) } ... }`. A bound symbol `q` is always evaluated as `q_H`, even when the profile assigns `q` separately.
  - In the V3 Slice-2 lowering, `q` means something else: `certcheck_v3_slices234.rs:658`, `Expr::Ident(v) if v == "q_V" || v == "q_v" || v == "q" => Some(q_v)`.
- **Repro** (`/tmp/opencode/po-audit/w9/`): a module with `secparam lambda = 128`, two identical games, `bound: q_H^2 / 2^lambda`, `by egg | loss: 0`, `target: classical 128 bits`:
  ```
  coll1.oven  profile: q_H = 2^20, q = 1
  == ProofOven Bake [◌ PROOFED ] ==
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: Birthday/q_H^2 / 2^lambda
  exit=0
  dup.oven    profile: q_H = 2^20, q_H = 1
  == ProofOven Bake [◌ PROOFED ] ==
    Provable: 128.0 b  ·  Target: 128.0 b  ...
  exit=0
  ```
  With two distinct symbols (`qalias_a.oven`: `bound: q / 2^64 + q_H^2 / 2^lambda`, `profile: q_H = 2^40, q = 1`, target 64): `◌ PROOFED`, `Provable: 64.0 b`, exit 0. Reordering the same profile (`qalias_b.oven`: `q = 1, q_H = 2^40`) gives `⚠ BURNT (WEAK)`, `Provable: 24.0 b`, exit 4. That is also wrong: the true minimum is 48 b, but the `q` term was evaluated with 2^40. `Q = 1`, `qh = 1` and `QH = 1` in place of `q = 1` all give `◌ PROOFED 64.0 b`, exit 0.
- **Controls:**
  - `coll2.oven` (`q = 1, q_H = 2^20`) → `⚠ BURNT (WEAK) Provable: 88.0 b`, exit 4.
  - `qalias_ctl.oven` (`bound: q_H^2 / 2^lambda`, `profile: q_H = 2^40`, target 64) → `Provable: 48.0 b`, `⚠ BURNT (WEAK)`.
  - `qonly.oven` (`bound: q / 2^64`, `profile: q_H = 2^40`) → `Provable: 24.0 b`: `q` reads the `q_H` value even though `q` is never assigned.
  - Property arguments reject duplicates (`property "p" (trials = 10, trials = 0)` → `E_SYN_UNEXPECTED_TOKEN duplicate named argument`, `parser.rs:8112`), so `refine profile:` is the inconsistent surface.
- **Ground truth:** q_H = 2^20 and λ = 128 give q_H²/2^λ = 2^-88, i.e. 88 bits < 128. With q = 1 and q_H = 2^40: q/2^64 = 2^-64 and q_H²/2^128 = 2^-48, so the minimum is 48 bits < 64. In the shipped corpus, `q` and `q_H` are separate quantities: `q` is the number of encryption or message queries (`examples/13_ind_cpa_prf_outline.oven:71`, `tests/phase10_v2/ec07_cbc_mac_fixed_len_prf.oven:47` `profile: … q = 2^40, ell = 16`), and `q_H` is random-oracle queries (Bellare–Rogaway ROM).
- **Family:**
  - every symbol that `key_norm`/`normalize_ident_key` folds together in the profile (case and `_` are erased);
  - the three different meanings of `q`: `q_H` in the estimator, `q_V` in the Slice-2 certificate (`certcheck_v3_slices234.rs:658`), and a free user parameter in the bound;
  - last-wins for every profile key (`apply_profile_pair` and `explicit_params.insert`).
  - **Code read:** a fourth meaning of `q`. `assumption_resolve.rs:797-798` puts the *lattice modulus* `profile.param_q` into the resolution environment under the name `q`, while `params: q = …` (`estimator.rs:406`) sets the lattice `q`, and `profile: q = …` (`:318`) sets `q_H`.
- **Fix:** treat each bound symbol as its own parameter, resolved by exact name from the theorem's parameter environment. Reject duplicate or case-colliding profile keys with an error, as property arguments already do. Remove the `q` → `q_H` alias, or make it a documented, warned alias that conflicts with an explicit `q`.

### AUD-EST-10 — A bound whose only term the estimator cannot evaluate is `◌ PROOFED` with exit 0 by `bake`, while `estimate` exits 4
- **Class/Sev:** SOUND-FP, FAIL-OPEN / CRITICAL (false `◌ PROOFED`, exit 0, at a 128-bit target for a 2^-20 bound).
- **Where:**
  - `compiler/crates/proofoven-prover/src/prover.rs:2405-2412`: `let all_unestablished = !est.components.is_empty() && est.components.iter().all(|c| !c.conditional_on.is_empty()); if est.regime != SecurityRegime::PerfectIT && !all_unestablished && est.overall_provable_bits + 1e-6 < est.target_bits { has_weak = true; … }`. When *every* component is conditional, the below-target error is skipped and no other downgrade is applied.
  - `compiler/crates/proofoven-prover/src/estimator.rs:1298` (`StatTerm::Raw`): a statistical term outside the `x / 2^k` shapes (a product such as `q_H * delta` or `q_H * 2^-40`, or a bare `delta`) becomes `UnknownTerm(unmodeled)`, 0 bits, `meets_target: false`, `conditional_on: ["unknown statistical term …"]`. This happens even though all its symbols are declared and numeric.
- **Repro** (`/tmp/opencode/po-audit/w9/`; the same two-game module as AUD-EST-9, `target: classical 128 bits`):
  ```
  mul.oven  bound: q_H * 2^-40   profile: q_H = 2^20
  $ oven --format plain bake --no-lean mul.oven      → == ProofOven Bake [◌ PROOFED ] ==
    Provable: unverified (nominal 0.0 b)  ·  Target: 128.0 b         exit=0
  $ oven --format plain estimate mul.oven            → exit=4

  unv.oven  bound: q_H * delta   profile: q_H = 2^20, delta = 2^-40
  == ProofOven Bake [◌ PROOFED [234ms]] ==
    [◌ PROOFED] t  claimed=`q_H * delta`  summed=`0`  (bound valid)
  t  conditional on unknown statistical term `q_H * delta` (0 bits proven), V3 semantic certificate not verified (below target)
   q_H * delta   UnknownTerm(unmodeled)   0.0 / 0.0   0.0 b   0.0 / 0.0   ⚠ WEAK
  exit=0
  ```
  `bound: delta` (with `delta = 2^-40`) also gives `◌ PROOFED`, exit 0. The same result holds for every `delta` spelling I tried (`2^-40`, `1/2^40`, `2^(-40)`, `0.5^40`, `1/1099511627776`, `9.09e-13`).
- **Controls:**
  - `div.oven`, the same value written as `q_H / 2^40` → `⚠ BURNT (WEAK) Provable: 20.0 b`, exit 4.
  - Adding a fully evaluable term, `q_H * delta + 1/2^lambda` → `⚠ BURNT (WEAK)`, exit 4. Adding a *smaller* advantage term makes the verdict *worse*, so the lone-term case is the anomaly.
  - Other non-evaluable shapes fail closed: `zz / 2^20` (undeclared) → `◔ UNDERBAKED`, `q_H^3 / 2^lambda` → `◔ UNDERBAKED` (`E_REFINE_PARAM_MISMATCH`), `Adv(FooBar(G))` → `🔥 BURNT`.
- **Ground truth:** q_H·δ = 2^20·2^-40 = 2^-20, i.e. 20 bits < 128, and `estimate` on the same file exits 4. The output itself labels the component `⚠ WEAK` and the theorem "(below target)" while the verdict is PROOFED with exit 0.
- **Family:**
  - every theorem whose components are all `conditional_on` for a reason other than a missing certificate (here, unknown statistical terms from the `StatTerm::Raw` branches at `estimator.rs:1298-1360`; a constant `bound: 2` does *not* hit this and is correctly `⚠ BURNT (WEAK)`);
  - the `delta`/product shapes, which ES-07's "unbound symbol is an error" never reaches because the symbols *are* bound;
  - `bake` and `estimate` disagreeing on the exit code for the same file (root cause (c)).
- **Fix:** an unestablished component must downgrade the verdict, never skip the check: emit `E_COMPLEX_UNESTABLISHED` (`◔ UNDERBAKED`) whenever `overall_provable_bits < target` and any component is conditional. Evaluate products and powers of declared numeric symbols with the shared constant evaluator.

### AUD-EST-11 — Named assumption arguments are parsed and validated, then read positionally by the lattice estimator (MED)
- **Class/Sev:** DRIFT, INCOMPLETE-SILENT / MED (fail-closed in every case I found; no favourable reordering found).
- **Where:** the parser accepts and validates named call arguments (`proofoven-syntax/src/parser.rs:8112` rejects a duplicate name). The estimator receives the assumption as text with the names already gone and splits it positionally (`compiler/crates/proofoven-prover/src/estimator.rs:523`, `parse_assumption_parts`). The bottleneck is displayed as `MLWE(3329,1,256,2)` for the source `MLWE(q=3329, k=1, n=256, eta=2)`.
- **Repro** (`/tmp/opencode/po-audit/w9/`; `tests/audit/audit-5/t_agm.oven` with the MLWE argument list replaced):
  ```
  mlnamed.oven  assuming MLWE(q=3329, k=1, n=256, eta=2)
  $ oven --format plain estimate mlnamed.oven
    Provable: unverified (nominal 0.0 b) · Target: 128.0 b · Bottleneck: MLWE(3329,1,256,2)
    MLWE(3329,1,256,2) Unverified(invalid-lattice-params) 0.0 / 0.0 0.0 b 0.0 / 0.0 ⚠ WEAK
  $ oven --format plain check mlnamed.oven   → 0 diagnostics
  ```
- **Controls:**
  - `mlpos.oven`, the same parameters positionally `MLWE(1, 256, 3329, 2)` → `CoreSVP(n=256,k=1,q=3329,eta=2.0,beta=153) 44.7 b`.
  - Named arguments in positional order (`k=1, n=256, q=3329, eta=2`) → the same 44.7 b.
  - `n=256, k=1, …` → `CoreSVP(n=1,k=256,…) 44.7 b` (the same only because Core-SVP depends on k·n).
  - A duplicate name (`MLWE(k=1, k=2, …)`) → `E_SYN_UNEXPECTED_TOKEN duplicate named argument`.
- **Ground truth:** a keyword argument binds by name. ML-KEM-512 has k=2, n=256, q=3329, η=2 (FIPS 203 Table 2), so `q=3329` must not become the module rank.
- **Family:**
  - every assumption estimator that consumes `parse_assumption_parts` (LWE/MLWE/RLWE/NTRU, group and curve names);
  - type-argument consumers that drop `TypeArg::Named` names (`proofoven-prover/src/keyspace.rs:49`, `proofoven-ir/src/type_canon.rs:822`, `:851`).
- **Fix:** keep argument names in the IR's assumption representation and bind them by name in each estimator. Reject unknown names, mixed positional and named arguments for the same slot, and missing required parameters, with a diagnostic.

### AUD-TEST-2 — The seed printed for `--seed os` cannot replay the run (MED)
- **Class/Sev:** LABEL-ONLY, ROBUSTNESS / MED. A failing randomized property found under `--seed os` cannot be reproduced from the report.
- **Where:**
  - `compiler/crates/proofoven-eval/src/value.rs:107-113` (`with_os_entropy`): fills 32 random bytes into `seed_bytes`, and those bytes drive the RNG.
  - `compiler/crates/proofoven-cli/src/roast.rs:1701-1709`: `format!("os-entropy (0x{:016x})", base_opts.seed)` prints the 64-bit `seed` field, not the 256-bit `seed_bytes` that were actually used. The JSON output does the same (`"seed": "0x…", "seed_source": "os"`).
  - `roast.rs:255` and `bake.rs:6662` print `os-entropy 256-bit (0x{…:016x})`, also only 64 bits. I did not test replay for those two commands.
- **Repro** (`/tmp/opencode/po-audit/w10/sd2.oven`: `test "t": x <-$ uniform(0..1000000000); assert(x == 7, x)`):
  ```
  $ oven --format plain test --seed os sd2.oven   → Seed   os-entropy (0x2803a83853b01d43)   … (left: 214777193 == right: 7)
  $ oven --format plain test --seed 0x2803a83853b01d43 sd2.oven   → (left: 848318489 == right: 7)
  $ oven --format plain test --seed 0x2803a83853b01d43 sd2.oven   → (left: 848318489 == right: 7)
  ```
  A second trial gave seed `0xb67f8afb13df9b7e`: `left: 178776825` under `os`, and `296123344` on both replays.
- **Control:** deterministic seeds replay exactly (the same value on both replays above). Edge seeds are parsed strictly: `18446744073709551616`, `0x1FFFFFFFFFFFFFFFF`, `1e3`, `0b101` and `0x` are rejected; `00005` and ` 5` are accepted as 5.
- **Ground truth:** `oven test --help` says "`os`/`random` for 256-bit OS entropy". Spec 16 `plan.md:461` makes a fixed `--seed` the reproducibility mechanism, which requires the reported seed to be one that reproduces the run.
- **Family:** every `os-entropy (0x…)` label (`roast.rs:255`, `:1702`, `bake.rs:6662`) and the JSON `seed` field.
- **Fix:** either derive the RNG from the printed 64-bit seed (draw the u64 from OsRng and use the deterministic path), or print the full 256-bit seed and accept a 64-hex-digit `--seed` value.

### AUD-EST-12 — The RSA/factoring estimator takes the *last* numeric argument ≥ 16 as the modulus size, so a public exponent becomes a 65537-bit modulus
- **Class/Sev:** SOUND-FP, HARDCODED / CRITICAL (`⚠ BURNT (WEAK)` exit 4 → `◐ PAR-BAKED` exit 0; `Provable: 474.6 b` for a 512-bit modulus).
- **Where:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:2377-2382`: `for arg in args { … if let Some(n) = eval_numeric_str(&arg)… { if meta.is_some_and(|m| m.class == AssumptionClass::FactoringRsa) && n >= 16.0 { desc.modulus_bits = Some(n); … } continue; } … }`. Each numeric argument overwrites the previous one, and an argument such as `RSA512` (which `parse_rsa_modulus_bits` recognizes) is not given priority.
  - The same rule appears in `compiler/crates/proofoven-prover/src/assumption_resolve.rs:884-889`, and as a first-wins fallback in `estimator.rs:2553` (`parse_numeric_args(&args).into_iter().find(|v| *v >= 16.0)`) and `:1806-1815`.
- **Repro** (`/tmp/opencode/po-audit/w11/`: level L2, two identical games, `assuming <A>`, `bound: Adv(<A>)`, `by admit | loss: Adv(<A>)`, `target: classical 128 bits`):
  ```
  a2.oven  assuming RSA(RSA512, 65537)
  $ oven --format plain bake --no-lean a2.oven
  == ProofOven Bake [◐ PAR-BAKED] ==
    Provable: 474.6 b  ·  Target: 128.0 b
   RSA(RSA512,65537)   GNFS(65537)   474.6 / 0.0   0.0 b   474.6 / 0.0   ✓ OK
  exit=0
  ```
  `a1.oven` (`assuming RSA(N, 65537)`, N undeclared) gives the same result: `GNFS(65537) 474.6 b ✓ OK`, exit 0.
- **Controls:**
  - `c2.oven` `RSA(RSA512)` → `GNFS(512) 57.2 b`, `⚠ BURNT (WEAK)`, exit 4. `c1.oven` `RSA(512)` gives the same.
  - Argument order matters: `RSA(65537, RSA512)` → `GNFS(512) 57.2 b`.
  - A small exponent is harmless only because it is below 16: `Factoring(RSA512, 3)` → 57.2 b.
  - Naming the parameters avoids the bug: `RSA(N, e)` with `params: N = RSA512, e = 65537` → 57.2 b.
- **Ground truth:** RSA is conventionally written with the modulus N and the public exponent e, where e = 65537 = 2^16 + 1 (RFC 8017 §3.1). A 512-bit modulus has about 57 bits of GNFS security (the tool's own `GNFS(512)`; RSA-155, 512 bits, was factored in 1999). An exponent is not a modulus size.
- **Family:**
  - the four sites above;
  - every estimator that picks "the first or last number ≥ 16" from positional assumption text: group order via `nums.first()` at `estimator.rs:2510-2511`, and RSA hint selection at `:1806-1815`;
  - positional reading of named arguments (AUD-EST-11).
- **Fix:** bind assumption parameters by declared signature (`RSA(modulus_bits, e)`) through the IR. Reject extra or ambiguous numeric arguments. Never infer a security size from "some number in the argument list".

### AUD-EST-13 — Unrecognized or missing group/modulus parameters still default to secure presets (ES-06 fixed incompletely)
- **Class/Sev:** SOUND-FP, HARDCODED, FAIL-OPEN / CRITICAL (false `✓ OK 128.0 b`, and `◐ PAR-BAKED` exit 0 where the stated parameters give `⚠ BURNT (WEAK)`). Spec 16 **ES-06** (✔) requires: "missing parameters ⇒ `E_ESTIMATOR_MISSING_PARAM`; defaults only if explicitly configured as a `profile` default, and labelled as assumed". The lattice families now meet that requirement; the group and RSA families do not, so I report it as **fixed incorrectly**.
- **Where:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:685-687` and `:700` (`estimate_pollard_rho`): `let Some(info) = lookup_curve_exact(curve_or_name) else { return (128.0, 0.0, "PollardRho/GGM(256-bit)"); };` and `_ => (128.0, 0.0, "PollardRho/GGM(256-bit)")`. Any unrecognized `params: G = <name>` gets 128 bits, with `conditional_on` left empty (`:2477-2488`).
  - `estimator.rs:2569-2579`: a factoring assumption without a recognized modulus becomes `GNFS(assumed N=3072)`, and a group without parameters becomes `PollardRho/GGM(assumed {lambda}-bit)` (`:2524-2530`). Both are "conditional", which AUD-EST-10's `all_unestablished` skip (`prover.rs:2405`) then exempts from the target check.
  - `estimator.rs:430-436` (`apply_param_pair`): only the keys `modulus`/`rsa_bits`/`n_bits`, or a value spelled `RSA512`/`RSA-512`, are read as a modulus size. `params: N = 512` is stored and then ignored.
- **Repro** (`/tmp/opencode/po-audit/w11/`, the same L2 template as AUD-EST-12, target 128):
  ```
  e.oven  assuming DDH(G)   params: G = MyGroup            → [◐ PAR-BAKED]  DDH(G) PollardRho/GGM(256-bit) 128.0 / 0.0 … ✓ OK   exit=0
          assuming DDH(G)   params: G = Z_p_star(512)      → [◐ PAR-BAKED]  DDH(G) PollardRho/GGM(256-bit) 128.0 / 0.0 … ✓ OK   exit=0
          assuming DDH(G)   params: G = P1922  (typo)      → [◐ PAR-BAKED]  … 128.0 … ✓ OK                                       exit=0
  a6.oven assuming Factoring(N)   params: N = 512          → [◐ PAR-BAKED]  Factoring(N) GNFS(assumed N=3072) 132.0 … conditional  exit=0
  d.oven  assuming Factoring(N)   (no params)              → [◐ PAR-BAKED]  GNFS(assumed N=3072) 132.0 … conditional           exit=0
          assuming DDH(G)         (no params)              → [◐ PAR-BAKED]  PollardRho/GGM(assumed 128-bit) 128.0 … conditional exit=0
  ```
  Duplicate keys are last-wins, as in AUD-EST-9: `params: G = P192, G = P256` → `P-256 128.0 ✓ OK`, exit 0.
- **Controls:**
  - `params: G = P192` (and `Curve.P192`, `secp192r1`, `P-192`, `p192`) → `PollardRho/GGM(P-192) 96.0 b`, `⚠ BURNT (WEAK)`, exit 4.
  - `params: modulus = 512`, `N = RSA-512` or `n_bits = 512` → `GNFS(512) 57.2 b`, `⚠ BURNT (WEAK)`, exit 4.
  - The lattice families fail closed as ES-06 requires: `MLWE(A)` with none, one, two or three of `n`, `k`, `q`, `eta` → `◔ UNDERBAKED Unestablished(missing-param)`, exit 3. Only all four give `CoreSVP(…)`. `LWE(n, q)` and `SIS(A)` without full parameters → `◔ UNDERBAKED`.
- **Ground truth:**
  - An unknown group name carries no security information. The GGM bound for a group of order ~2^b is b/2 bits, so "128" is an invented order of 2^256.
  - `Z_p_star(512)` is a finite-field group, where index calculus/NFS applies. A 512-bit field gives ≈ 57 bits under the tool's own GNFS formula, not 128.
  - `N = 512` states the modulus size. Replacing it with 3072 inverts the user's parameter.
- **Family:**
  - `estimate_pollard_rho`'s two fallback arms;
  - the "assumed" presets for `GroupDlog` (`:2524`) and `FactoringRsa` (`:2569`), whose "conditional" label is neutralized by AUD-EST-10;
  - the modulus key list at `apply_param_pair` (`:430`);
  - first-/last-wins on `G` (`:381-382` sets `group_param` from every value, and `:440-443` only when unset).
- **Fix:** as ES-06 specifies, an unrecognized or missing group/modulus parameter must give `E_ESTIMATOR_MISSING_PARAM` (or a configured, labelled profile default), never a numeric preset. Fixing AUD-EST-10 is a prerequisite, because the "assumed … conditional" path otherwise still passes.

### AUD-SLV-1 — `QF_LRA` and `QF_UFLIA` are advertised as built-in theories but nothing reaches them (LOW)
- **Class/Sev:** ELEGANCE, DRIFT / LOW
- **Where:** `compiler/crates/proofoven-solver/src/uf_lia.rs:517` (`solve_lra`) and `:1185` (`solve_uflia`) are re-exported at `lib.rs:76-78`, but have no caller in any other crate (`grep -rn "solve_lra\|solve_uflia\|uf_lia::"` outside `proofoven-solver` and tests → none). `LraResult::Unsat(String)` (`uf_lia.rs:501-505`) also carries no certificate, unlike SAT/BV `Unsat(LratProof)`.
- **Repro:**
  ```
  $ grep -rn "solve_lra\|solve_uflia\|uf_lia::" --include=*.rs compiler/crates | grep -v "/tests/" | grep -v "proofoven-solver/src/uf_lia.rs"
  compiler/crates/proofoven-solver/src/lib.rs:76:pub use uf_lia::{
  compiler/crates/proofoven-solver/src/lib.rs:78:    UfliaResult, solve_lra, solve_uflia,
  $ oven --format plain workers | grep proofoven-solver
   proofoven-solver       active   Pure-Rust CDCL SAT + independent LRAT verifier + QF_BV bit-blaster
  ```
- **Control:** `QF_FF` is reachable (`solve_ac4_linear_first` → `check_qfff_uniqueness`, `qf_ff.rs:1769`/`+338`, called from `bake.rs:6502`); SAT, BV and LRAT are reachable from `bake.rs`, `zk_detectors.rs` and `symmetric_trails.rs`.
- **Ground truth:** `docs/guide/05-proofs-and-baking.md:766` says "Built-in Tier-0 theories covering `QF_BV`, `QF_LRA`, `QF_UFLIA`, and `QF_FF`". The known DEEP-SLV-06 (`solve_uflia` false `Unsat`) is a correctness bug in code that, per the grep above, no verdict can reach.
- **Family:** any solver theory exported without a product caller.
- **Fix:** either wire the theories to a documented feature, with certificate-checked `Unsat`, or drop them from the docs and the public API.

### AUD-CA-5 — The attack engine misses the identity "cipher" under IND-CPA
- **Class/Sev:** INCOMPLETE-SILENT, UNCERTAINTY-HIDDEN / MED (the verdict stays a conditional `◐ PAR-BAKED`, and a static warning is printed, but the attack engine and the receipt both say nothing was found)
- **Repro** (`/tmp/opencode/po-audit/w/idenc.oven`):
  ```oven
  level L1
  scheme Id is SymEnc:
    keygen() -> Bits(8):
      k <-$ Bits(8)
      return k
    encrypt(m: Bits(8), k: Bits(8)) -> Bits(8):
      return m
    decrypt(c: Bits(8), k: Bits(8)) -> Bits(8):
      return c
  theorem t
    claim: Id is IND_CPA
    bound: 2^-100
  proof:
    by admit("x") | loss: 2^-100
  ```
  `oven --format plain attack idenc.oven` → `== ProofOven Attack [NO WITNESS [243ms]] ==`, exit 0. `bake --no-lean --target-bits 0` → `== ProofOven Bake [◐ PAR-BAKED [253ms]] ==`, `Status : NO ATTACK FOUND WITHIN MODEL`, together with `[W_SCHEME_DETERMINISTIC_ENCRYPT] … deterministic encryption is not IND-CPA` and `[W_SCHEME_UNUSED_PARAM] … k … never referenced`.
- **Where (absence):** grepping `compiler/crates/proofoven-cryptanalysis/src` for a left-or-right / identity / `c == m` distinguisher finds none. The static signals are computed in `proofoven-ir/src/schemes.rs:3500-3529` (`W_SCHEME_DETERMINISTIC_ENCRYPT`) but are not consumed by the attack battery.
- **Control:** `encrypt` = `return m xor k` (with `decrypt` = `c xor k`) → `🔥 BURNT` (the engine attacks the *stronger* scheme).
- **Ground truth:** for c = m, the IND-CPA adversary outputs b' = [c = m1] and wins with probability 1 (advantage 1). This is the most basic distinguisher (Katz–Lindell §3.2).
- **Family:** any `encrypt` that ignores the key; the static `W_SCHEME_UNUSED_PARAM` + `W_SCHEME_DETERMINISTIC_ENCRYPT` combination is detected but never converted into a witness. The same gap applies to **PRP** claims: a `BlockCipher` with `encrypt = m xor k` (`/tmp/opencode/po-audit/w8/ctlname.oven`) or `encrypt = m` (`idbc.oven`) claimed `PRP` → `oven attack` → `NO WITNESS`, although E(m1) ⊕ E(m2) = m1 ⊕ m2 is a 2-query distinguisher.
- **Fix:** add a generic left-or-right distinguisher (encrypt two distinct messages under the challenge key and compare to the challenge ciphertext; also compare `c` to `m`) to the L1 battery for every `SymEnc`/`PKE` IND claim. Treat "key unused in `encrypt`" plus an IND claim as a verified witness.

### AUD-PRV-9 — Degenerate bound constants become 0 (LOW)
- **Class/Sev:** SOUND-FN, INCOMPLETE-SILENT / LOW
- **Where:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1233-1285` (constant-loss check; message `"constant advantage loss {} exceeds claimed constant {}"`). The claimed constant is reported as `0` for `2^1000000`, `1/0` and `0/0`.
- **Repro** (`/tmp/opencode/po-audit/w/b.oven`: L2 two-hop admit chain, `bake --no-lean --target-bits 0`):
  ```
  bound 2^1000000, losses 1, 0 => 🔥 BURNT  claimed=`2^1000000` summed=`1` (bound INVALID) [E_REDUCTION_FALSIFIED] constant advantage loss 1 exceeds claimed constant 0
  bound 1/0,       losses 1, 0 => 🔥 BURNT  claimed=`1 / 0` … constant advantage loss 1 exceeds claimed constant 0
  bound 0/0,       losses 1, 0 => 🔥 BURNT  claimed=`0 / 0` … exceeds claimed constant 0
  ```
- **Control:** `bound: 1/2 - 1/2` with loss `1/4` → correctly normalized to 0 and rejected. `2**-100` → `✗ RAW` (rejected syntax, which is the right behaviour for nonsense).
- **Expected:** any advantage bound ≥ 1 is trivially valid. `1/0` and `0/0` are not numbers and should be a parse error (`✗ RAW`), not silently 0.
- **Family:** the constant evaluator behind `E_REDUCTION_FALSIFIED`'s "claimed constant" (f64 overflow/NaN → 0).
- **Fix:** evaluate bound constants in exact rationals with explicit overflow/undefined errors, and clamp advantages at 1.

### AUD-CRT-1 — V3 `verify-cert --source` ignores source level and open admits
- **Class/Sev:** FAIL-OPEN / HIGH. This may overlap the known "`verify-cert --source` … L0 downgrades"; I list it because it is the V3 path and involves an open `admit`.
- **Where:** `compiler/crates/proofoven-cli/src/bake.rs:8069-8205` (`check_cert_v3_source_binding`). The function checks only error diagnostics plus the lowering digest. It never checks `ir.level`, the prover verdict, or the admit count.
- **Expected:** `verify-cert --source` answers "does this source carry this certified theorem?". A source whose own bake is `◐ PAR-BAKED` because of an open admit does not.
- **Family:** the same binding omits the threat (AUD-THR-1) and the reduction body (AUD-PRV-5).
- **Repro:** `mac_l2_admit.oven` (the canonical PRF-MAC at `level L2`, last hop `by admit("todo")`): `bake` reports `◐ PAR-BAKED`, but
  ```
  $ oven --format plain verify-cert --rust --source mac_l2_admit.oven mac_orig.json
  == ProofOven Verify-Cert V3 (Rust-Checked: proofoven-certcheck) [✓ ACCEPTED] ==
  ```
- **Control:** the same file at `level L3` → `E_CERT_SOURCE_MISMATCH … E_L3_ADMIT_FORBIDDEN`.
- **Fix:** source binding requires L3, zero admits and a `Baked` prover verdict for the bound theorem; include the proof-chain shape in the digest.

### AUD-EST-1 — Estimator combines distinct advantage terms by `min`, not by a sum
- **Class/Sev:** SOUND-FP / HIGH (flips `MeetsTarget`)
- **Where:** `compiler/crates/proofoven-prover/src/estimator.rs:976-1106` (`worst_provable = min(...)`; the same pattern for constant/statistical terms at `:1129-1370`).
- **Repro** (`/tmp/opencode/po-audit/est/bound_sum.oven`):
  ```oven
  level L2
  game G0:
    a <-$ Z_q
    return a
  theorem four_terms
    assuming PRF(AES128), PRP(AES128), CRHF(SHA3_256), OWF(P256)
    claim: G0 ~=_c G0
    bound: Adv(PRF(AES128)) + Adv(PRP(AES128)) + Adv(CRHF(SHA3_256)) + Adv(OWF(P256))
    proof:
      by admit
    refine four_terms:
      target: classical 128 bits
  ```
  (The file also contains a `two_terms` variant.) `oven --format plain estimate bound_sum.oven` →
  ```
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(AES128)
   PRF(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK
  ```
  exit 0 (`MeetsTarget` in JSON).
- **Ground truth:** Σ of 4 terms ≤ 4·2^-128 = 2^-126, i.e. 126 bits; the two-term variant is 127 bits. Both are below a 128-bit target. The convention that a bound's bit security is `-log2` of the total advantage is used throughout concrete-security work (e.g. Bellare–Desai–Jokipii–Rogaway, FOCS 1997).
- **Control:** the same theorem with `bound: 4 * Adv(PRF(AES128))` (one term, coefficient 4; `/tmp/opencode/po-audit/w/sum4c.oven`) → `Provable: 126.0 b · Target: 128.0 b · Tightness Gap: 2.0 b`. So coefficients are summed correctly, and only *distinct* terms are min-combined.
- **Family:** every multi-term bound, including mixed computational and statistical terms.
- **Fix:** `bits = -log2(Σ_i c_i·2^{-b_i})`, computed with log-sum-exp over all terms.

### AUD-CA-1 — The L1 "exact rational TVD" theorem falsifier never evaluates the games
- **Class/Sev:** LABEL-ONLY, UNCERTAINTY-HIDDEN / HIGH. This is related to known DEEP-AUX-01 (the fabricated `RED-PSI-QUARTER` false BURNT), but here the problem is a false-negative / coverage claim, which DEEP-AUX-01 does not describe.
- **Where:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:253-436`. `inspect_theorem` only compares *declared* `| loss:` and `bound:` numbers. `witness_from_rat_violation` (`:439`) builds a *synthetic* two-outcome distribution `(loss, 1-loss)` vs `(0,1)`. The only other path is name-based (`prop_a2`, `psi_guess`, `guess`). Game bodies are never evaluated. Meanwhile the receipt at `witness.rs:443` says `"{theorem_count} theorem/lemma(s) (finite-domain exact rational TVD)"`.
- **Repro** (`/tmp/opencode/po-audit/me/tvd3.oven`):
  ```oven
  level L1

  game G0:
    x <-$ Bool
    return x

  game G1:
    return true

  theorem t
    claim: G0 ~=_c G1
    bound: 1/8
  proof:
    G0
      ~> G1 by admit("stat") | loss: 1/8
  ```
  `oven --format plain bake --no-lean --target-bits 0 tvd3.oven` →
  ```
  == ProofOven Bake [◐ PAR-BAKED [193ms]] ==
    [◐ PAR-BAKED] t  claimed=`1/8`  summed=`1/8`  (bound valid)
           exact rational TVD), 0 cipher/fn target(s) ...
  ```
  The receipt line from `tvd.oven` reads `Bounds : L1 bounded falsifier: … 1 theorem/lemma(s) (finite-domain exact rational TVD)`.
- **Ground truth:** exact enumeration gives TVD(G0, G1) = ½(|½−1| + |½−0|) = ½ > 1/8. For `tvd.oven` (`Bits(2)` with 3 mapped to 0) the exact TVD is 1/4 > 1/8, also not falsified. The same happens with `by stat_tvd (lemma)` (`tvd2.oven`).
- **Control:** the same file with `bound: 1/16` (declared loss 1/8 > declared bound; `/tmp/opencode/po-audit/w/tvd3c.oven`) → `🔥 BURNT … exact finite-domain TVD = 1/8 (0.1250) strictly exceeds`. The "exact TVD" reported is the *declared loss* (1/8), not the true TVD (1/2), which confirms that the games are never evaluated.
- **Family:** every theorem/lemma under the L1 falsifier; `witness_from_rat_violation` (`reduction_falsify.rs:439`) is shared with AUD-CA-4.
- **Fix:** for finite-domain games, actually enumerate both games (the evaluator can do this exhaustively), compute the exact TVD, and compare it with each hop's loss. Otherwise, remove the theorem count from the coverage receipt.

### AUD-EVAL-1 — `Pr[...]` comparisons hide the right-hand side's uncertainty and use point estimates for `==`/`!=` (broader than DEEP-EVAL-04)
- **Class/Sev:** UNCERTAINTY-HIDDEN, SOUND-FN / HIGH
- **Where:** `compiler/crates/proofoven-eval/src/eval.rs:9557-9640`
  ```rust
  BinOp::Eq => Ok((est - rhs).abs() <= 1e-12),
  BinOp::Ne => Ok((est - rhs).abs() > 1e-12),
  ...
  _ => return compare_stat_to_number(op, &li, ri.estimate).map(Value::Bool),   // stat vs stat: RHS CI dropped
  ```
- **Repro** (`/tmp/opencode/po-audit/me/prcmp.oven`, `prcmp2.oven`):
  ```oven
  fn coin() -> Bits(1):
    b <-$ Bits(1)
    return b

  test "identical fair coins: Pr[A] < Pr[B]":
    assert(Pr[coin() == 1] < Pr[coin() == 1])
  ```
  `oven --format plain --seed 9 test prcmp.oven` → `✓ PASS`, `== ProofOven Test [✓ 1 PASSED] ==`, exit 0. Over seeds 1..200: **pass=17 fail=19 inconclusive=164**. So 36 of 200 runs give a definite verdict about two identical distributions; the expected answer is always INCONCLUSIVE.
  `prcmp2.oven`: `assert(Pr[coin()==1] != Pr[coin()==1])` → `✓ PASS`; `assert(Pr[coin()==1] != 0.5)` → `✓ PASS`. Conversely, `assert(Pr[coin()==1] == 0.5)` (`pr.oven`) → `✗ FAIL (left: 0.496000 (95% CI [0.465086, 0.52694…`, i.e. a false failure even though 0.5 is inside the printed CI.
- **Control:** one-sided comparisons against constants far from the truth decide correctly (`/tmp/opencode/po-audit/r5/stat.oven`, 3 runs): `Pr[coin()==1] < 0.9` → `✓ PASS`, `< 0.1` → `✗ FAIL`; near-boundary `< 0.499` → `? INCONCLUSIVE`. A second `==` case there: the true `Pr[d4()==0] == 0.25` → `✗ FAIL` with CI `[0.230882, 0.28497…]`, which contains 0.25.
- **Family:** `eval.rs:9557-9640`: the `Eq`/`Ne` arms (point estimate) and the stat-vs-stat arm (RHS CI dropped), i.e. every `Pr[...]` comparison operator.
- **Why broader:** DEEP-EVAL-04 is described as `Pr[e1] == Pr[e2]` bypassing EV-01. This finding also covers `!=`, comparison against a constant (`== 0.5`, `!= 0.5`), and ordered comparisons between two estimates.
- **Fix:** do interval arithmetic on both sides. For two estimates, use a two-sample test (or difference CI). `==`/`!=` against an estimate should be INCONCLUSIVE unless the CI excludes, or is within a declared tolerance of, the value.

### AUD-STD-1 — `std.poly.ntt`/`intt`/`NTT_trace` are not the FIPS 203 NTT
- **Class/Sev:** DRIFT, HARDCODED / HIGH (broken documented feature)
- **Where:** `compiler/crates/proofoven-eval/src/gpu_kernels.rs:1985-1986` (`zeta_256() = 17^13 mod 3329`), `:1999-2068` (cyclic DIT `ntt_core_3329`); dispatched from `stdlib/math.rs:2297-2325`; `stdlib/trace_primitives.rs:496-535`. The docs claim, at `docs/stdlib/math-and-algebra.md:179` ("`ntt`/`intt` over `Z_3329` match FIPS 203 ML-KEM ring arithmetic bit-for-bit"), `docs/stdlib/README.md:91` and `docs/stdlib/post-quantum.md:82-83`.
- **Repro** (`/tmp/opencode/po-audit/kat/ntt_small.oven`):
  ```oven
  import std.poly.ntt
  v = [0 | _ in 0..256]
  v[1] = 1
  x = ntt(v)
  print("first8", str(x[0..8]))
  ```
  → `first8 [1, 939, 2865, 403, 2240, 2761, 2617, 561]`
- **Ground truth:** FIPS 203 Algorithm 9 (ζ = 17, `zetas[i] = 17^BitRev7(i) mod 3329`) applied to `f = X`, computed by me in Python, gives `[0, 1, 0, 1, 0, 1, 0, 1]`. ProofOven's own ML-KEM (`crypto.rs:3718-3739, 3848-3866`) uses the correct transform. The existing tests check only `intt(ntt(v)) == v`, and the test oracle `scalar_dft_3329` (`tests/phase6_zero_seam_parity_tests.rs:1451-1474`) encodes the same cyclic DFT.
- **Control:** ProofOven's ML-KEM (which has its own NTT) passes sizes/round-trip/implicit-rejection checks, and `intt(ntt(v)) == v` holds. The public transform is self-consistent but is not the FIPS 203 one.
- **Family:** `ntt`/`intt` (`stdlib/math.rs:2297-2325` → `gpu_kernels.rs` `ntt_core_3329`), `NTT_trace` (`stdlib/trace_primitives.rs:496-535`), and the parity-test oracle cited above.
- **Fix:** implement FIPS 203 Algorithms 9/10 (with incomplete NTT / base-case multiplication) and add KATs such as `NTT(X)` and negacyclic `X·X^255 = −1`, or rename the function as a generic cyclic DFT and remove the FIPS 203 claim.

### AUD-EST-2 — Target verdict uses rounded bits
- **Class/Sev:** SOUND-FP / MED
- **Where:** `estimator.rs:1831-1836` (`round1`) and `:1409-1410` store `overall_provable_bits = round1(worst)`; `proofoven-cli/src/estimate.rs:75-77, 1005-1007` compare that rounded value with the target. The component `meets_target` (`estimator.rs:1100`) uses the unrounded value, so the two disagree.
- **Repro** (`/tmp/opencode/po-audit/est/round.oven`): `bound: 1.03 * Adv(PRF(AES128))`, `target: classical 128 bits`, otherwise as in AUD-EST-1.
  ```
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(AES128)
   PRF(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0      0.0 b            128.0 / 64.0        ⚠ WEAK
  ```
  exit 0 (overall `MeetsTarget`).
- **Ground truth:** −log2(1.03·2^-128) = 127.957 < 128.
- **Control:** `bound: 1.5 * Adv(PRF(AES128))` (`/tmp/opencode/po-audit/w/r15.oven`) → `Provable: 127.4 b · Target: 128.0 b`, `⚠ WEAK`, so the overall status is right once the rounding no longer reaches 128.0.
- **Family:** every overall-status comparison that reads the rounded `overall_provable_bits` (`proofoven-cli/src/estimate.rs:75-77`, `:1005-1007`).
- **Fix:** keep full precision in the data model and round only for display; derive the overall status from the same unrounded comparison as the component status.

### AUD-EST-3 — `estimators:` override lookup ignores assumption parameters
- **Class/Sev:** NAME-BASED, TYPE-ERASURE / MED. This differs from the ES-02/DEEP-LAT-03 override-family bypass: here the parameters are ignored.
- **Where:** `estimator.rs:1852-1864`. The second loop matches on `parse_assumption_parts(k).0` (base name only).
- **Repro 1** (`est/ovr.oven`): `assuming DDH(P384)`, `bound: Adv(DDH(P384))`, `target: classical 192 bits`, `estimators: DDH(P256) = PollardRho(P-192)` →
  `DDH(P384)   PollardRho/GGM(P-192)   96.0 / 0.0 … ⚠ WEAK`, `Provable: 96.0 b`. The P-256 override was applied to P-384, whose native estimate is 192 b.
- **Repro 2** (`est/ovr2.oven`): `assuming DDH` (no group), `bound: Adv(DDH)`, `estimators: DDH(P384) = PollardRho(P384)` →
  `Provable: 192.0 b · Target: 192.0 b`, `DDH   PollardRho/GGM(P-384)   192.0 / 0.0 … ✓ OK`, exit 0.
- **Control:** bare `assuming DDH` without the override fails closed with 0 bits (Spec 16 ES-06 fixture behaviour).
- **Ground truth:** the generic DLog/DDH cost in a prime-order group of order ≈ 2^n is ≈ 2^(n/2) (Shoup, EUROCRYPT 1997), so P-384 ≈ 192 bits, P-256 ≈ 128 bits and P-192 ≈ 96 bits (cf. NIST SP 800-57 Pt. 1 Rev. 5, Table 2).
- **Family:** every `estimators:` override key with arguments (`estimator.rs:1852-1864` second loop), and AUD-PRV-2 (the same base-name-only matching in the prover).
- **Fix:** match overrides on the full canonical assumption signature; do not fall back to the family name when either side has arguments.

### AUD-EVAL-2 — `tvd` bootstrap CI excludes the true value 0 for identical distributions
- **Class/Sev:** UNCERTAINTY-HIDDEN, SOUND-FN / MED
- **Where:** `compiler/crates/proofoven-eval/src/stdlib/dist.rs:626-700` and `bootstrap_tvd_interval` (`:503`). This is a percentile bootstrap of the plug-in TVD estimator, which is biased upward and has its boundary at 0. The result is labelled a "95% CI".
- **Repro** (`/tmp/opencode/po-audit/me/tvdcmp.oven`):
  ```oven
  import std.dist.{tvd}
  fn coin() -> Int:
    b <-$ Bits(1)
    return int(b)

  test "identical coins: tvd < 0.001":
    s1 = [ coin() | _ in 0..2000 ]
    s2 = [ coin() | _ in 0..2000 ]
    assert(tvd(s1, s2) < 0.001)
  ```
  The default seed gives `✗ FAIL assertion failed (left: 0.015500 (95% CI [0.001000, 0.04550…`. Over seeds 1..60: **fail=22, inconclusive=38, pass=0**. With threshold 0.005: fail=3/60.
- **Ground truth:** the true TVD is 0. A valid 95% CI would contain 0 in about 95% of runs, so the `<` comparison would be at worst INCONCLUSIVE.
- **Control:** the same test with threshold `0.2` (`/tmp/opencode/po-audit/w/tvdc.oven`) → `✓ PASS`.
- **Family:** every user of `bootstrap_tvd_interval` (`dist.rs:503`), and any `tvd`-based `assert`/`property`.
- **Fix:** use a one-sided upper confidence bound for TVD (e.g. via DKW / per-cell binomial bounds) and set the lower bound to 0 unless a test rejects equality.

### AUD-EVAL-3 — `Int <<` wraps at signed 128 bits; other Int operators are unbounded
- **Class/Sev:** TYPE-ERASURE / MED
- **Where:** `compiler/crates/proofoven-eval/src/eval.rs:10749-10755`
  ```rust
  Value::Int(a) => { ... Ok(Value::Int(((a as u128) << s) as i128)) }
  ```
  versus the `Value::BigInt` arm (`bigint_to_value(b << s)`, exact). VM: `vm.rs:3608-3621` (`ShlImm` promotes i64→i128 and then wraps at 128 bits).
- **Repro:** `oven --format plain eval -- "<expr>"` (and `shl.oven` under `roast`/`--vm-strict`/`test`):
  ```
  (1 << 127) - 1                => -170141183460469231731687303715884105729
  (1 << 127) - 1 == 2^127 - 1   => false
  (1 << 126) << 1               => -170141183460469231731687303715884105728
  (2^126) << 2                  => 0     (control: 2^126 * 4 => 340282366920938463463374607431768211456)
  (2^127) << 1                  => 340282366920938463463374607431768211456   (BigInt path, exact)
  ```
  `test "shift equals multiply by power of two": x = 2^100; assert((x << 30) == x * 2^30)` → `✗ FAIL (left: 0 …)`; `oven check shl.oven` → `0 error(s), 0 warning(s)`.
- **Expected:** with `Int` documented as exact arbitrary precision, `x << k == x·2^k`. The result must not depend on whether the value happens to be stored as i128 or BigInt. A user writing the Mersenne prime as `(1 << 127) - 1` gets a negative number.
- **Family:** `eval.rs:10749` (`<<`), `:10828` (rotates on `Int`), `vm.rs:3608` (`ShlImm`).
- **Fix:** promote to BigInt on overflow (as `*` already does), or give `Int` a single explicit fixed width and wrap consistently in every operator.

### AUD-EVAL-4 — GF(2^n) coercion truncates instead of reducing and accepts foreign ring elements; non-monic polynomials accepted
- **Class/Sev:** TYPE-ERASURE, INCOMPLETE-SILENT / MED (related to, but separate from, the known `bits(x,n)`/`x:n` width corruption)
- **Where:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:706-723`
  ```rust
  Value::Int(n) => (*n as u64) & mask,
  Value::ModInt { val, .. } => { ... mod_norm(val, 2^deg) & mask }
  Value::GfElem { val, .. } => *val & mask,   // element of a different field
  ```
  and `math.rs:1582-1595` (`GF` constructor: a missing top bit is silently treated as monic).
- **Repro** (`/tmp/opencode/po-audit/me/gf.oven`: `const F = GF(2^8, 0x11B)`, `const H = GF(2^4, 0x13)`; `gfmix.oven`):
  ```
  F(256)          => GF(2^8)(0x00)        # x^8 mod 0x11B = 0x1b
  F(0x1FF)        => GF(2^8)(0xff)        # reduced: 0xe4
  F(2^70)         => GF(2^8)(0x00)
  F(-1)           => GF(2^8)(0xff)
  F(H(0xF))       => GF(2^8)(0x0f)        # element of GF(16) silently re-typed
  F(3) + Z(7)(6)  => GF(2^8)(0x05)        # Z(7) element mixed into GF(2^8)
  ```
  Controls: `F(3) + H(3)` → `error: incompatible GF fields`, `Z(13)(5)+Z(11)(5)` → `error: incompatible Z(n) moduli`, `Byte(256)` → `error: Byte value out of range`, `bits(258, 8)` → "no silent truncation" error, and `F(0x80) * F(2)` → `0x1b` (the field multiplication reduces correctly). `gfmix.oven`: `check` 0 errors; `test "GF(2^8) + Z(7) is rejected"` → `✓ PASS`; `assert(F(256) == F(0x1b))` → `✗ FAIL`.
  `import std.math.GF; F = GF(2^8, 0x1B); print(str(F(1)))` → `accepted GF(2^8)(0x01)`. The error text at `math.rs:1587` itself says the top bit "must be present".
- **Expected:** an element of GF(2^8) = F_2[x]/(p) is a residue mod p (Lidl–Niederreiter, *Finite Fields*, Ch. 1), so `F(256)` = x^8 mod 0x11B = 0x1b. Mixing elements of different fields/rings is a type error (as the `F(3) + H(3)` control already enforces).
- **Family:** `math.rs:706-723` (the three coercion arms), `math.rs:1582-1595` (the constructor), and AUD-EVAL-6's `as_u8` mod-256 reduction (`value.rs:252-273`).
- **Fix:** an Int→GF coercion should either reject values ≥ 2^n or reduce them modulo the field polynomial; cross-structure coercion (`ModInt`, other `GfElem`) should be an error; validate that the modulus has exact degree n.

### AUD-SYN-1 — Struct literals: duplicate, missing and unknown fields accepted
- **Class/Sev:** INCOMPLETE-SILENT / MED
- **Where:** not located (see Family). This is a behavioural finding, reproduced under `check`, `compile` and `roast`.
- **Repro** (`/tmp/opencode/po-audit/me/st.oven`):
  ```oven
  struct P:
    a: Int
    b: Int

  fn main():
    p = P { a: 1, a: 2, b: 3 }
    print(p.a)
    q = P { a: 1 }
    print(q.a)
    r = P { a: 1, b: 2, c: 9 }
    print(r.c)
  main()
  ```
  `oven --format plain check st.oven` → `0 error(s), 0 warning(s)`; `compile` → `✓ COMPILED (0 errors, 0 warnings)`; `roast` prints `1`, `1`, `9`.
- **Expected:** for a declared struct, the literal must list each declared field exactly once (as in Rust, Lean structure instances, or Cryptol records). For crypto specifications, a `Ciphertext { iv, ct }` that silently omits `tag`, or a typo'd field name, should be a compile error.
- **Control:** a well-formed literal works: `P { a: 1, b: 2 }` with `print(p.a + p.b)` → `3` (`/tmp/opencode/po-audit/w/stc.oven`).
- **Family:** I did not locate the lowering site (I could not find a dedicated struct-literal AST node in `proofoven-syntax/src/ast.rs`; the literal appears to be lowered as a generic record/map), so this is a behavioural finding.
- **Fix:** in the type checker, check struct literals against the declared field set (no duplicates, no missing fields, no unknown fields).

### AUD-VRD-1 — Receipt says "NO ATTACK FOUND" and labels the attack warning `✓ BAKED` after witnesses are demoted
- **Class/Sev:** UNCERTAINTY-HIDDEN, DRIFT / MED
- **Where:** `compiler/crates/proofoven-cli/src/bake.rs:2684-2687`
  ```rust
  if analysis.witnesses.is_empty() {
      analysis.horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
  }
  ```
  This runs after the unclaimed witnesses have been converted into `W_UNCLAIMED_ATTACK_FOUND` warnings, which keep a `✓ BAKED` `verdict_impact`.
- **Repro:** `/tmp/opencode/po-audit/me/l3corr.oven` (`level L3`, `scheme Toy is SymEnc` with `encrypt = m xor k` over `Bits(8)`, and a `decrypt` that is wrong for `k == 0x5a`):
  ```
  Verdict  ◔ UNDERBAKED ...
  [W_UNCLAIMED_ATTACK_FOUND] (warning · ✓ BAKED) Unclaimed attack witness [BRK-22] on `encrypt` ... recovered key `0x74` ... (measured advantage 1.00)
  Epistemic Horizon Receipt
    Status : NO ATTACK FOUND WITHIN MODEL
  ```
  (The L3 correctness gate itself correctly reports `E_L3_ADMIT_FORBIDDEN … decrypt(encrypt(m)) != m for some key/message`, which is a clean negative result.)
- **Expected:** a receipt that says "NO ATTACK FOUND" must not coexist with a reported attack witness (advantage 1.00) in the same run.
- **Control:** for comparison, the identity-encryption file in AUD-CA-5 prints the same `NO ATTACK FOUND WITHIN MODEL` when no witness exists at all, so the label does not distinguish "none found" from "found but demoted".
- **Family:** every demotion of a witness to `W_UNCLAIMED_ATTACK_FOUND` (`bake.rs:2684-2687` and the conversion just before it).
- **Fix:** the receipt label should reflect *all* attacks found (claimed or not), and demoted warnings should carry a neutral impact label, not `✓ BAKED`.

### AUD-EVAL-5 — `Bytes & / |` silently zero-extend unequal lengths (LOW)
- **Where:** `compiler/crates/proofoven-eval/src/eval.rs:10616-10628` (`eval_bin_bitand`) and `:10655-10667` (`eval_bin_bitor`).
- **Repro:** `hex"ff" & hex"0f0f"` → `0x000f`; `hex"ff" | hex"0f0f"` → `0x0fff`. Control: `hex"0102" xor hex"01"` → `error: xor_bytes requires equal-length byte strings, got 2 and 1`.
- **Expected:** the same equal-length rule as `xor` (control). Zero-extending silently changes a MAC/mask computation.
- **Family:** `eval_bin_bitand`, `eval_bin_bitor` (above); `xor` is the only bytewise operator with the check.
- **Fix:** apply the same equal-length rule to all bitwise byte operators.

### AUD-CLI-2 — `oven eval` and `oven attack` skip the static pre-heat gate (MED)
- **Class/Sev:** FAIL-OPEN / MED
- **Repro 1** (`/tmp/opencode/po-audit/me/xor.oven`: `fn mix(a: Bits(8), k: Bits(8)) -> Bits(8): return a ^ k`):
  `oven check xor.oven` → `[E_SYN_AMBIGUOUS_XOR] … 2 error(s)`; `oven roast xor.oven` → refuses (exit 1); but `oven --format plain eval xor.oven "mix(0x0f:8, 0x02:8)"` → `0xe1` (= 15², exponentiation), exit 0. `oven attack xor.oven` → `🔥 BURNT … [BRK-22] … recovered key 0x22`, exit 5, i.e. it attacks the exponentiation semantics that `check` rejects.
- **Repro 2** (`/tmp/opencode/po-audit/me2/aesprp_raw.oven`: `BlockCipher` that calls `AES128.encrypt(k, m)` positionally): `check` → `2 error(s)` (`E_AMBIGUOUS_ARG_ORDER`), `bake` → `✗ RAW`, but `oven --format plain attack aesprp_raw.oven` → `== ProofOven Attack [NO WITNESS [260ms]] ==`, **exit 0**.
- **Where:** `compiler/crates/proofoven-cli/src/roast.rs:342` (`cmd_eval`) and `compiler/crates/proofoven-cli/src/bake.rs:6637` (`cmd_attack`). Neither applies the pre-heat gate that `roast`/`test`/`bake` use.
- **Control:** `oven roast xor.oven` refuses (exit 1) and `bake aesprp_raw.oven` → `✗ RAW` (in the repros above).
- **Expected:** a program that fails static checking has no defined semantics in the language, so evaluating or attacking it reports on a program the language rejects.
- **Family:** AUD-TYP-1 (`Bits(8)` return of `300` silently becomes `0x2c` under `eval`).
- **Fix:** `eval` and `attack` should run the same pre-heat gate as `roast`/`test`/`bake`, and report RAW with a non-zero exit when it fails.

### AUD-DOC-1 — Stdlib documentation drift (LOW)
Each bullet below pairs the documented claim (doc file:line, i.e. the expected behaviour) with the observed command result. The ground truth for the DES bullet is the classic test vector. Fix for all bullets: generate API signature lines from the stdlib registry and run doc snippets as tests.
- `docs/stdlib/math-and-algebra.md:78` and `symmetric-encryption.md:184` cite `GF(2^128)` (GHASH), but `const G = GF(2^128, X^128 + X^7 + X^2 + X + 1)` gives `error: GF(2^n) supports 1 <= n <= 64, got n = 128`.
- `docs/stdlib/math-and-algebra.md:87` documents `gf_mul(a, b, poly)`, but `gf_mul(0x57, 0x83, 0x11B)` gives `error: gf_mul(a, b) expects 2 arguments` (the implementation, `math.rs:2042-2049`, is hard-coded to AES `gf_mul_u8`).
- `docs/stdlib/classical-and-legacy.md:143` gives `DES.encrypt(key_56, block_64)`, but the implementation (`legacy.rs:1294-1299`) takes `(block, key)`: the doc order returns `901da09f8ac703b0`; the actual order returns `85e813540f0ab405`, which is the classic DES test vector (key `133457799BBCDFF1`, plaintext `0123456789ABCDEF`).
- `docs/guide/01-syntax-and-basics.md:135` lists `PolyRing(Z_q, X^256 + 1)` as a type, but `const R = PolyRing(Z(17), X^4 + 1)` → undefined identifier ("Replace 'PolyRing' with 'pairing'").
- An ergonomics trap for Python users: `7 // 2` evaluates to `7`, because `//` starts a comment and silently drops the right operand. Floor division is `/`, as documented, but a lint for `<expr> // <expr>` on one line would catch this.
- `docs/stdlib/classical-and-legacy.md:330` says `AES_CBC_NoMAC` "requires block-aligned input; no PKCS#7", but a 3-byte plaintext gives `ctlen 16` and round-trips (`legacy_modes.oven:119-124`, `legacy.rs:995-998` pad).

---

## 3. Coverage

**What I audited myself:** evaluator arithmetic (`/`, `%`, `^`, shifts, rotates, `clmul`, Bytes ops, literal lexing/width suffixes, `Z(n)`, `GF(2^n)`), number theory (`mod_pow`, `mod_inv`, `crt`, `is_prime` including strong pseudoprimes, `totient`, `find_generator`, `is_primitive_root`, `egcd`), sampling distributions (`Bits`, `Z(n)` including a non-power-of-two 65-bit modulus, `uniform`, `cbd`, `Byte`), `Pr`/`tvd` statistical semantics, duplicate declarations, struct literals, the `^`-as-XOR check, CLI exit codes (check/test/roast/eval), the L3 correctness gate, the bake attack receipt, the L1 TVD falsifier, and a read of the LRAT checker (`proofoven-solver/src/lrat.rs`).

**Subagents (results reconciled and re-run by me):**
- **Stdlib KATs:** SHA-256/SHA3-256 (14 lengths), BLAKE3, HMAC-SHA256 (RFC 4231 1–7 plus edge keys), AES-128/256 (FIPS 197), AES-GCM (NIST, odd IVs, 24 random cases, tamper rejection), ChaCha20 / ChaCha20-Poly1305 (RFC 8439 plus boundaries, tamper rejection), AES-CMAC (RFC 4493), CTR/CFB/OFB (SP 800-38A), SPECK (3 sizes), Ascon-AEAD128 (169 KATs) and Ascon-Hash256 (83 KATs), P-256/P-384/Ristretto255 arithmetic, BLS12-381 behaviour, ML-KEM sizes/roundtrip/implicit rejection, RSA-OAEP/PSS interop with `cryptography`, MD5/SHA1/CRC32/RC4/DES/3DES, Shamir/GM/Rabin/Paillier/ElGamal round-trips, and GF/matrix/poly helpers. **All matched except NTT and the doc drift above.**
- **Estimator/lattice:** ML-KEM-512/768/1024 = 117.7/181.0/253.5 b classical (Kyber round-3 spec ≈118/183/256), ML-DSA, SLH-DSA, the GNFS formula (matches its own stated formula; its offset vs NIST is known as R5-EST-02), AES/SHA/EC values, a 120-tuple MLWE monotonicity sweep (monotone, no NaN/inf), LLL (Lovász condition and size reduction checked exactly with Fractions on 18 random bases), HNF (21 cases against an independent Python implementation), q-ary lattices (44 cases), SVP/CVP against brute force, dual identity, and `Lattice.sample_gaussian` χ² tests. **All clean.**
- **Prover/bake:** findings AUD-PRV-1..6, AUD-CLI-1, AUD-CRT-1.

**Hypotheses tested that turned out not to be bugs (with evidence):**
- Floor division and modulo semantics: `-7/2 = -4`, `-7%2 = 1`, `-3%-5 = -3` (as documented).
- `GF(2^8, 0x11A)` (reducible) is rejected; `F(0x57)*F(0x83) = 0xc1`, `F(0x53)^-1 = 0xca`, `F(0x57)/F(0x83) = 0x38` (checked in Python); `GF(2^64)` inverse of x is correct.
- `Z(6)(2)^-1` and `Z(7)(0)^-1` are rejected; `Z(7)(2)^(2^200) = 2` is correct; cross-modulus `Z(n)` addition is rejected.
- `bits(258,8)`, `Byte(256)`, and over-wide or zero-width bit literals are all rejected.
- Duplicate `fn`/`const`/`game` declarations → `E_DUPLICATE_DECL`.
- The L3 exhaustive correctness gate does catch a decrypt that fails on a single key.
- `oven check`/`test`/`roast` exit non-zero on errors, failures and aborts.
- `cbd(2)` histogram ≈ (1,4,6,4,1)/16; uniform `Z(3)`, `Z(2^64+13) mod 3`, `uniform(1..=3)`, `Bits(2)`, `Byte` all look unbiased.
- The LRAT checker (`lrat.rs:65-233`) by reading: it requires step IDs > the original count with no duplicates, does RUP with every hint either unit or the last one falsified, and requires the final empty clause. I found no soundness hole (read-only).
- Lattice reductions, enumeration and sampling: clean (see the subagent list above).
- **Second pass (my own, no subagents):**
  - V3 Slice 1 on `examples/22_saffron_pke.oven` under 9 semantic mutations: pk = g; constant r; a reduction independent of b; a reduction using X instead of Z; carrier `pk^r`; mask `g^r`; and ciphertexts extended by `pk^r`, `m` or `g^r`. All were rejected with `◔ UNDERBAKED` (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`). Clean.
  - Bound comparison with 17 loss/bound pairs (degree, exponent, coefficient, duplicated terms, `2^(lambda/2)`, `2^lambda^2`, `(2q)^2`, `(q^2)^2`, `(q/2^λ)^(1/2)`): all correctly `(bound INVALID)`. The only false acceptance is the `(a*b)^k` vs `a*b^k` shape (AUD-PRV-4).
  - Missing or wrong `assuming` → `E_ADEQ_UNDECLARED_ASSUMPTION`; a 16-bit tag in V3 Slice 2 is rejected. Clean.
  - No attack false positives on real AES-128 as `BlockCipher`/PRP or on AES-CTR with a random 128-bit IV as IND-CPA.
  - Tab/space mixing and inconsistent dedent are rejected by the parser; duplicate or unknown `refine` blocks → `E_DUPLICATE_DECL` / `E_REFINE_UNKNOWN_TARGET`.
  - Property counterexample shrinking works (`[200]` for `x < 200`).
  - Example verdict sweep (all 22 `examples/*.oven`): only 15 and 17 deviate from their headers (AUD-DOC-2).
  - **Third pass, clean results:**
    - `egg` correctly rejects sample reuse `(k,k)` vs `(k1,k2)`, `k||0` vs `0||k`, `a−b` vs `b−a`, tuple swaps, `Bits(8)` vs `Bits(16)`, `(m xor k, k)` vs `(k,k)`, and `k & 0x0f` vs `k`.
    - The `reduce` endpoint check catches a 1-bit ideal mask (`prf_leak.oven`).
    - An admitted lemma propagates (`E_PROVER_UNPROVED_LEMMA`); admits at L3 are forbidden.
    - V3 cert binding rejects edits to the theorem or scheme name, the notion, the refine target, `q_V` and `secparam`.
    - Recursion overflow is a clean error; `lagrange_interp` with duplicate x (mod p) is rejected; strings, escapes and Unicode `len` behave sensibly.
  - **Fourth and fifth passes, clean results:**
    - Shamir (Slice 3b) protocol-side mutations are all rejected: `r <-$ Z(16)`, `r * 0`, `secret * r`, `s2 = secret`, `r = 5`. Dropping corruption cases → `E_PROVER_MISSING_CORRUPT_CASE`.
    - ElGamal Slice 1 ideal mask `Z(2)` / `uniform(0..2)` / `bernoulli` / `g^(b+1)` → `🔥 BURNT` endpoint mismatch; real-side domain changes fail closed.
    - Slice 4 encrypt data flow: DEM keyed by `c_kem` or `pk`, plaintext returned, `ss` returned → all UNDERBAKED.
    - Quantum targets: DDH under `quantum`/`pq` → `E_ADEQ_QUANTUM_BROKEN_ASSUMP`; the PRF gets Grover-halved (`128.0 / 64.0`).
    - Determinism: 3 runs × 3 canonical files give byte-identical V3 certificates.
    - One-sided statistical asserts decide correctly or inconclusively (`==` is AUD-EVAL-1).
    - `fmt --write` preserves verdicts and semantics on 9 files, including tab-indented ones (tab = next multiple of 4, `lexer.rs:385`). CRLF and tabs bake identically; a UTF-8 BOM gives `✗ RAW`, a cosmetic issue.
    - FROST and AdaptorSig verify/pre_verify reject wrong messages, keys and witnesses. `MLDSA`/`SLHDSA` are documented as "planned stdlib" and are absent.
  - **Sixth pass ("weird" questions), clean results:**
    - Negative hop losses are rejected by every verified L3 tactic: `reduce` → `E_PROVER_REDUCE_INVALID_LOSS`; `bad_event` → `E_PROVER_BAD_EVENT_INVALID_LOSS`; `egg`/`canonicalize` → `E_PROVER_REWRITE_NONZERO_LOSS`. Cancellation (`1/2` then `-1/2` → `summed=0 (bound valid)`) works only on L2 `admit` hops, which I take to be inside the known negative-term family (DEEP-LAT-05).
    - Lemma cycles (`l1 using l2`, `l2 using l1`) → `E_PROVER_UNPROVED_LEMMA`.
    - Duplicate `assuming PRF(F), PRF(F)` is harmless.
    - Comment syntax inside bounds: `//` and `/* */` really comment (and then the bound fails as expected); `#` and `--` → `✗ RAW`.
    - `secparam lambda = 0/-1` → `⚠ BURNT (WEAK)`; `target: classical 0/-5/124.9 bits` → `✗ RAW`; `target 1000000 bits` → WEAK.
    - Equality across kinds is principled: `true == 1`, `[1,2] == (1,2)`, `hex"01" == 1` and `"1" == 1` → incomparable-type errors; `{1,1} == {1}`; `hex"0001" != hex"01"`. A `Bits(8)` vs `Bits(128)` tag comparison is a static `E_TYPE_MISMATCH`.
    - FROST/AdaptorSig verification rejects wrong messages, keys and witnesses.
    - Tab indentation is deterministic (tab = next multiple of 4).
    - `fmt` preserves semantics.
  - **Rounds 7–8 (symbols, names, memory), clean results:**
    - Evaluator precedence is conventional: `^` is right-associative (`2^2^3` = 256), `/` and `*` are left-associative, and `0b`/`0o`/`_`/`1e3` literals parse. Unusual bound shapes fail closed (`Provable: unverified (nominal 0.0 b)`) rather than open.
    - All non-ASCII in code is rejected (except bidi in comments/strings, AUD-SYN-2).
    - Value semantics: a callee mutating a list argument, `b = a; b[0] = 7`, and map-element mutation never alias, under both tree-walker and VM. There is no hidden global state across calls; a `const` element assignment is a silent local shadow, which is a cosmetic issue.
    - Every degenerate runtime distribution is rejected with a clear message (`{}`, `[]`, empty ranges, `Z(0)`, `bernoulli(1.5)`, `discrete_gauss(≤0)`); `Z(1)`, `Bits(0)` and `cbd(0)` return their single value.
    - Out-of-range thresholds `4-of-3`, `1-of-4`, `1-of-0` and `-1-of-3` are rejected.
    - A user-declared assumption is used for endpoint checking: a false `DDH` with a leaked exponent cannot be used to reduce. Curiously, a *verbatim* local copy of the stdlib `DDH` also yields `🔥 BURNT E_PROVER_REDUCTION_ENDPOINT_MISMATCH` on `examples/12` (`/tmp/opencode/po-audit/w8/userddh_std.oven`). This is fail-closed, but a false BURNT; I have not pinned down the intended binding semantics, so it is recorded here rather than filed.
  - **Rounds 9–10 (parameter spellings, certificate JSON), clean results:**
    - Hand-edited V3 certificate JSON (prf_mac) under 25 edits is rejected with and without `--source`: changed `tag_bits`, `q_v`, `q_t` or guess fraction (including a scaled-equal `32/2^129`); `"016"`, `"+16"` and `" 16"` numerals; duplicate JSON keys; an unknown extra field; kind case; a float or negative value; a swapped `EqTag`; a zeroed or upper-cased digest; `schema_version 4`; an empty array. A certificate for another file, or a mixed array, → `E_CERT_SOURCE_MISMATCH`.
    - `target:` spellings are strict: `classical 128`, `2^7 bits`, `0x80`, `1.28e2`, `128 bit`, `16 bytes`, map forms and duplicate keys → `✗ RAW`.
    - `property` `trials` must be a positive integer literal (0, −5, 1.5, `2^4`, duplicate and misspelled names are rejected). `assert` on `0`, `""`, `[]`, `None` or `x - x` fails.
    - `--seed` parsing is strict (overflow, `0x`, `1e3`, `0b…` and `-1` are rejected), apart from the replay issue AUD-TEST-2.
    - MLWE parameter sweeps: swapped `k`/`n` give the same Core-SVP value (it depends on k·n); a non-prime `q = 3328` is estimated normally, which is fine for Core-SVP; `eta ∈ {0, -2, 2000}`, `q = 1` and missing or extra arguments fail closed.
  - A proof-less theorem (`claim:` + `bound:` and no `proof:`) at L1/L2 is `◐ PAR-BAKED` exit 0 with "Provable = claimed bound", labelled "conditional". I did not file this, since it is labelled conditional, but it is a self-asserted bound worth noting.

**Round 12: Lean and solvers (previously deferred; both are in the prompt's scope, §1 and §10):**
- **Lean:** `lake build` (Lean `v4.16.0`) succeeds. There is no `sorry`, `axiom`, `opaque`, `native_decide`, `implemented_by` or `@[extern]` outside comments in `lean/` (27.9k lines). `--certify-both` reports `axioms: [Quot.sound, propext]`.
- **Lean differential:** I re-ran every V3-path critical under the real kernel (`bake --certify-both`, and `--certify-lean` for CLI-1):
  - PRV-2 `elgamal_assump_mismatch`, PRV-3 `mac_bound_hidden_t0` (`--target-bits 0`), PRV-5 `mac_mut_reduction`, PRV-6 `shadow_mac_ab`, EST-4 `mac40`, EST-5 `qneg` and `qv40`, SIM-1 `a_sim_z2`/`l2_sim_bool`, and SIM-2 `k_recv_const`: **all ten are `✓ BAKED`, "Dual-Certified (Rust + Lean 4)", exit 0**.
  - CLI-1 `mixed_direct_v3` is `◌ PROOFED` exit 0 under all three modes.
  - Rust and Lean therefore agree; I found no Rust/Lean drift. The kernel cannot catch these bugs, because they sit in the trusted lowering or in what the kernel's statement can express (SIM-1 and PRV-5 notes).
- **Solvers:** a scratch differential harness (`/tmp/opencode/po-audit/solv/`, outside the repo, path dependency on `proofoven-solver` with default features) found no discrepancies:
  - 3,000 random CNFs (1–12 variables, clauses of 1–4 literals; 1,469 SAT / 1,531 UNSAT), each solved by both `solve_sat` (pure-Rust CDCL) and `solve_cnf_best` (bundled CaDiCaL) and checked against brute force;
  - 1,500 random QF_BV problems (widths 1–4, 1–3 variables, every operator including `Extract`/`Concat`, rotates and shifts ≥ width; 942 SAT / 558 UNSAT), checked against brute force with my own evaluator;
  - every `Unsat` LRAT proof passed `verify_lrat`;
  - 24 edge cases: 64-bit wrap and shifts, mismatched or invalid widths → `Unknown`, empty `And`/`Or`, empty clauses, `0` literals → `Unknown`, `num_vars` smaller than the literals used. All are sensible, except that an over-wide `Const(300, 4)` is silently reduced mod 2^4. That is internal API only and not filed.
- **Solver consumers:** every product consumer of `Unsat` re-verifies the LRAT proof and maps a failure or `Unknown` to an error or "not applicable" (`symmetric_trails.rs:576-585`, `zk_detectors.rs:1730-1742`), so I found no fail-open. The AES wide-trail CNF (`symmetric_trails.rs:488-523`) is a tautology independent of `min_active`; that is the known DEEP-SLV-09, not filed. The `bake` QF_BV self-check probe only runs without a user file (TOOL-03), so it is fine.
- **Not covered in Round 12:** HiGHS vs branch-and-bound MILP differential; QF_FF Gröbner/AC4 beyond the known DEEP-SLV-02/03/07 items; Lean-side review of `CoreV3Correct`/`Hybrid` statements beyond the two above.

**Not audited / lower priority:** symbolic MSR / ZK AC4 / QF_FF solver internals beyond the items above, the `cook`/latex/wasm surfaces, and peripheral UI (website, studio, editors, pantry, tui) as directed by the gate. Engine adapters (Tamarin/ProVerif/…) don't exist yet (known S17-A-04).

## 4. Could not verify
- Deterministic ML-KEM ACVP keyGen/encaps vectors: the CLI exposes no seed/`d`/`m` injection, so I checked only sizes, round-trips and implicit rejection.
- SHA3-512/SHAKE are internal only (exercised indirectly via ML-KEM). `SHA512`, `Ed25519`, `X25519`, `HKDF`, `Argon2id` and `Schnorr` are metadata-only (`runtime_backed: false`), so no runtime KAT was possible. PBKDF2, scrypt, SipHash, KMAC and AES-SIV are not implemented.
- No external lattice-estimator, Tamarin, ProVerif or EasyCrypt was installed, so estimator checks are formula-level against published numbers.
- AUD-SYN-1: I did not locate the exact lowering site of struct literals.
- AUD-CRT-1 may overlap the known "`verify-cert --source` … L0 downgrades" item; the orchestrator should check whether that item covers the V3 path.

## 5. Randomized exploration log (selected)
| Question | Experiment | Answer |
|---|---|---|
| Does `<<` on Int agree with `*2^k`? | 30 expressions at the i128 boundary, plus roast/VM/test | No: it wraps (AUD-EVAL-3) |
| What does `F(256)` mean in GF(2^8)? | Constructor on out-of-range ints, other fields, `Z(7)` | Truncation and silent cross-structure coercion (AUD-EVAL-4) |
| Is `Pr[A] < Pr[B]` honest for identical A and B? | 200 seeds | Definite answers in 18% of runs (AUD-EVAL-1) |
| Is `tvd` on identical samples ever "certainly > 0"? | 60 seeds × 2 thresholds | 37% definite FAIL at 0.001 (AUD-EVAL-2) |
| Does the L1 TVD falsifier evaluate games? | Bool-vs-constant games, bound 1/8; source read | No; declared numbers only (AUD-CA-1) |
| Can game equality be fooled by container kinds? | list/set/tuple, float/str returns under `by egg` | Yes (AUD-PRV-1) |
| Are assumption parameters bound in reductions? | `for DDH(H)` vs `assuming DDH(G)` | Only if both sides spell them out (AUD-PRV-2) |
| Do multi-term bounds lose union-bound bits? | 2- and 4-term 128-bit sums | Yes; min only (AUD-EST-1) |
| Is the public NTT the FIPS 203 one? | `ntt(X)` vs a Python FIPS 203 Alg. 9 | No (AUD-STD-1) |
| Are struct literals checked? | Duplicate, missing, extra fields | No (AUD-SYN-1) |
| Can `refine` change λ underneath a certified theorem? | `secparam 40` + `profile: lambda = 256` on the V3 PRF-MAC | Yes: `✓ BAKED`, 252 b vs a certified 2^-36 (AUD-EST-4) |
| Is the adversary class in `threat` used? | `unbounded`, `passive eavesdropper`, `QPT` | Only QPT is used (AUD-THR-1) |
| Do output widths bound CR claims? | 16-bit hash claimed CR at 2^-128 | No; collision after 443 messages (AUD-CA-2) |
| Does `Bits(8)` behave like other widths? | Width sweep 1,7,8,9,16,128 | No: only 8 fails, and it burns a correct hash (AUD-EVAL-6) |
| Does a tiny nonce space trigger anything? | 1-bit HMAC-CTR IV; 8-bit GCM nonce | No (AUD-CA-3) |
| Do examples match their own headers? | Bake all 22 examples | 15 and 17 do not (AUD-DOC-2) |
| Does V3 Slice 1 resist ElGamal-variant mutations? | 9 mutations of example 22 | Yes (clean) |
| Do `attack`/`eval` honour static errors? | RAW files | No (AUD-CLI-2) |
| Do sampling-distribution arguments survive game lowering? | 13 distribution pairs under `===`/`egg` | 9 erased (AUD-PRV-7) |
| Are looser true bounds accepted? | 6 claimed bounds on the V3 MAC; 5 lemma bounds | Only exact shapes are accepted (AUD-PRV-8) |
| How are decimal bounds parsed? | 13 decimal/rational pairs | Three inconsistent parsers; fabricated BURNT (AUD-CA-4) |
| Do `in`/`len`/`\|·\|` work on ranges and domains? | 13 expressions; ECDSA-style guard | No (AUD-EVAL-8) |
| Is the notion checked against the kind? | `BlockCipher` with 6 notions | No (AUD-IR-1) |
| Can an inconclusive assertion hide a failure? | `Pr` assert followed by `assert(1==2)` | Yes (AUD-TEST-1) |
| Does a non-terminating method stop? | `while x >= 0` in `encrypt`, with and without `max_steps`/`falsify_budget_secs` | `bake` never stops; under `test` the budget turns into a false FAIL (AUD-ROB-1) |
| What does a V3 certificate bind? | 8 source edits | Everything except the threat (AUD-THR-1) |
| Does the Slice 3 simulator's own distribution matter? | `Z(2)`/`Bool`/`Bits(1)`/`Bits(4)` on OTP and Shamir | No: certified TVD=0 (AUD-SIM-1) |
| Are honest outputs part of "realizes"? | Receiver outputs 0 / nothing / wrong `deliver` | No (AUD-SIM-2) |
| Are `Byte[n]`, `Nat` and list element types enforced? | 9 return/argument mismatches | Partly: `Bits`/`Int`/`Bool`/tuples yes; `T[n]`, `Nat`, lists no (AUD-TYP-1) |
| Does the mutation gate measure what it claims? | Rename `pad` → `mask`; known survivors | Text-matched operators; 100% regardless (AUD-MUT-1) |
| Does `oven diff` see semantic edits? | 6 single-line security edits | Only threat edits are seen (AUD-DIFF-1) |
| Is the pipeline deterministic? | 3× cert emission on 3 files; 5× statistical test | Yes (clean) |
| Does `fmt` preserve meaning? | 9 files incl. tab-indented | Yes (clean) |
| Does Slice 4 check the encrypt data flow? | 4 key/plaintext-leak mutants | Yes (clean) |
| Can a negative or fractional query count help? | `q_V` ∈ {16, 1, 0.5, 0, −16, −2^100, 1.5, 2^200} at targets 124/126 | Yes: `q_V < 1` → false `✓ BAKED` (AUD-EST-5) |
| Are `Adv(...)` arguments case-sensitive? | `Adv(PRF(f))` vs proof `Adv(PRF(F))`; `Q_v` vs `q_V` | Assumption arguments no (AUD-PRV-2 family); variables yes |
| Does the attack engine catch the dumbest cipher? | `encrypt = m` vs `m xor k` under IND-CPA | No for identity, yes for XOR (AUD-CA-5) |
| What do absurd bound constants mean? | `2^1000000`, `1/0`, `0/0`, `-1`, `2^-(2^64)`, `2**-100` | Overflow/undefined → 0 (AUD-PRV-9); others sensible |
| Can losses cancel? | negative losses on admit/reduce/bad_event/egg/canonicalize | Only on L2 admits (known family); L3 tactics reject (clean) |
| Is circular reasoning accepted? | lemma cycle; theorem citing itself | No (clean) |
| Do prover and estimator agree on precedence? | `2^2^7`, `a/b*c`, `a/(b*c)` in loss vs bound | Comparison sound; display drops parens (AUD-PRV-4); `2^2^7` ≠ `2^128` structurally (AUD-PRV-8) |
| Can lookalike or invisible characters change meaning? | Cyrillic, ZWSP, NBSP, fullwidth, U+2212, RLO/LRI | All rejected except bidi in comments and strings (AUD-SYN-2) |
| What is λ when it is an expression or undeclared? | `40`, `20+20`, `2^5+8`, `40+0`, `kappa`, absent | Anything but `n`/`a^b`/`a/b` becomes the target (AUD-EST-6) |
| Is λ per module? | Two modules with λ = 128 and 40, both orders | No: the first module wins (AUD-EST-7) |
| Does a stdlib-named user declaration get stdlib credit? | XOR `scheme AES128`; constant `fn SHA256` | Yes (AUD-EST-8) |
| Are arguments aliased? | Mutation in callee, copy, map element | No (clean) |
| What do odd thresholds mean? | `0/1/3/4-of-3`, `1-of-2/4/0`, `-1-of-3` | Mostly rejected; `1-of-2` rewritten (AUD-THR-2) |
| Can an unexecutable game be proven equal to a real one? | Empty range, bad `bernoulli`/`gauss`/`Z(0)` | Empty range yes (AUD-PRV-7); others fail closed |
| Do duplicate game/fn/const names shadow silently? | Two `game G1` | No, `E_DUPLICATE_DECL` (clean) |
| Does `GF(2^8, 0x11A)` get rejected? | Construct the field | Yes, reducible-polynomial error (clean) |
| Do `Z(n)`/`Bits`/`cbd` samplers look unbiased? | 25k–40k samples each | Yes (clean) |
| Are `q` and `q_H` distinct parameters? | `q`/`Q`/`qh`/`QH` vs `q_H` in profile and bound, both orders, duplicates | No: one slot, last write wins (AUD-EST-9) |
| What does an unevaluable-but-declared term do? | `q_H * delta`, `q_H * 2^-40`, `delta`, 6 `delta` spellings, vs `q_H / 2^40` | Lone term → `◌ PROOFED` exit 0; `estimate` exits 4 (AUD-EST-10) |
| Do named assumption arguments bind by name? | `MLWE` with 15 positional/named/odd argument lists | No; positional (AUD-EST-11), fail-closed |
| Does `q_V` spelling reach the certificate? | `2^40`, `Q_V`, `…0.0`, `1_099_…`, literal | Only a bare literal does (AUD-EST-5 family) |
| Can a hand-edited V3 certificate pass? | 25 JSON edits, with and without `--source`; foreign/mixed arrays | No (clean) |
| Are `target:` and `trials` spellings strict? | 19 target forms; 8 trials forms; 10 falsy asserts | Yes (clean) |
| Can an os-seeded run be replayed? | `--seed os`, then the printed seed, ×2 | No (AUD-TEST-2) |
| Code read: every hand-rolled parameter parse in the estimator | ~60 sites (`eval_numeric_str`, `explicit_params`, `key_norm`, `unwrap_or` defaults) in 8 files, then targeted repros | RSA exponent read as modulus (AUD-EST-12); group/RSA presets (AUD-EST-13); lattice fails closed (clean) |
| Does the real Lean kernel reject what the Rust checker accepts? | All 10 V3-path critical repros under `--certify-both`; CLI-1 under `--certify-lean` | No: all Dual-Certified (no drift; bugs are upstream of the kernel) |
| Are SAT/BV answers correct? | 3,000 CNFs × 2 backends; 1,500 QF_BV problems; 24 edge cases; LRAT re-check | Yes (clean) |
| Are all advertised solver theories reachable? | grep of callers; `oven workers`; guide §05 | `QF_LRA`/`QF_UFLIA` are not (AUD-SLV-1) |

### Convergence by round
| Round | Focus | New CRITICAL | New HIGH | New MED/LOW |
|---|---|---|---|---|
| 1 (with subagents) | prover/bounds, certs, estimator, KATs | 7 | 6 | 8 |
| 2 | estimator precedence, threat, CA, eval | 1 (AUD-EST-4) | 2 | 5 |
| 3 | game equivalence, bound order, decimals, eval domains | 1 (AUD-PRV-7) | 3 | 3 |
| 4 | Slice 3 simulation, Slice 1/4 mutations | 2 (AUD-SIM-1/2) | 0 | 0 |
| 5 | typechecker, mutation gate, diff, determinism, fmt, quantum, stat tests, signatures | 0 | 0 | 3 |
| 6 ("weird") | absurd/negative/fractional parameters, case, comments, cycles, cross-kind equality, trivial ciphers | 1 (AUD-EST-5) | 0 | 2 (AUD-CA-5, AUD-PRV-9) |
| 7 ("weird": symbols) | precedence, number formats, Unicode/bidi, λ as expression or undeclared | 1 (AUD-EST-6) | 0 | 1 (AUD-SYN-2) |
| 8 ("weird": names & memory) | stdlib shadowing, multi-module λ, aliasing, global state, thresholds, empty distributions, user assumptions | 1 (AUD-EST-7) | 1 (AUD-EST-8) | 1 (AUD-THR-2) |
| 9 ("weird": parameter spellings) | profile key aliases/duplicates, `delta`/product shapes, lattice argument forms | 2 (AUD-EST-9/10) | 0 | 1 (AUD-EST-11) |
| 10 ("weird": certificate files & CLI inputs) | hand-edited V3 JSON, `q_V` spellings into the certificate, `target`/`trials`/`assert`/`--seed` edges | 0 | 0 | 1 (AUD-TEST-2), plus an AUD-EST-5 family extension |
| 11 (systematic code read of estimator parameter parsing) | every parameter-parse site, then a repro per suspicious branch | 2 (AUD-EST-12/13) | 0 | 0, plus EST-6/EST-9 family extensions |
| 12 (Lean kernel + solvers) | `lake build`, axiom scan, kernel statements, `--certify-both` on every V3 critical; SAT/BV differential vs brute force | 0 | 0 | 1 (AUD-SLV-1), plus kernel-level notes on SIM-1/PRV-5 |

The critical rate is falling. Round 4's two criticals came from the one V3 slice (3, simulation) that had not been mutated before. Round 5's new question types produced only MED findings, and the previously probed slices (1, 2-binding, 4) held under fresh mutations. Round 6 (deliberately odd inputs) produced one critical, of a kind already seen in EST-4. Every CRITICAL falls under one of three root causes:
- **(a) Lossy canonicalization.** Distributions, containers, assumption parameters, parenthesization, or the simulator domain are dropped before comparison (PRV-1/2/4/7, SIM-1).
- **(b) Checks keyed to the benchmark's shape rather than its semantics** (PRV-5, PRV-6, SIM-2, CLI-1, and the MED-level MUT-1).
- **(c) Components that read the same parameter differently, with no shared validated environment.** These are the estimator vs the certificate/runtime (EST-4: `lambda`; EST-5: `q_V`; EST-6: λ expressions; EST-7: λ across modules; EST-9: `q` vs `q_H`; EST-10: `bake` vs `estimate` on unestablished terms), and PRV-3, where the prover's `negl` comparison differs from the printed statement.

Rounds 6–8 each surfaced exactly one critical, **all in cause (c) and all in the estimator's parameter environment** (`estimator.rs:171-183`, `:922`, `:1216`, `:1743`). Round 9 aimed straight at that environment and found two more, both cause (c): `q`/`q_H` aliasing with last-wins (`:318`, `:1501`; EST-9), and `bake` skipping the target check when every component is unestablished (`prover.rs:2405`; EST-10), where `estimate` disagrees. Round 10 moved to the certificate file format and found no critical issues: the V3 digest binds every field, and the certificate-side `q_V` issue is again parameter parsing (EST-5 family). Round 11 replaced random probing with a full read of the estimator's parameter-parsing sites. It found two more criticals of the same cause: positional "first/last number ≥ 16" inference (EST-12), and secure presets that ES-06 was meant to remove (EST-13). Round 12 confirmed that enabling the Lean kernel changes none of the critical verdicts. Every V3 critical is "Dual-Certified (Rust + Lean 4)", because the defects are in the trusted `.oven → CoreV3` lowering or in what the kernel statement can express. The "Dual-Certified" label therefore adds no protection against causes (a) and (b). With that read done, I consider the estimator's cause-(c) family *enumerated*, not exhausted: the fix needs to cover every site listed in EST-5/6/7/9/10/12/13, and further probing would likely only find more sites of the same pattern. The estimator re-parses source text with its own mini-evaluator, uses first-wins merging and silent defaults, and never consults the IR's resolved values. One targeted change would close all eight (EST-4/5/6/7/9/10/12/13): give the estimator the IR's per-theorem resolved parameter environment, with exact-name, duplicate-free keys. It should fail closed on any unresolved symbol (including `lambda`) and on any unestablished component. That is the highest-leverage fix in this report. The prover/certificate side produced no new criticals in rounds 7–8 beyond family instances of PRV-7.

Fixing these systemically should close each family rather than individual instances. The three fixes are: fail-closed typed canonical forms; AST-level lowering and coverage for every certified construct; and one validated parameter environment shared by the prover, estimator, certificate and runtime.

## 6. Commit and model
- Commit: `65f8ea3a3d2f3e7479321355af7d3fed6d01f63c` (code identical to `488acf9`, `oven 0.5.1`).
- Model: Claude Opus 5.5 (`claude-opus-5-5`), running through the Claude Code harness in OpenCode.
