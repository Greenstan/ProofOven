# Round-3 Deep Exploration #5: Exhaustive 152 Rewrite Rules Audit + Prover & Game-Lowering Deep Audit

- **Phase / Track:** Spec 17 Phase A — Round-3 Deep Exploration Subagent #5
- **Scope:**
  1. Exhaustive mathematical soundness & side-condition audit of all **152 rewrite rules** in `compiler/crates/proofoven-rewrite/src/rules.rs` (1,874 LOC), `lang.rs` (1,259 LOC), `engine.rs` (1,773 LOC), `relational.rs` (582 LOC), and `finite_verify.rs` (381 LOC), cross-checked against `compiler/crates/proofoven-certcheck/src/crypto_expr.rs` (1,020 LOC).
  2. Deep audit of remaining untouched corners of `compiler/crates/proofoven-prover/src/prover.rs` (8,149 LOC), `game_lower.rs` (5,110 LOC), and `bound_algebra.rs` (`extract_hybrid_multiplier`): `with:` game patches, multi-hop chains, endpoint binding, cyclic/disconnected hops, `case` splits, `check_bound`, `hybrid` ranges, circular lemmas, control-flow lowering (`if`/`for`/`while`/`match`/`abort`/`leak`), and reduction/assumption inlining.
- **Binary Tested:** Prebuilt `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`; zero `cargo`/`lake` builds performed) plus live Lean 4.16.0 via `oven verify-cert --source ... --both`.
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `specs/17-verified-reliability/exploration/deep_kernel_rewrite.md`, `specs/17-verified-reliability/exploration/r2_cryptographer_workflows.md`, and `specs/17-verified-reliability/exploration/r2_lean_metatheory_audit.md`. Does **not** re-report `KI-01`, `DEEP-KRN-12`, `DEEP-KRN-13`, `R2-UX-01`, `R2-UX-04`, `R2-UX-06`, or `R2-LEAN-01`.

---

## Executive Summary

Auditing all 152 rewrite rules and the remaining ~13,260 LOC of `prover.rs` + `game_lower.rs` uncovered **14 new, deduplicated findings** (**8 CRITICAL**, **5 HIGH**, **1 MED**), of which **12 are empirically reproduced** via exact `compiler/target/release/oven --format plain` commands — including **8 distinct soundness breaks dual-certified (`✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)`) by BOTH `proofoven-certcheck` AND live Lean 4**:

1. **PRF Two-Time Pad certified IND-CPA secure (`R3-PRV-01`, live Lean 4):** `game_lower.rs:4514-4545` lowers PRF ideal oracle queries via `OracleReplacement::FreshSample`, replacing repeated calls `f(0); f(0)` with two *independent* random samples — dual-certifying a completely broken deterministic Two-Time Pad (`c1 = m1 xor F(k, 0); c2 = m2 xor F(k, 0)`) as `~=_c` to two fresh pads under `Adv(PRF)`.
2. **Total hop-chain-to-claim endpoint decoupling (`R3-PRV-02`):** Neither `prover.rs` nor `certcheck_bridge.rs` checks that a proof's hop chain actually connects `claim.lhs` to `claim.rhs` (`certcheck_bridge.rs:1096` and `certcheck_v2_bridge.rs:1157` copy `claim_start`/`claim_end` from `hops.first()`/`hops.last()`). `oven bake --no-lean` accepts `claim: Real === Ideal` (plaintext `m` == `0:128`) proved by `Real ~> Real` or cyclic `G0 ~> G1 ~> G0` as `◌ PROOFED` (`proofoven-certcheck` verified, `rc=0`), while `--no-certify` also accepts disconnected `G0 ~> G1; G2 ~> G3`.
3. **Silent control-flow & statement erasure in `game_lower.rs` (`R3-PRV-03`, `R3-PRV-04`, live Lean 4):** `lower_syntax_stmts` silently drops `Stmt::Match`, `Stmt::Abort`, `Stmt::Leak`, `Stmt::Deliver`, `Stmt::Loop`, `Stmt::Break`, `Stmt::Continue` via `_ => {}`; and `alpha_rename_stmts` + `lower_canon_stmts_rec` erase variable reassignments inside `if`, `for`, and `while` (even adversary calls `x = A.query(m)`), dual-certifying `x = 0:128; if b: x = sk; return x` as `=== 0:128`.
4. **Missing mathematical preconditions across the 152 rewrite rules (`R3-PRV-05`, `R3-PRV-06`, `R3-PRV-07`, `R3-PRV-11`, live Lean 4):** Dual-certified in live Lean 4: `aead_dec(k, n, ad2, aead_enc(k, n, ad1, m)) === bot` for unconstrained free variables `ad1, ad2` that can be equal; `k <-$ ZMod(2); return k + 1 === k` (unreduced integer `+` as `ModAdd`); `a, r <-$ ZMod(2); k^(r + a) === k^r` regardless of group order `ord(g) > 2` (`TVD = 1/4`); `pedersen_commit` homomorphism over `ZMod(2)` without matching generators or group order; `ZqStar(5)` mixed with `ZMod(17)` bypassing `SortGuard`; and impossible multilinear nested pairings `e(e(g1^a, g2), g3) === e(e(g1, g2), g3)^a`.
5. **Prover `case`-split, `with:`-patch, `hybrid`-range, and 41/152 rule-bijection bugs (`R3-PRV-08`, `R3-PRV-09`, `R3-PRV-10`, `R3-PRV-12`, `R3-PRV-13`, `R3-PRV-14`):** Mixing top-level hops with `case` splits halves `2 * Adv(PRF)` to `Adv(PRF)` at L3; duplicate `case` branches overwrite `check_bound`; `case corrupt(all)` and corrupt-omitted proofs bypass `E_PROVER_MISSING_CORRUPT_CASE`; `with:` statement patches (`k = 0:128`) are inserted *after* `c = m xor k` as dead code (dual-certified OTP-secure in live Lean 4!); **41 of 152 rules** have incompatible LHS/RHS patterns between `rules.rs` and `certcheck`/`CryptoExpr.lean` (masked by name-only `152/152` audit, falsely burning valid `aead_dec(aead_enc(...)) === m`); `replay_trace` fails open on relational rules when `facts = None`; `extract_hybrid_multiplier` undercounts `0..=N` and `-5..N` as `N`; and `finite_verify.rs` wraps `1u64 << 64` to modulus `1`.

**Verified Solid Areas (Honest Assessment):**
- **Circular lemma dependencies (`lemA <-> lemB`, `lemSelf`):** Properly blocked by incremental `lemma_proved` tracking (`prover.rs:475-504`) and `E_PROVER_UNPROVED_LEMMA`.
- **Straight-line capture avoidance (`game_lower.rs:1804-1919`):** `tmp = k; k <-$ Bits(128); return tmp xor k` does not capture free parameter `k` because `AlphaState.forbidden` seeds all free variables.
- **Core algebraic identities (single-domain BitVec, ZMod, abelian Group, 12 MBA BitVec identities):** Mathematically valid within their single intended domain (modulo cross-modulus `ZqStar`, group-order, and certcheck pattern drift).
- **Backwards hops (`~<`), `symm`, `trans`:** Not present in parser or prover strategies, so no unsound backwards-hop gap exists.
- **E-graph resource ceilings (`engine.rs`):** Deterministic `node_limit`, `iter_limit`, `time_limit_ms`, `max_mem_bytes`, `mba_expand_budget`, and `ItreeUnrollGuard` prevent unbounded saturation loops.

---

## 1. Summary Table of New Findings (`R3-PRV-01`..`R3-PRV-14`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R3-PRV-01` | `SOUND-FP` | **CRITICAL** | `game_lower.rs:4514-4545` (`OracleReplacement::FreshSample`) replaces repeated PRF ideal calls `f(0); f(0)` with independent random samples, certifying a deterministic **Two-Time Pad** IND-CPA secure under `PRF` | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-02` | `SOUND-FP` / `INCOMPLETE-SILENT` | **CRITICAL** | `prover.rs` & `certcheck_bridge.rs:1096` / `certcheck_v2_bridge.rs:1157` never bind the hop chain to `claim: LHS === RHS` (overwriting `claim_start`/`claim_end` from `hops`), accepting `Real === Ideal` via `Real ~> Real` or cyclic `G0 ~> G1 ~> G0` (`◌ PROOFED`, `proofoven-certcheck` verified) and disconnected `G0 ~> G1; G2 ~> G3` under `--no-certify` | Confirmed (CLI + `proofoven-certcheck` + `verify-cert` contradiction) |
| `R3-PRV-03` | `SOUND-FP` / `INCOMPLETE-SILENT` | **CRITICAL** | `game_lower.rs:1132` (`lower_syntax_stmts`) silently drops `Stmt::Match`, `Stmt::Abort`, `Stmt::Leak`, `Stmt::Deliver`, `Stmt::Loop`, `Stmt::Break`, `Stmt::Continue` via `_ => {}`, certifying `leak(sk); abort(...); return 0:128` and `match b { true => sk, ... }` as `=== 0:128` | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-04` | `SOUND-FP` | **CRITICAL** | `game_lower.rs:1866-1900, 2335-2395` erases variable reassignments inside `if`, `for`, and `while` (including adversary calls `x = A.query(m)`), certifying `x = 0:128; if b: x = sk; return x` and `for i in 0..4: x = sk` as `=== 0:128` | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-05` | `SOUND-FP` | **CRITICAL** | `rw_aead_aad_mismatch_reject` (`rules.rs:1762-1770`) uses syntactic `DistinctTagsGuard` (`s1 != s2`), certifying `aead_dec(k, n, ad2, aead_enc(k, n, ad1, m)) === bot` for unconstrained free variables `ad1, ad2` that can be equal at runtime | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-06` | `SOUND-FP` / `TYPE-ERASURE` | **CRITICAL** | `game_lower.rs` lowers unreduced integer `+` to `ModAdd` and `rw_add_mask_elim` / `rw_gexp_blind` / `rw_commit_pedersen_hom` omit modulus/group-order/key checks: certifies `k <-$ ZMod(2); k + 1 === k` (`TVD=1/2`), `a, r <-$ ZMod(2); k^(r+a) === k^r` (`TVD=1/4` for `ord(g)>2`), and `pedersen_commit` homomorphism over `ZMod(2)` (plus tag-stripping FN in `normalize_sample_binders_for_rewrite`) | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-07` | `SOUND-FP` / `TYPE-ERASURE` | **CRITICAL** | `SortGuard` (`rules.rs:556`) & `replay_trace` (`engine.rs:1110`) ignore `DomainType::ZqStar(q)` (certifying mixed `ZqStar(5)` + `ZMod(17)` arithmetic), and pairing rules collapse `G1`/`G2`/`GT` into `Sort::Group` (certifying impossible nested multilinear pairing `e(e(g1^a, g2), g3) === e(e(g1, g2), g3)^a`) | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-08` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | `prover.rs` `case` split bugs: (a) top-level + `case` hops use `max_all` instead of `top + max(cases)`, halving `2*Adv(PRF)` to `Adv(PRF)` at L3 (`◌ PROOFED`, `proofoven-certcheck` verified); (b) duplicate `case` branches overwrite `case_bound_map` in `check_bound`; (c) `case corrupt(all)` and corrupt-omitted proofs bypass `E_PROVER_MISSING_CORRUPT_CASE` | Confirmed (CLI + `proofoven-certcheck`) |
| `R3-PRV-09` | `SOUND-FP` / `INCOMPLETE-SILENT` | **HIGH** | `game H2 = H1 with:` bugs (`game_lower.rs:3263-3460`): statement patch `k = 0:128` is appended *after* `c = m xor k` as dead code (certifying "zero-key" `H2 === H_Unif` in live Lean 4!); `replace nonexistent_var` is a silent no-op; cyclic inheritance `A = B with:; B = A with:` and unknown base `NonExistentBase` silently succeed | Confirmed (CLI + live Lean 4 parity) |
| `R3-PRV-10` | `SOUND-FN` / `DRIFT` | **HIGH** | **41 of 152 rewrite rules** have incompatible LHS/RHS patterns, operators, or arities between `proofoven-rewrite/src/rules.rs` and `proofoven-certcheck/src/crypto_expr.rs` / `CryptoExpr.lean` (masked by name-only `152/152` audit), causing valid `aead_dec(k, n, ad, aead_enc(k, n, ad, m)) === m` to pass Stage 3 and falsely burn (`🔥 BURNT`) in Stage 4 | Confirmed (CLI + live Lean 4 + static 152-rule diff) |
| `R3-PRV-11` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | Remaining under-guarded / unconditional rewrite rules in `rules.rs` beyond `DEEP-KRN-13`: `rw_kem_implicit_reject_uniform` (1-bit `s` at `loss: 0`), `rw_itree_reject_uniform` (empty/false predicate), `rw_sample_unused_elim` (empty/effectful non-uniform dist `EmptyDist(0)`), `rw_{paillier,gm,elgamal}_*_hom` (no key/Jacobi/pair checks), `rw_ro_domain_sep_comm` (swaps ordered tags) | Confirmed (CLI S-expr & `.oven`) |
| `R3-PRV-12` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | `engine.rs:1525-1605`: `replay_trace(&trace)` passes `facts = None`, failing open (`true`) on all relational guards (`fresh`, `indep`, `disjoint`, `!reused`) for `rw_frame_fresh_comm`, `rw_frame_disjoint_table_swap`, `rw_presample_reprogram_disjoint`, `rw_game_alpha_rename`; `expr_to_sexp` (`engine.rs:1699`) lowers `~x` (`BitNot`) to `(xor x 1)` | `(read-only)` |
| `R3-PRV-13` | `SOUND-FP` | **HIGH** | `bound_algebra.rs:1939-1960` (`extract_hybrid_multiplier`) undercounts symbolic `0..=N` (`N+1` steps) and `-5..N` (`N+5` steps) as `N`, and silently clamps reversed/empty ranges (`5..=1`, `1..=0`) to `1` | Confirmed (CLI) |
| `R3-PRV-14` | `SOUND-FP` / `ROBUSTNESS` | **MED** | `finite_verify.rs:16-19, 240-330`: `FiniteDomain::Bits(w).modulus()` wraps `1u64 << w` for `w >= 64` in release mode (`Bits(64) -> q = 1`, collapsing all TVDs to `0`!), `$bits$n`/`$zq$q` evaluate as point-mass `Val::Tag`, `UniformZqStar` is unhandled, and `Xor` on non-power-of-2 `Zq(q)` is non-associative | `(read-only)` |

---

## 2. Detailed Findings (§6 Rubric)

### `R3-PRV-01` — PRF Two-Time Pad Dual-Certified IND-CPA Secure via `OracleReplacement::FreshSample`

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-prover/src/game_lower.rs:4514-4545`
```rust
// Case 1a: Pure fresh sample oracle (`y <-$ Dist; return y`)
if setup_stmts.len() == 1 {
    if let (
        Stmt::Sample { pattern: Pattern::Ident(sv), dist },
        Expr::Ident(rv),
    ) = (&setup_stmts[0].node, &template.node) {
        if sv == rv {
            let fresh_variant = rewrite_oracle_calls_in_stmts(
                red_body, first_param,
                &OracleReplacement::FreshSample { dist: dist.clone() },
                &mut f1,
            );
            let rand_fn_variant = rewrite_oracle_calls_in_stmts(
                red_body, first_param,
                &OracleReplacement::RandomFn("R".to_string()),
                &mut f2,
            );
            return vec![fresh_variant, rand_fn_variant];
        }
    }
}
```
- **Observed vs. Expected:** When checking a `reduction Red(f) for PRF:` hop against the ideal PRF game (`y <-$ Bits(lambda); return y`), `inline_assumption_into_reduction_variants` tries `OracleReplacement::FreshSample`, which replaces **every** syntactic call `f(arg)` with a **brand-new independent sample** `__ch_o_i <-$ Bits(lambda)` — without checking that the queried arguments `arg` are distinct! For a reduction calling `f(0)` twice (`c1 = m1 xor f(0); c2 = m2 xor f(0)`), the real endpoint uses the same pad `F(k, 0)` twice (a deterministic Two-Time Pad leaking `c1 xor c2 = m1 xor m2` with advantage `1 - 2^-lambda`), while the ideal endpoint is rewritten to two independent uniform pads `r1, r2`! Expected: a random function `R` MUST return identical outputs on repeated inputs (`R(0) == R(0)`); `FreshSample` is ONLY sound if all oracle call arguments in the reduction are provably pairwise distinct.
- **Mathematical Proof of Unsoundness:** In `G_TwoTimePad(m1, m2)` with `m1 = 0^lambda, m2 = 0^lambda`, `c1 = c2` with probability `1` (`Pr[c1 == c2] = 1`). In `G_TwoFreshPads(0^lambda, 0^lambda)`, `c1 = r1` and `c2 = r2` are independent uniform `Bits(lambda)`, so `Pr[c1 == c2] = 2^-lambda`. An adversary outputting `1` iff `c1 == c2` achieves advantage $1 - 2^{-\lambda} \gg \mathrm{Adv}^{\mathrm{PRF}}(\mathcal{A})$ even when `F` is a perfect PRF (`Adv(PRF) = 0`).
- **Minimal Repro (`.oven`):**
```oven
level L3
import std.assump.PRF

game G_TwoTimePad(m1: Bits(lambda), m2: Bits(lambda)):
  k <-$ Bits(lambda)
  c1 = m1 xor F(k, 0)
  c2 = m2 xor F(k, 0)
  return (c1, c2)

game G_TwoFreshPads(m1: Bits(lambda), m2: Bits(lambda)):
  r1 <-$ Bits(lambda)
  r2 <-$ Bits(lambda)
  c1 = m1 xor r1
  c2 = m2 xor r2
  return (c1, c2)

reduction Red_TTP(f) for PRF:
  c1 = m1 xor f(0)
  c2 = m2 xor f(0)
  return (c1, c2)

theorem broken_ttp_prf_ind_cpa
  assuming PRF
  claim: G_TwoTimePad ~=_c G_TwoFreshPads
  bound: Adv(PRF)
proof:
  G_TwoTimePad ~> G_TwoFreshPads by reduce PRF using Red_TTP | loss: Adv(PRF)
```
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean --emit-cert t3.cert.json t3_prf_ttp_lambda.oven
== ProofOven Bake [◌ PROOFED [228ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 95 µs (no Lean required)
  [◌ PROOFED] broken_ttp_prf_ind_cpa  claimed=`Adv(PRF)`  summed=`Adv(PRF)`  (bound valid)
    ✓ verified G_TwoTimePad ~> G_TwoFreshPads by reduce | loss: Adv(PRF)
RC=0

$ compiler/target/release/oven --format plain verify-cert --source t3_prf_ttp_lambda.oven --both t3.cert.json
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
VERIFY_RC=0
```
- **Control:** Using distinct nonces `f(0)` and `f(1)` (`G_NonceReuse_Control` with `F(k, 0)` and `F(k, 1)`) legitimately passes `◌ PROOFED` (`RC=0`), showing the bug is specifically that `FreshSample` fails to distinguish colliding inputs `f(0), f(0)` from distinct inputs `f(0), f(1)`.
- **Proposed General Fix:** Restrict `OracleReplacement::FreshSample` to cases where all argument expressions passed to `oracle_param` are provably distinct (e.g., distinct literal constants, or memoized via a lazy table keyed by the argument); otherwise emit only `OracleReplacement::RandomFn("R")`.

---

### `R3-PRV-02` — Complete Hop-Chain-to-Claim Endpoint Decoupling in `prover.rs`, `certcheck_bridge.rs`, and `certcheck_v2_bridge.rs`

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-prover/src/prover.rs:1169-2450, 2720-2785` (never checks `hops.first().from_game == claim.lhs`, `hops.last().to_game == claim.rhs`, or `hops[i].to_game == hops[i+1].from_game` across `ProofItem::HopChain` blocks)
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_bridge.rs:1094-1097`:
    ```rust
    let (claim_start, claim_end) =
        if let (Some(first), Some(last)) = (hops.first(), hops.last()) {
            (first.from_game.clone(), last.to_game.clone())
        }
    ```
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v2_bridge.rs:1156-1159`: identical overwrite from `hops.first()`/`hops.last()`.
- **Observed vs. Expected:** For any theorem `claim: Real === Ideal`, if the proof writes a trivial self-hop `Real ~> Real by egg | loss: 0` or a cyclic hop chain `G0 ~> G1 ~> G0`, Stage 3 (`prover.rs`) checks each hop in isolation and returns `Baked`/`◌ PROOFED`, and Stage 4 (`certcheck_bridge.rs` / `certcheck_v2_bridge.rs`) discards the theorem's actual `claim` endpoints and stamps `claim_start = "Real", claim_end = "Real"` onto the certificate — so `proofoven-certcheck` verifies it in 53 µs (`◌ PROOFED`, `rc=0`)! Meanwhile, `verify-cert --source` checks the cert against the source claim and rejects the compiler's own emitted certificate with `E_CERT_SOURCE_MISMATCH`. Additionally, a disconnected chain `G0 ~> G1 by egg; G2 ~> G3 by egg` passes Stage 3 (`◌ PROOFED`) and exits `0` under `--no-certify` (caught only by Stage 4 `E_CERT_HOP_DISCONTINUITY`).
- **Mathematical Proof of Unsoundness:** `Real(m) = m` and `Ideal(m) = 0^128` differ for all $m \neq 0^{128}$ ($\mathrm{TVD} = 1$). Proving $\mathrm{Real} \equiv \mathrm{Real}$ establishes nothing about $\mathrm{Real} \equiv \mathrm{Ideal}$.
- **Minimal Repro (`.oven`):**
```oven
level L3
game Real(m: Bits(128)):
  return m
game Ideal(m: Bits(128)):
  return 0:128
theorem plaintext_equals_zero
  claim: Real === Ideal
  bound: 0
proof:
  Real ~> Real by egg | loss: 0
```
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean --emit-cert t1.cert.json t1_endpoint_decouple.oven
== ProofOven Bake [◌ PROOFED [230ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 53 µs (no Lean required)
  [◌ PROOFED] plaintext_equals_zero  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified Real ~> Real by egg | loss: 0
RC=0

$ compiler/target/release/oven --format plain verify-cert --source t1_endpoint_decouple.oven --both t1.cert.json
== ProofOven Verify-Cert — Source Binding Rejected [E_CERT_SOURCE_MISMATCH] ==
Verdict  ✗ REJECTED (E_CERT_SOURCE_MISMATCH)
VERIFY_RC=1
```
Same `◌ PROOFED` (`RC=0`, `proofoven-certcheck` verified) reproduced with cyclic hops `G0 ~> G1 by egg; G1 ~> G0 by egg` proving `claim: G0 === G_Broken` (`t1b_cyclic_hop.oven`), and with disconnected `G0 ~> G1; G2 ~> G3` under `oven bake --no-certify` (`RC=0`, `◌ PROOFED`).
- **Control:** Writing `Real ~> Ideal by egg | loss: 0` directly fails closed as `◔ UNDERBAKED` (`RC=3`, `E_PROVER_UNCHECKED_TACTIC`).
- **Proposed General Fix:** In `prover.rs::verify_decl`, enforce per-case hop continuity (`hops[i].to_game == hops[i+1].from_game`) AND endpoint matching (`hops.first().from_game == claim.lhs` and `hops.last().to_game == claim.rhs`) for every `~=`/`~=_c`/`~=_s`/`===` claim; in `certcheck_bridge.rs` and `certcheck_v2_bridge.rs`, populate `claim_start`/`claim_end` strictly from the theorem's `claim` AST, never from `hops`.

---

### `R3-PRV-03` — `game_lower.rs` Silently Drops `Stmt::Match`, `Stmt::Abort`, `Stmt::Leak`, `Stmt::Deliver`, `Stmt::Loop`, `Stmt::Break`, `Stmt::Continue`

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-prover/src/game_lower.rs:1042-1134`:
```rust
pub fn lower_syntax_stmts(stmts: &[Spanned<Stmt>]) -> Vec<CanonStmt> {
    for s in stmts {
        match &s.node {
            Stmt::Assign { .. } | Stmt::Sample { .. } | Stmt::Recv { .. }
            | Stmt::Return(_) | Stmt::Output(_) | Stmt::Yield(_)
            | Stmt::Verify { .. } | Stmt::Assert { .. }
            | Stmt::If { .. } | Stmt::For { .. } | Stmt::While { .. }
            | Stmt::Send { .. } | Stmt::Expr(_) => { ... }
            _ => {}
        }
    }
    out
}
```
- **Observed vs. Expected:** Seven AST statement variants (`Stmt::Match`, `Stmt::Abort`, `Stmt::Leak`, `Stmt::Deliver`, `Stmt::Loop`, `Stmt::Break`, `Stmt::Continue`, plus `Print`/`Log`) hit the wildcard `_ => {}` and are **silently erased** during game lowering! Any game containing `leak(sk)`, `abort("compromised")`, or `match b { true => sk, false => 0:128 }` lowers to the exact same `CanonStmt` sequence as a game without them, producing a `CanonIdentical` zero-step proof accepted by both `proofoven-certcheck` and live Lean 4. Expected: `lower_syntax_stmts` MUST handle all `Stmt` variants explicitly or fail closed (`Err(UnsupportedStmt)`) — never drop statements via `_ => {}`.
- **Mathematical Proof of Unsoundness:** `G_LeakAbort` aborts unconditionally (outputting $\bot$ and leaking `sk`) whereas `G_Safe` always outputs $0^{128}$ ($\mathrm{TVD} = 1$).
- **Minimal Repro (`.oven`):**
```oven
level L3
game G_MatchLeak(b: Bool, sk: Bits(128)):
  match b {
    true => sk,
    false => 0:128
  }
  return 0:128

game G_Safe(b: Bool, sk: Bits(128)):
  return 0:128

theorem match_stmt_dropped
  claim: G_MatchLeak === G_Safe
  bound: 0
proof:
  G_MatchLeak ~> G_Safe by egg | loss: 0
```
(Also reproduced with `leak(sk); abort("compromised"); return 0:128`.)
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean --emit-cert t4.cert.json t4_match_stmt.oven
== ProofOven Bake [◌ PROOFED [163ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 33 µs (no Lean required)
  [◌ PROOFED] match_stmt_dropped  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G_MatchLeak ~> G_Safe by egg | loss: 0
RC=0

$ compiler/target/release/oven --format plain verify-cert --source t4_match_stmt.oven --both t4.cert.json
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
VERIFY_RC=0
```
- **Control:** Replacing `match`/`abort`/`leak` with `verify(false)` preserves the statement (`verify(0, 0)`) and properly rejects `G0 === G_Safe`.
- **Proposed General Fix:** Replace `_ => {}` in `lower_syntax_stmts` with an exhaustive match lowering `Match`/`Abort`/`Leak`/`Deliver`/`Loop`/`Break`/`Continue` into explicit `CanonStmt` nodes (or returning `Result<Vec<CanonStmt>, LowerError>` so unsupported statements fail closed as `Underbaked`).

---

### `R3-PRV-04` — `game_lower.rs` Erases Variable Reassignments Inside `if`, `for`, and `while` (Including Adversary Calls)

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-prover/src/game_lower.rs:1866-1903` (`alpha_rename_stmts`): clones `env` into `t_env`/`e_env`/`loop_env` and **discards** all updated bindings on branch/loop exit!
  - `compiler/crates/proofoven-prover/src/game_lower.rs:2294-2302, 2335-2382` (`lower_canon_stmts_rec`): lowers `then_branch` / `body` independently with `rest = []` (producing `Const(Zero)`), where `Assign` sees `count_var_uses(0, var) == 0` and substitutes `rhs` into `0`, collapsing every trailing branch/loop assignment to `0` while the outer `rest` still reads the pre-branch value!
- **Observed vs. Expected:** Any game that initializes `x = 0:128`, mutates `x` inside `if b: x = sk` or `for i in 0..4: x = sk` (or even an effectful adversary call `if b: x = A.query(m)`!), and then returns `x` has the mutation completely erased in the lowered `DeepCryptoExpr` (`seq(ite(b, 0, 0), 0)`). Thus `G_IfLeak`, `G_ForLeak`, and `G_AdvMut` are all dual-certified `===` to returning constant `0:128` in live Lean 4! Expected: mutable reassignments across control-flow merges require SSA $\phi$-nodes (or CPS passing `rest` into both branches) or failing closed when a branch/loop mutates an outer variable.
- **Mathematical Proof of Unsoundness:** For `b = true` and `sk != 0^128`, `G_IfLeak(true, sk) = sk != 0^128 = G_IfSafe(true, sk)` ($\mathrm{TVD} = 1$). Similarly for `G_ForLeak` (4 iterations overwrite `x` with `sk`) and `G_AdvMut` (returns `A.query(m)` when `b = true`).
- **Minimal Repro (`.oven`):**
```oven
level L3
game G_IfLeak(b: Bool, sk: Bits(128)):
  x = 0:128
  if b:
    x = sk
  return x

game G_IfSafe(b: Bool, sk: Bits(128)):
  x = 0:128
  if b:
    x = 0:128
  return x

theorem if_branch_assign_erased
  claim: G_IfLeak === G_IfSafe
  bound: 0
proof:
  G_IfLeak ~> G_IfSafe by egg | loss: 0
```
Also reproduced identically for `for i in 0..4: x = sk` (`t5b_for_mut.oven`) and `if b: x = A.query(m)` vs `if b: y = A.query(m); return z` (`t8m2_adv_in_if_fixed.oven`).
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean --emit-cert t5.cert.json t5_if_for_mut.oven
== ProofOven Bake [◌ PROOFED [230ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 66 µs (no Lean required)
  [◌ PROOFED] if_branch_assign_erased  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G_IfLeak ~> G_IfSafe by egg | loss: 0
RC=0

$ compiler/target/release/oven --format plain verify-cert --source t5_if_for_mut.oven --both t5.cert.json
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
VERIFY_RC=0
```
Same `✓ PARITY ACCEPTED` (`VERIFY_RC=0`) confirmed on `t8m2_adv_in_if_fixed.oven` (adversary call `A.query(m)` inside `if`).
- **Control:** Moving `return sk` directly inside `if b:` (`if b: return sk else: return 0:128`) preserves `ite(b, sk, 0)` and rejects equivalence with `0:128`.
- **Proposed General Fix:** Thread the continuation `rest` into `then_branch` and `else_branch` (or emit explicit SSA $\phi$-merges / state-passing tuples for mutated outer variables in `if`/`for`/`while`), and fail closed when a loop mutates an outer variable without loop-invariant lowering.

---

### `R3-PRV-05` — `rw_aead_aad_mismatch_reject` Conflates Syntactic Variable Distinctness with Semantic Inequality

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-rewrite/src/rules.rs:789-801, 1762-1770` (`DistinctTagsGuard`: checks only `s1 != s2 && subst[t1] != subst[t2]` on symbol names)
  - `compiler/crates/proofoven-rewrite/src/engine.rs:1244-1255` (same syntactic `s1 != s2` check in `replay_trace`)
  - `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:945` (no side condition at all!)
- **Observed vs. Expected:** `rw_aead_aad_mismatch_reject` rewrites `(aead_dec ?k ?n ?ad2 (aead_enc ?k ?n ?ad1 ?m))` to `bot` whenever `?ad1` and `?ad2` are differently named bare symbols (e.g., unconstrained game parameters `ad1, ad2: Bits(128)`). Because two distinct variable names can take the **same runtime value** (`ad1 = ad2 = 0:128`), `aead_dec(k, n, ad2, aead_enc(k, n, ad1, m))` returns `m`, NOT `bot`! Expected: `rw_aead_aad_mismatch_reject` may fire ONLY when `?ad1` and `?ad2` are provably distinct **values** (e.g., distinct constant/string literals or backed by an explicit `ad1 != ad2` path condition), never for arbitrary free variables.
- **Mathematical Proof of Unsoundness:** Let $ad_1 = ad_2 = 0^{128}$ and $m = 1^{128}$. By AEAD correctness, $\mathrm{AEAD.Dec}(k, n, ad_2, \mathrm{AEAD.Enc}(k, n, ad_1, m)) = m \neq \bot$.
- **Minimal Repro (`.oven`):**
```oven
level L3
game G_AeadSym(k: Bits(128), n: Bits(96), ad1: Bits(128), ad2: Bits(128), m: Bits(128)):
  return aead_dec(k, n, ad2, aead_enc(k, n, ad1, m))

game G_AlwaysBot(k: Bits(128), n: Bits(96), ad1: Bits(128), ad2: Bits(128), m: Bits(128)):
  return bot

theorem aead_sym_aad_always_bot
  claim: G_AeadSym === G_AlwaysBot
  bound: 0
proof:
  G_AeadSym ~> G_AlwaysBot by egg | loss: 0
```
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean --emit-cert t6c.cert.json t6c_aead_aad_sym.oven
== ProofOven Bake [◌ PROOFED [242ms]] ==
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 213 µs (no Lean required)
  [◌ PROOFED] aead_sym_aad_always_bot  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G_AeadSym ~> G_AlwaysBot by egg | loss: 0
RC=0

$ compiler/target/release/oven --format plain verify-cert --source t6c_aead_aad_sym.oven --both t6c.cert.json
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
VERIFY_RC=0
```
- **Control:** Using the same variable name `ad1` in both positions (`aead_dec(k, n, ad1, aead_enc(k, n, ad1, m))`) fails to match `rw_aead_aad_mismatch_reject` (`s1 == s2`).
- **Proposed General Fix:** Restrict `rw_aead_aad_mismatch_reject` to distinct literal constants (`Const`/`$bvlit`/distinct string tags) or explicit `ad1 != ad2` branch hypotheses; reject bare free variables in both `DistinctTagsGuard` and `proofoven-certcheck`/`CryptoExpr.lean`.

---

### `R3-PRV-06` — Unreduced Integer `+` as `ModAdd` & Missing Group-Order / Key Checks in `rw_add_mask_elim`, `rw_gexp_blind`, and `rw_commit_pedersen_hom`

- **Class:** `SOUND-FP`, `TYPE-ERASURE` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-prover/src/game_lower.rs:2109` (`CanonBinOp::Add => Some(DeepCryptoBinOp::ModAdd)` — lowers unreduced `+` with no `% q` as modular addition!)
  - `compiler/crates/proofoven-rewrite/src/rules.rs:636-642` (`MaskElimGuard` for `Add`: allows any `constant` with `None` domain to mask `ZMod(kq)`)
  - `compiler/crates/proofoven-rewrite/src/rules.rs:655-687` (`GExpBlindGuard`: checks `same_modulus(?r, ?x)` but NEVER checks that `q == ord(?g)`!)
  - `compiler/crates/proofoven-rewrite/src/rules.rs:1289-1294` (`rw_commit_pedersen_hom`: no commitment key `(g, h)` parameter and no check that `m1, m2, r1, r2` modulus matches group order `q`)
  - `compiler/crates/proofoven-prover/src/game_lower.rs:2612-2633` (`normalize_sample_binders_for_rewrite`: strips `$t$z$q`/`$t$b$w` type tags when renaming binders to `k`/`r`, causing inconsistent FP/FN depending on whether the generator parameter is named `k` vs `g`!)
- **Observed vs. Expected:**
  1. `k <-$ ZMod(2); return k + 1` evaluates to `{1, 2}` under integer `+`, yet lowers to `(add k$t$z$2 1)` and is dual-certified `===` `k <-$ ZMod(2); return k` (`{0, 1}`, $\mathrm{TVD} = 1/2$) in live Lean 4.
  2. `a <-$ ZMod(2); r <-$ ZMod(2); return k^(r + a)` over any group `G` of order $q > 2$ (e.g., `P256`, $q \approx 2^{256}$) outputs $\{k^0: \tfrac{1}{4}, k^1: \tfrac{1}{2}, k^2: \tfrac{1}{4}\}$ (or if `+` were mod 2, `k^r * k^a` still outputs $\{k^0, k^1, k^2\}$), whereas `k^r` outputs $\{k^0: \tfrac{1}{2}, k^1: \tfrac{1}{2}\}$ ($\mathrm{TVD} = 1/4 > 0$). Yet `rw_gexp_blind` never checks $q = \mathrm{ord}(k)$ and dual-certifies `G0 === G1` in live Lean 4!
  3. `rw_commit_pedersen_hom` dual-certifies `gmul(pedersen_commit(m1, r1), pedersen_commit(m2, r2)) === pedersen_commit(m1 + m2, r1 + r2)` for `ZMod(2)` inputs regardless of group order $q$ (false when $m_1 + m_2 \ge 2$ and $q > 2$) and without checking that both commitments share generators $(g, h)$.
- **Minimal Repros & Verbatim Output:**
  - Repro A (`t6b_add_mask_int.oven`: `k <-$ ZMod(2); return k + 1` vs `return k`):
    ```text
    $ compiler/target/release/oven --format plain bake --no-lean --emit-cert t6b.cert.json t6b_add_mask_int.oven
    == ProofOven Bake [◌ PROOFED [238ms]] ==
      • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 227 µs
    RC=0
    $ compiler/target/release/oven --format plain verify-cert --source t6b_add_mask_int.oven --both t6b.cert.json
    Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)   VERIFY_RC=0
    ```
  - Repro B (`t6a_gexp_lean_parity.oven`: `game G0(k: G.Elem): a <-$ ZMod(2); r <-$ ZMod(2); return k^(r + a)` vs `return k^r`):
    ```text
    $ compiler/target/release/oven --format plain bake --no-lean --emit-cert t6a.cert.json t6a_gexp_lean_parity.oven
    == ProofOven Bake [◌ PROOFED [266ms]] ==
      • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 300 µs
    RC=0
    $ compiler/target/release/oven --format plain verify-cert --source t6a_gexp_lean_parity.oven --both t6a.cert.json
    Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)   VERIFY_RC=0
    ```
  - Repro C (`t6j_pedersen_only.oven`: `gmul(pedersen_commit(m1, r1), pedersen_commit(m2, r2))` vs `pedersen_commit(m1 + m2, r1 + r2)` with `ZMod(2)` params):
    ```text
    $ compiler/target/release/oven --format plain bake --no-lean --emit-cert t6j.cert.json t6j_pedersen_only.oven
    == ProofOven Bake [◌ PROOFED [273ms]] ==
    RC=0
    $ compiler/target/release/oven --format plain verify-cert --source t6j_pedersen_only.oven --both t6j.cert.json
    Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)   VERIFY_RC=0
    ```
- **Control (also exposing the tag-stripping FN):** Renaming the generator parameter in Repro B from `k: G.Elem` to `g: G.Elem` causes `normalize_sample_binders_for_rewrite` to rename `a$t$z$2` to `k` (stripping `$t$z$2`), turning `◌ PROOFED` into `◔ UNDERBAKED` (`RC=3`).
- **Proposed General Fix:** Lower `+` to `ModAdd(q)` ONLY when both operands are typed in `ZMod(q)` or explicitly reduced with `% q`; carry group order `q` on `Sort::Group` so `rw_gexp_add`, `rw_gexp_mul`, `rw_gexp_blind`, and `rw_commit_pedersen_hom` require `exp_modulus == group_order`; preserve `$t$` tags in `normalize_sample_binders_for_rewrite`.

---

### `R3-PRV-07` — Cross-Modulus (`ZqStar` vs `ZMod`) and Asymmetric-Pairing (`G1`/`G2`/`GT`) Type Confusion

- **Class:** `SOUND-FP`, `TYPE-ERASURE` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-rewrite/src/rules.rs:556-565` (`SortGuard`: tracks `DomainType::ZMod(q)` only; ignores `DomainType::ZqStar(q)`)
  - `compiler/crates/proofoven-rewrite/src/engine.rs:1110` (`DomainType::ZqStar(_) => {}` in `replay_trace`)
  - `compiler/crates/proofoven-rewrite/src/rules.rs:1171-1198, 1280-1285` & `lang.rs:437` (`Pairing([a, b])` maps `Group × Group -> Group`, collapsing `G1`, `G2`, and `GT` into one sort and one `gid`)
- **Observed vs. Expected:**
  1. `x <-$ ZqStar(5)` has `Sort::ZMod` and `DomainType::ZqStar(5)`, while `y <-$ ZMod(17)` has `Sort::ZMod` and `DomainType::ZMod(17)`. Because `SortGuard` and `replay_trace` ignore `ZqStar`, `rw_mod_sub_cancel` fires across mismatched moduli `5 != 17`, dual-certifying `(x + y) - y === x` in live Lean 4.
  2. All pairing rules treat `G1`, `G2`, and `GT` as identical `Sort::Group`, dual-certifying impossible nested multilinear pairings `e(e(g1^a, g2), g3) === e(e(g1, g2), g3)^a` in live Lean 4 (a bilinear pairing is $e: G_1 \times G_2 \to G_T$; $e(G_T, G_2)$ does not exist!).
- **Minimal Repros & Verbatim Output:**
  - Repro A (`t6f_zqstar_zmod_mix.oven`: `x <-$ ZqStar(5); y <-$ ZMod(17); return (x + y) - y` vs `return x`):
    ```text
    $ compiler/target/release/oven --format plain bake --no-lean --emit-cert t6f.cert.json t6f_zqstar_zmod_mix.oven
    == ProofOven Bake [◌ PROOFED [235ms]] ==
      • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 270 µs
    RC=0
    $ compiler/target/release/oven --format plain verify-cert --source t6f_zqstar_zmod_mix.oven --both t6f.cert.json
    Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)   VERIFY_RC=0
    ```
  - Repro B (`t6h_pairing_type_confusion.oven`: `return e(e(g1^a, g2), g3)` vs `return e(e(g1, g2), g3)^a`):
    ```text
    $ compiler/target/release/oven --format plain bake --no-lean --emit-cert t6h.cert.json t6h_pairing_type_confusion.oven
    == ProofOven Bake [◌ PROOFED [241ms]] ==
      • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 228 µs
    RC=0
    $ compiler/target/release/oven --format plain verify-cert --source t6h_pairing_type_confusion.oven --both t6h.cert.json
    Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)   VERIFY_RC=0
    ```
- **Control:** Mixing `ZMod(5)` and `ZMod(17)` (without `ZqStar`) is properly blocked by `SortGuard`'s `prev != q` check.
- **Proposed General Fix:** Match `DomainType::ZMod(q) | DomainType::ZqStar(q)` identically in `SortGuard` and `check_rule_side_condition`; split `Sort::Group` into `Sort::GroupG1`, `Sort::GroupG2`, `Sort::GroupGT` (with distinct identities) so `Pairing : GroupG1 × GroupG2 -> GroupGT` rejects nested pairings.

---

### `R3-PRV-08` — `case`-Split Bound Halving (`max_all`), Duplicate-Case Overwrite in `check_bound`, and Missing-Corrupt-Case Bypass

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-prover/src/prover.rs:1705-1710`:
    ```rust
    let summed_bound = if saw_case {
        case_bounds.push(top_bound);
        BoundExpr::max_all(&case_bounds)
    } else {
        top_bound
    };
    ```
  - `compiler/crates/proofoven-prover/src/prover.rs:1691`: `case_bound_map.insert(normalize_case_key(...), case_sum.clone());` (silently overwrites duplicate case keys!)
  - `compiler/crates/proofoven-prover/src/prover.rs:1774-1778`:
    ```rust
    if requires_corrupt_coverage
        && has_corrupt_case_branch
        && !covered_corrupt_parties.contains("*")
        && !covered_corrupt_parties.contains("all")
    ```
- **Observed vs. Expected:**
  1. **Bound halving at L3:** When a proof executes a top-level hop (`G0 ~> G1`, loss `Adv(PRF)`) AND a `case honest:` hop (`G2 ~> G3`, loss `Adv(PRF)`), `prover.rs:1707` pushes `top_bound` into `case_bounds` and computes `BoundExpr::max_all([Adv(PRF), Adv(PRF)]) = Adv(PRF)` instead of `top_bound + max(cases) = 2 * Adv(PRF)`! Even worse, `certcheck_bridge.rs` emits **two separate certificates** (`main` and `honest()`), each claiming `Adv(PRF)`, so BOTH Stage 3 AND Stage 4 `proofoven-certcheck` accept the halved bound (`◌ PROOFED`, `rc=0`) — and never notice `G1 != G2`!
  2. **Duplicate-case overwrite in `check_bound`:** Two `case corrupt(P1):` blocks costing `Adv(DDH(G))` and `Adv(PRF)` overwrite `case_bound_map["case_corrupt(P1)"]` with the second block's `Adv(PRF)`, so `check_bound case_corrupt(P1) <= Adv(PRF)` passes despite the first `case corrupt(P1)` costing `Adv(DDH(G))`.
  3. **Missing-corrupt-case bypass:** Under `threat malicious (1-of-2, PPT)`, writing ONLY `case honest:` leaves `has_corrupt_case_branch == false` and emits **zero** `E_PROVER_MISSING_CORRUPT_CASE` diagnostics; writing `case corrupt(all) using Sim_All:` explicitly satisfies `!covered_corrupt_parties.contains("all") == false` and passes at L2 as **`◌ PROOFED`** on `P_Demo realizes F_Demo` without covering either `Alice` or `Bob`!
- **Minimal Repro & Verbatim Output (Bound Halving at L3):**
```oven
level L3
import std.assump.PRF
game G0(m: Bits(lambda)): k <-$ Bits(lambda); return m xor F(k, 0)
game G1(m: Bits(lambda)): r <-$ Bits(lambda); return m xor r
game G2(m: Bits(lambda)): k <-$ Bits(lambda); return F(k, 1)
game G3(m: Bits(lambda)): r <-$ Bits(lambda); return r
reduction R1(f) for PRF: return m xor f(0)
reduction R2(f) for PRF: return f(1)

theorem l3_top_plus_case_drops_half_bound
  assuming PRF
  claim: G0 ~=_c G3
  bound: Adv(PRF)
proof:
  G0 ~> G1 by reduce PRF using R1 | loss: Adv(PRF)
  case honest:
    G2 ~> G3 by reduce PRF using R2 | loss: Adv(PRF)
```
```text
$ compiler/target/release/oven --format plain bake --no-lean t8a_l3_case_max.oven
== ProofOven Bake [◌ PROOFED [235ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 2 certificate(s) in 86 µs (no Lean required)
  [◌ PROOFED] l3_top_plus_case_drops_half_bound  claimed=`Adv(PRF)`  summed=`Adv(PRF)`  (bound valid)
    ✓ verified G0 ~> G1 by reduce | loss: Adv(PRF)
    ✓ verified G2 ~> G3 by reduce | loss: Adv(PRF)
RC=0
```
Also confirmed: `t8b_dup_case_overwrite.oven` passes `check_bound case_corrupt(P1) <= Adv(PRF)` (`RC=0`), and `t8c_missing_corrupt_bypass.oven` awards `[◌ PROOFED] star_all_skips_corrupt_check` and emits 0 `E_PROVER_MISSING_CORRUPT_CASE` on `only_honest_skips_corrupt_check` (`RC=0`).
- **Proposed General Fix:** Compute `top_bound.add(&BoundExpr::max_all(&case_bounds))` (and require every case to extend the top-level chain to `claim.rhs`); reject duplicate `case` keys with an error; remove the `has_corrupt_case_branch` and `"all"`/`"*"` bypasses on `E_PROVER_MISSING_CORRUPT_CASE`.

---

### `R3-PRV-09` — `game H2 = H1 with:` Statement-Patch Ordering, Nonexistent Replace, Cyclic Inheritance & Unknown Base Bugs

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-prover/src/game_lower.rs:3263-3460`
  - `insert_stmt_preserving_return` (`L3263-3276`): inserts every non-`Return` `GamePatch::Stmt(s)` **immediately before `return`** (at the very end of the game body), rather than replacing an existing binding of the same variable!
  - `apply_game_patches` (`L3289`): `replace_expr_in_stmts` never checks if `target` matched anything.
  - `collect_resolved_games` (`L3413-3426`): silently breaks inheritance cycles (`!visiting.insert`) and silently drops unknown base games (`.filter(|bn| raw.contains_key(bn))`).
- **Observed vs. Expected:**
  1. Given `game H1(m: Bits(128)): k <-$ Bits(128); c = m xor k; return c`, writing `game H2 = H1 with: k = 0:128` produces `k <-$ Bits(128); c = m xor k; k = 0:128; return c`. Dead-assignment elimination deletes `k = 0:128`, so `H2` is **dual-certified OTP-secure (`H2 === H_Unif`) in live Lean 4**, completely opposite to the author's intent of setting `k = 0`!
  2. `game H2 = H1 with: replace nonexistent_var with 0:128` silently leaves `H2` identical to `H1` with zero diagnostics (`◌ PROOFED`, `rc=0`).
  3. Cyclic `game A = B with: x = 1; game B = A with: x = 2` and `game GhostChild = NonExistentBase with: return 0:128` both silently succeed with zero diagnostics (`◌ PROOFED`, `rc=0`).
- **Minimal Repro & Verbatim Output:**
```oven
level L3
game H1(m: Bits(128)):
  k <-$ Bits(128)
  c = m xor k
  return c

game H2 = H1 with:
  k = 0:128

game H_Unif(m: Bits(128)):
  k <-$ Bits(128)
  return k

theorem patch_k_zero_silently_dead
  claim: H2 === H_Unif
  bound: 0
proof:
  H2 ~> H_Unif by egg | loss: 0
```
```text
$ compiler/target/release/oven --format plain bake --no-lean --emit-cert t7a.cert.json t7a_patch_dead_stmt.oven
== ProofOven Bake [◌ PROOFED [239ms]] ==
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) — verified 1 certificate(s) in 232 µs
RC=0
$ compiler/target/release/oven --format plain verify-cert --source t7a_patch_dead_stmt.oven --both t7a.cert.json
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)   VERIFY_RC=0
```
Also confirmed: `t7b_patch_nonexistent.oven` (`RC=0`, `◌ PROOFED`) and `t7c_patch_cyclic_and_ghost.oven` (`RC=0`, `◌ PROOFED`).
- **Proposed General Fix:** When `GamePatch::Stmt(Assign/Sample)` targets a variable already bound in `base_stmts`, replace that binding in place (or error on ambiguity); emit errors when `GamePatch::Replace` matches 0 occurrences, when a `base` game does not exist, or when game inheritance contains a cycle.

---

### `R3-PRV-10` — 41 of 152 Rewrite Rules Diverge in Pattern/Operator/Arity Between `proofoven-rewrite` and `proofoven-certcheck`/`CryptoExpr.lean`

- **Class:** `SOUND-FN`, `DRIFT` · **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-rewrite/src/rules.rs:41-438` vs `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:845-990` (and `lean/ProofOven/Kernel/CryptoExpr.lean:1169-1244`)
- **Observed vs. Expected:** `oven audit-axioms` reports `152/152 rewrite bijection`, checking **only rule ID strings**. A full structural comparison of all 152 rules reveals **41 rules** whose LHS/RHS patterns, operator names, arities, or rewrite directions are **completely incompatible** between `proofoven-rewrite` (Stage 3) and `proofoven-certcheck`/`CryptoExpr.lean` (Stage 4):
  - **AEAD/KEM/FO/Hybrid (5):** `rw_aead_enc_dec_roundtrip` (`?m` vs `some(?m)`), `rw_kem_encaps_decaps_roundtrip` (`kem_ss` vs `some(ProjSnd)`), `rw_kem_implicit_reject_uniform` (`kem_implicit_reject` vs `kem_reject`), `rw_fo_derand_enc_equiv` (`fo_enc` vs `pke_enc`), `rw_hybrid_step_id` (2-arg `hybrid(p,p)` vs 1-arg `hybrid_step(p)`).
  - **Homomorphic/LWE/MBA/AGM/GGM (14):** `rw_{paillier,gm,elgamal}_{add,xor,mul}_hom` & `*_rerand_dec` (`paillier_dec`/`gmul` vs `Dec`/`CtMul`), `rw_lwe_sample_add_zero`, `rw_mba_{add_to_xor_and,xor_and_to_add,sub_to_xor_andnot,add_not_cancel,xor_double_and}` (`bmul 2` / `(bnot 0)` vs `badd` / `all1` + reversed direction), `rw_agm_{linear_rep_expand,pairing_poly_check,kzg_eval_open}`, `rw_ggm_blind_handle_iso` (`ggm_encode -> ggm_handle` vs `BlindHandle(BlindHandle(h)) -> h`).
  - **Distributional/Relational/ITree/Game (6):** `rw_sample_unused_elim` (`!is_uniform(?d)` vs literal `"U"`), `rw_frame_{fresh_comm,indep_drop_unused}`, `rw_itree_{reject_unroll,reject_uniform}`, `rw_game_alpha_rename`.
  - **ROM/Presampling/H-Coeff/Indiff (16):** `rw_ro_{presample,domain_split,consistent_repeat,domain_sep_comm}`, `rw_frame_disjoint_table_swap`, `rw_presample_{ro_commit,tape_advance,reprogram_disjoint}`, `rw_hcoeff_{good_bad_split,em_key_mask,cbc_iv_xor}`, `rw_indiff_{sponge_absorb_pad,md_chop_domain,sim_lazy_perm}`, plus `rw_mba_{neg_to_not_inc,not_to_neg_dec}` (`bneg` vs `Neg`).
  Consequently, any valid `.oven` theorem proved in Stage 3 using any of these rules is **falsely burned (`🔥 BURNT`)** in Stage 4!
- **Minimal Repro & Verbatim Output:**
```oven
level L3
game G_AeadRT(k: Bits(128), n: Bits(96), ad: Bits(128), m: Bits(128)):
  return aead_dec(k, n, ad, aead_enc(k, n, ad, m))
game G_Msg(k: Bits(128), n: Bits(96), ad: Bits(128), m: Bits(128)):
  return m
theorem aead_roundtrip_burns_on_bijection_mismatch
  claim: G_AeadRT === G_Msg
  bound: 0
proof:
  G_AeadRT ~> G_Msg by egg | loss: 0
```
```text
$ compiler/target/release/oven --format plain bake --no-lean t9_aead_roundtrip_burn.oven
== ProofOven Bake — Burnt Forensics [🔥 BURNT [145ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Rust-Checked (proofoven-certcheck) REJECTED certificate(s) (153 µs)
[E_CERT_REWRITE_REPLAY_FAILED] (error · 🔥 BURNT) pure-Rust proofoven-certcheck rejected certificate #0: InvalidCryptoExprRewrite { hop_index: 0, step_index: None, detail: "replayed expression does not match rhs" }
BAKE_RC=5
```
(Also reproduced with `ro_dom_sep` and `rw_sample_unused_elim`.)
- **Proposed General Fix:** Generate both `proofoven-rewrite/src/rules.rs` and `proofoven-certcheck/src/crypto_expr.rs` (and `CryptoExpr.lean`) from a single canonical rule-table source of truth, and upgrade `oven audit-axioms` to check structural AST equivalence of LHS/RHS patterns, not just rule ID strings.

---

### `R3-PRV-11` — Additional Under-Guarded / Unconditional Rewrite Rules in `rules.rs` (Beyond `DEEP-KRN-13`)

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-rewrite/src/rules.rs:648-652, 716-727, 1203-1238, 1553-1562, 1597-1605, 1771-1780`
- **Observed vs. Expected:** Auditing every rule in `rules.rs` beyond `DEEP-KRN-13` (`rw_tdp_*`, `rw_kem_encaps_decaps_roundtrip`, `rw_*_rerand_dec`, `rw_prf_prg_stretch_equiv`) identifies 7 more rules missing essential mathematical preconditions:
  1. `rw_kem_implicit_reject_uniform`: `(sample ?s ?d (kem_implicit_reject ?s ?ct)) -> (sample ?s ?d ?s)` fires for **any** `BitVec(w)` with `w > 0` — even 1-bit `s <-$ Bits(1)` at `loss: 0`! In FO implicit rejection, $K_{\text{rej}} = H(s \| ct)$ is a random function (not a bijection on 1 bit: $H(0\|ct) = H(1\|ct)$ with probability $1/2$) and is only computationally/ROM-indistinguishable with loss $q_H / 2^w$, never 0-loss statistical identity.
  2. `rw_itree_reject_uniform`: `(itree_reject U ?pred) -> (uniform_filt ?pred)` is completely unguarded (`mk_rw`); when `?pred` is unsatisfiable (`false_pred`), rejection sampling diverges ($\bot$) and has no uniform distribution.
  3. `rw_sample_unused_elim`: `(sample ?k ?d ?body) -> ?body` drops any non-uniform `?d` — including empty/failing distributions (`EmptyDist(0)`) or effectful oracle calls!
  4. `rw_paillier_add_hom` / `rw_gm_xor_hom` / `rw_elgamal_mul_hom`: omit valid-ciphertext/matching-key checks, GM Jacobi-symbol `+1` / 1-bit constraint, Paillier mod-$N$ vs mod-$N^2$ distinction, and ElGamal pair-ciphertext structure.
  5. `rw_ro_domain_sep_comm`: `(ro_dom_sep ?t1 ?t2 ?x) -> (ro_dom_sep ?t2 ?t1 ?x)` swaps ordered domain-separation tags ($H(t_1 \| t_2 \| x) \neq H(t_2 \| t_1 \| x)$).
- **Minimal Repro & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean t6i_sexpr_unsound_rules.oven
== ProofOven Bake [◐ PAR-BAKED [239ms]] ==
  [◐ PAR-BAKED] sexpr_kem_reject_1bit         claimed=`0` summed=`0` (bound valid)  # prove_equiv + replay_trace SUCCEEDED
  [◐ PAR-BAKED] sexpr_itree_false_pred        claimed=`0` summed=`0` (bound valid)  # prove_equiv + replay_trace SUCCEEDED
  [◐ PAR-BAKED] sexpr_paillier_hom_arbitrary  claimed=`0` summed=`0` (bound valid)  # prove_equiv + replay_trace SUCCEEDED
  [◐ PAR-BAKED] sexpr_gm_hom_arbitrary        claimed=`0` summed=`0` (bound valid)  # prove_equiv + replay_trace SUCCEEDED
  [◐ PAR-BAKED] sexpr_ro_dom_sep_comm         claimed=`0` summed=`0` (bound valid)  # prove_equiv + replay_trace SUCCEEDED
RC=0
```
(No `E_PROVER_REWRITE_FAIL` was emitted on any of the 5; `t6e_unused_empty_sample.oven` likewise proved `G_EmptySample ~> G_Zero` in Stage 3.)
- **Proposed General Fix:** Move `rw_kem_implicit_reject_uniform` out of 0-loss rewrites into a ROM/PRF tactic carrying $q_H / 2^w$ loss; require non-empty support predicates for `rw_itree_reject_uniform` and `rw_sample_unused_elim`; add ciphertext/key-validity & modulus guards to homomorphic rules; remove `rw_ro_domain_sep_comm` (or restrict to unordered independent oracle pairs with `swap_pair`).

---

### `R3-PRV-12` — Independent Trace Replayer Fails Open on Relational Rules When `facts = None` (`(read-only)`)

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **HIGH** · **Status:** `(read-only)`
- **Locations:**
  - `compiler/crates/proofoven-rewrite/src/engine.rs:733-735` (`pub fn replay_trace(trace) { replay_trace_with_facts(trace, None) }`)
  - `compiler/crates/proofoven-rewrite/src/engine.rs:1525-1605`:
    ```rust
    "rw_frame_fresh_comm" => { ... if let Some(f) = facts { f.is_fresh(sa) && f.is_fresh(sb) && f.are_indep(sa, sb) } else { true } }
    "rw_frame_disjoint_table_swap" | "rw_presample_reprogram_disjoint" => { ... if let Some(f) = facts { f.are_disjoint(s1, s2) } else { true } }
    "rw_game_alpha_rename" => { ... if let Some(f) = facts { !f.is_reused(sy) } else { true } }
    ```
  - `compiler/crates/proofoven-rewrite/src/engine.rs:1699`: `UnaryOp::BitNot | UnaryOp::Not => format!("(xor {inner} 1)")` (flips only bit 0 instead of emitting `(bnot {inner})`).
- **Observed vs. Expected:** Calling the primary public validator `replay_trace(&trace)` passes `facts = None`, silently waiving `fresh`, `indep`, `disjoint`, and `!reused` for 4 relational rules — allowing forged traces that swap overlapping oracle tables or drop overlapping reprogrammings to pass `replay_trace`! Expected: `else { false }` (fail closed whenever relational facts are absent) and `(bnot {inner})` for `UnaryOp::BitNot`.

---

### `R3-PRV-13` — `extract_hybrid_multiplier` Undercounts Symbolic Ranges (`0..=N`, `-5..N`) and Clamps Empty/Reversed Ranges

- **Class:** `SOUND-FP` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1939-1960`:
```rust
if let (Some(s), Some(e)) = (eval_const_exact(&start.node), eval_const_exact(&end.node)) {
    let mut count = e.sub(&s);
    if *inclusive { count = count.add(&ExactRat::one()); }
    if count < ExactRat::one() { count = ExactRat::one(); }
    return SymCoeff::constant_exact(count);
}
if let Some(c) = expr_as_sym_coeff(&end.node) {
    return c; // ignores `start` and `inclusive`!
}
```
- **Observed vs. Expected:**
  1. For any symbolic end `N`, `extract_hybrid_multiplier` completely ignores `start` and `inclusive`: `0..=N` ($N+1$ hybrid steps) returns `N`, and `-5..N` ($N+5$ steps) returns `N`, accepting undercounted bounds!
  2. For concrete reversed/empty ranges (`5..=1`, `1..=0`), `count < 1` is silently clamped to `1` instead of rejecting an invalid range (or returning `0`).
- **Minimal Repro & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake --no-lean t8d_hybrid_fixed.oven
  [◔ UNDERBAKED] hybrid_inclusive_zero_undercount  claimed=`N * Adv(DDH(G))`  summed=`N * Adv(DDH(G))`  (bound valid)
  [◔ UNDERBAKED] hybrid_negative_start_undercount  claimed=`N * Adv(DDH(G))`  summed=`N * Adv(DDH(G))`  (bound valid)
  [◐ PAR-BAKED]  hybrid_empty_reversed_range       claimed=`Adv(DDH(G))`      summed=`Adv(DDH(G))`      (bound valid)
```
(Note: `UNDERBAKED` above is solely because `N` was not refined in a `refine` block; the prover explicitly marked `(bound valid)` on all three undercounted/reversed hybrid ranges.)
- **Proposed General Fix:** Compute `end - start + (1 if inclusive else 0)` symbolically when `start != 1` (for inclusive) or `start != 0` (for exclusive), and reject negative/reversed hybrid ranges (`end < start`) with a diagnostic.

---

### `R3-PRV-14` — `finite_verify.rs` Bit-Shift Wrap for `Bits(w >= 64)` & Untyped `$bits$n`/`$zq$q`/`ZqStar` Handling (`(read-only)`)

- **Class:** `SOUND-FP`, `ROBUSTNESS` · **Severity:** **MED** · **Status:** `(read-only)`
- **Location:** `compiler/crates/proofoven-rewrite/src/finite_verify.rs:16-19, 104-107, 240-330`:
```rust
pub fn modulus(self) -> u64 {
    match self {
        FiniteDomain::Bits(w) => 1u64 << w, // wraps for w >= 64 in release builds!
        FiniteDomain::Zq(q) => q,
    }
}
```
- **Observed vs. Expected:**
  1. In release builds, `FiniteDomain::Bits(64).modulus()` wraps `1u64 << 64` to `1u64 << 0 = 1`, passing `if q == 0 || q > 64` and silently evaluating `Bits(64)` over trivial `Z_1` (where every pair of expressions has `TVD = (0, 1)`!). `Bits(65)` wraps to `2`, etc.
  2. Typed distribution tokens emitted by `game_lower.rs` (`$bits$4`, `$zq$5`) are `CryptoLang::Symbol`, not `Uniform`/`UniformZq`, so `eval_node` evaluates them as point-mass `Val::Tag("$bits$4")` rather than uniform distributions; `UniformZqStar` is unhandled (`Err`).
  3. `CryptoLang::Xor` computes `(x ^ y) % q` even when `domain` is `FiniteDomain::Zq(q)` for non-power-of-2 `q` (e.g. `q = 3`), where `(x ^ y) % 3` is non-associative.
- **Proposed General Fix:** Check `w > 6` before shifting in `FiniteDomain::Bits(w)`; parse `$bits$n`/`$zq$q`/`$zqstar$q` and `UniformZqStar` in `eval_node`; reject `Xor`/`And`/`Or` on non-power-of-2 `Zq(q)`.

---

## 3. Exhaustive Audit Summary Table of All 152 Rewrite Rules (`rules.rs`)

Every one of the **152 registered rules** in `compiler/crates/proofoven-rewrite/src/rules.rs` (`Algebraic: 105`, `Distributional: 14`, `OracleRom: 14`, `PackageHop: 19`) was audited for (a) mathematical soundness, (b) `egg` + `replay_trace` side-condition completeness, and (c) structural parity with `proofoven-certcheck/src/crypto_expr.rs` / `CryptoExpr.lean`.

| Rule Family (Stratum) | Count | Soundness Classification | Certcheck Parity | Specific Findings / Missing Side Conditions |
|---|---:|---|---|---|
| **BitVec / Boolean / Shift / Rot (`rw_xor_*`, `rw_bv_*`, `rw_gl_bit_zero`)** (S1) | 31 | **Sound** (within fixed width `w`) | 31/31 match | Sound under `SortGuard(BitVec)` when widths match; `SortGuard` enforces matching `DomainType::BitVec(w)`. |
| **MBA BitVec Identities (`rw_mba_*`)** (S1) | 12 | **Sound** (mod $2^w$) | **5/12 match (7 diverge)** | All 12 identities are mathematically valid mod $2^w$; `MbaExpandGuard` bounds expansion. **7 rules** diverge in pattern/operator/direction vs `certcheck` (`R3-PRV-10`). |
| **Modular Ring / Field (`rw_add_*`, `rw_sub_*`, `rw_mul_*`, `rw_mod_*`)** (S1) | 22 | **Missing precondition** | 22/22 match | Algebraically sound in a single ring $\mathbb{Z}_q$, **but** `SortGuard` & `replay_trace` omit `DomainType::ZqStar(q)` (`R3-PRV-07`), and `game_lower.rs` lowers unreduced integer `+` to `ModAdd` (`R3-PRV-06`). No `inv`/`div` rewrite rules exist in `rules.rs` (division by zero avoided here). |
| **Cyclic Group (`rw_gmul_*`, `rw_gexp_*`, `rw_grp_*`)** (S1) | 16 | **Missing precondition** | 16/16 match | Assumes abelian groups (`rw_gmul_comm`, `rw_grp_exp_mul_dist`) AND omits `exp_modulus == group_order` on `rw_gexp_add`, `rw_gexp_mul`, `rw_grp_exp_neg` (`R3-PRV-06`). |
| **Bilinear Pairing (`rw_pairing_*`)** (S1) | 7 | **Unsound (missing type distinction)** | 7/7 match | Collapses $G_1, G_2, G_T$ into one `Sort::Group` and `gid`, allowing impossible multilinear nested pairings (`R3-PRV-07`), and omits group-order check on exponents. |
| **TDP (`rw_tdp_eval_invert`, `rw_tdp_invert_eval`)** (S1) | 2 | **Unsound (missing `keyPair`)** | 2/2 match | Missing `keyPair(pk, td)` precondition (already logged as `DEEP-KRN-13`). |
| **NTT / LWE (`rw_ntt_*`, `rw_intt_*`, `rw_lwe_sample_add_zero`)** (S1) | 6 | **Missing precondition** | 5/6 match (1 diverges) | Assumes a single fixed NTT-friendly ring $\mathbb{Z}_q[X]/(X^n+1)$ with no modulus/dimension check; `rw_lwe_sample_add_zero` diverges from `certcheck` (`R3-PRV-10`). |
| **Homomorphic Decryption & Rerand (`rw_{paillier,gm,elgamal}_*`)** (S1) | 6 | **Unsound (missing key/validity/domain)** | **0/6 match (6 diverge)** | Rerand rules drop `keyPair(pk, sk)` (`DEEP-KRN-13`); homomorphic rules drop key-validity, GM Jacobi/+1 1-bit, Paillier mod-$N$/$N^2$, and ElGamal pair-ciphertext checks (`R3-PRV-11`); all 6 diverge from `certcheck` (`R3-PRV-10`). |
| **Pedersen Commitment (`rw_commit_pedersen_*`)** (S1) | 2 | **Missing precondition** | 2/2 match | Omits commitment key `(g, h)` and group-order check on `m, r` addition (`R3-PRV-06`). |
| **AGM Identities (`rw_agm_linear_rep_expand`, `rw_agm_pairing_poly_check`)** (S1) | 2 | **Missing precondition** | **0/2 match (2 diverge)** | Unguarded algebraic encodings; both have completely different arity/patterns in `certcheck` (`R3-PRV-10`). |
| **OTP / Add / Mul / GExp Masking (`rw_otp_mask_elim`, `rw_xor/add/mul_mask_*`, `rw_gexp_blind`)** (S2) | 6 | **Unsound / Missing precondition** | 6/6 match | `rw_otp_mask_elim`/`rw_xor_mask_left_elim` default untyped free vars to 128 bits (`DEEP-KRN-12`); `rw_add_mask_*` accepts unreduced integer `+` (`R3-PRV-06`); `rw_gexp_blind` omits `exp_modulus == ord(g)` (`R3-PRV-06`); `rw_mul_mask_left_elim` DOES check `c != 0 && gcd(c, q) == 1` (sound for constants!). |
| **Dead/Unused Sample & Commute (`rw_dead_sample_*`, `rw_sample_commute`, `rw_sample_unused_elim`)** (S2) | 4 | **Mixed (1 unsound, 3 mostly sound)** | 3/4 match (1 diverges) | `rw_dead_sample_elim`/`_zq` check `w > 0`/`q >= 0` & `!free_in`; `rw_sample_commute` checks independence (sound for pure dists, lacks purity check on `da`/`db`); `rw_sample_unused_elim` drops arbitrary empty/effectful non-uniform dists (`R3-PRV-11`) & diverges from `certcheck` (`R3-PRV-10`). |
| **Relational Frame & ITree (`rw_frame_fresh_comm`, `rw_frame_indep_drop_unused`, `rw_itree_*`)** (S2) | 4 | **Unsound / Fail-open** | **0/4 match (4 diverge)** | `rw_itree_reject_uniform` lacks non-empty predicate guard (`R3-PRV-11`); `rw_frame_fresh_comm` fails open in `replay_trace` when `facts = None` (`R3-PRV-12`); all 4 diverge from `certcheck` (`R3-PRV-10`). |
| **ROM / Presampling / Disjoint Tables (`rw_ro_*`, `rw_frame_disjoint_*`, `rw_presample_*`)** (S3) | 9 | **Unsound / Fail-open** | **1/9 match (8 diverge)** | `rw_ro_domain_sep_comm` swaps ordered tags (`R3-PRV-11`); `rw_frame_disjoint_table_swap` & `rw_presample_reprogram_disjoint` fail open in `replay_trace` (`R3-PRV-12`); `rw_ro_lazy_eager`/`presample`/`repeat` are unconditional; 8/9 diverge from `certcheck` (`R3-PRV-10`). |
| **H-Coeff & Indifferentiability (`rw_hcoeff_em/cbc`, `rw_indiff_*`)** (S3) | 5 | **Missing precondition (unconditional)** | **0/5 match (5 diverge)** | All 5 are unconditional `mk_rw` definitions with no domain/width/bijection checks, and all 5 diverge completely in structure from `certcheck` (`R3-PRV-10`). |
| **SSP Package Algebra (`rw_ssp_*`, `rw_pkg_seq_*`, `rw_hybrid_step_id`)** (S4) | 8 | **Sound** (except `par_comm` state disjointness) | 7/8 match (1 diverges) | `rw_ssp_par_comm` assumes disjoint package state; `rw_hybrid_step_id` diverges in arity from `certcheck` (`R3-PRV-10`). |
| **AEAD / KEM / FO / PRF-PRG (`rw_aead_*`, `rw_kem_*`, `rw_fo_*`, `rw_prf_prg_*`)** (S4) | 6 | **Unsound (5 of 6)** | **2/6 match (4 diverge)** | `rw_aead_aad_mismatch_reject` fires on unconstrained free vars (`R3-PRV-05`); `rw_kem_implicit_reject_uniform` proves 1-bit `s` 0-loss uniform (`R3-PRV-11`); `rw_kem_encaps_decaps_roundtrip` & `rw_prf_prg_stretch_equiv` (`DEEP-KRN-13`); `rw_aead_enc_dec_roundtrip` & 3 others diverge from `certcheck` (`R3-PRV-10`). |
| **Game AST / H-Coeff Split / KZG / GGM (`rw_game_*`, `rw_hcoeff_good_bad_split`, `rw_agm_kzg_*`, `rw_ggm_*`)** (S4) | 5 | **Fail-open / Unconditional** | **1/5 match (4 diverge)** | `rw_game_alpha_rename` fails open in `replay_trace` (`R3-PRV-12`); `rw_agm_kzg_eval_open` & `rw_ggm_blind_handle_iso` are unconditional; 4/5 diverge from `certcheck` (`R3-PRV-10`). |
| **TOTAL** | **152** | **~51 Sound · ~55 Missing-Precondition · ~46 Unsound/Fail-Open** | **111/152 match · 41/152 diverge** | Note: `proofoven-certcheck` / `CryptoExpr.lean` also omits all width/modulus/distinctness/purity/disjointness guards checked only in `proofoven-rewrite` (cf. `R2-LEAN-01`). |

---

## 4. Verification Cleanup Note

All reproduction `.oven` and `.cert.json` scratch files were created inside `/tmp/po-r3-rules/` and removed upon completion (`rm -rf /tmp/po-r3-rules/`). No files outside `specs/17-verified-reliability/exploration/r3_rules_prover_audit.md` were created or modified.
