# Round-4 Convergence Exploration #4: `game_ir.rs`, `relational.rs`, `cegis.rs`, and `mutants.rs`

- **Spec / Phase:** Spec 17 (`17-verified-reliability`), Phase A — Round-4 Convergence Exploration Subagent #4
- **Target Files (~3,160 LOC):**
  1. `compiler/crates/proofoven-certcheck/src/game_ir.rs` (1,685 LOC) — Rust `GameIr` AST, `PrhlStep` replayer, oracle inlining, and `is_identical_until_bad` (plus 1-to-1 mirror `lean/ProofOven/Kernel/GameIr.lean`)
  2. `compiler/crates/proofoven-rewrite/src/relational.rs` (582 LOC) — Relational stateful-frame Datalog fact store (and its guard/engine wiring in `rules.rs` / `engine.rs`)
  3. `compiler/crates/proofoven-prover/src/cegis.rs` (482 LOC) — CEGIS simulator synthesizer (`--synthesize-sim`)
  4. `compiler/crates/proofoven-prover/src/mutants.rs` (412 LOC) — Built-in soundness mutant definitions (and `oven mutate --source` driver in `compiler/crates/proofoven-cli/src/mutate.rs`)
- **Binary & Kernel Tested:** Prebuilt `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`; zero `cargo`/`lake` builds performed) + live Lean 4.16.0 via `verify-cert --both`.
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `specs/17-verified-reliability/exploration/deep_kernel_rewrite.md`, `specs/17-verified-reliability/exploration/r2_lean_metatheory_audit.md` (specifically `R2-LEAN-05`), `specs/17-verified-reliability/exploration/r3_rules_prover_audit.md` (`R3-PRV-01`, `R3-PRV-12`), `specs/17-verified-reliability/exploration/r3_bake_bridge_parity.md` (`R3-BRG-02`), `specs/17-verified-reliability/exploration/deep_cryptanalysis_aux.md` (`DEEP-AUX-15`), and Spec 14 `PRO-12`. Zero findings below duplicate any existing item.

---

## 1. Summary Table (`R4-PRV-01`..`R4-PRV-09`)

| ID | Class (§6) | Severity | One-Line Summary | Confirmation |
|---|---|---|---|---|
| `R4-PRV-01` | `SOUND-FP` | **CRITICAL** | `game_ir.rs` `InlineCall` & `splice_callee_call`: fabricates arbitrary oracle bodies while ignoring `oracle_name`, clobbers caller locals/params (`x = secret -> 0`), and clobbers swapped multi-arg calls (`IND_CPA(m1, m0)` encrypts `m1` on both sides) | Confirmed (Rust + live Lean 4 parity) |
| `R4-PRV-02` | `SOUND-FP` | **CRITICAL** | `game_ir.rs` `inline_all_oracle_calls` + `ReductionV2`: splices canonical `DDH` inside a 1,000-iteration loop at single-challenge cost `1 * Adv(DDH)` and splices canonical `PRF_ideal` as stateless fresh samples, dual-certifying a deterministic Two-Time Pad | Confirmed (Rust + live Lean 4 parity) |
| `R4-PRV-03` | `SOUND-FP` | **CRITICAL** | `game_ir.rs` `PrhlStep::AlphaRename`: never checks that `old_var` is locally bound, proving `[Return(Var("secret"))] === [Return(Var("public_zero"))]` at loss `0` | Confirmed (Rust + live Lean 4 parity) |
| `R4-PRV-04` | `SOUND-FP` | **CRITICAL** | `game_ir.rs` `subst_var_in_stmts` / `LoopUnroll`: ignores shadowing by `If` branches and `SetFlag` inside a block, proving `for i in 0..1: if 1: i = 99; return i` (`99`) `=== return 0` (`0`) and `SetFlag("bad"); return bad` (`1`) `=== return 0` (`0`) | Confirmed (Rust + live Lean 4 parity) |
| `R4-PRV-05` | `ROBUSTNESS` / `PANIC` | **HIGH** | `game_ir.rs:1056-1063` (`SwapIndependent`): `stmt_idx + 1 >= g.stmts.len()` wraps `usize::MAX + 1 -> 0` in release mode and panics (`index out of bounds`, `exit 101`) on untrusted V2 certificate JSON | Confirmed (live panic `exit 101`) |
| `R4-PRV-06` | `SOUND-FP` | **HIGH** | `game_ir.rs` `is_identical_until_bad`: `stmts_guarantee_bad` scans past `Return` (dead `SetFlag`), and `bad_flag ∈ g.params` is permitted — both bypass `is_identical_until_bad` cleanly | Confirmed (Rust `verify-cert` bypasses IUB) |
| `R4-PRV-07` | `SOUND-FP` / `INCOMPLETE-SILENT` | **HIGH** | `relational.rs`: `is_effectful_node` omits `OpaqueCall` (deletes adversary calls via `rw_game_dead_assign_elim` in `oven bake`), `dependent` is non-transitive (derives unsound `indep`), `max_facts` drops negative invalidation facts, `rw_frame_fresh_comm` ignores RHS purity, and `prove_equiv_relational` is unwired | Confirmed (CLI `OpaqueCall` deletion) + `(read-only)` Datalog/guards |
| `R4-PRV-08` | `SOUND-FP` / `HARDCODED` | **MED** | `cegis.rs` (`--synthesize-sim`, beyond `PRO-12`): `RewindingZk` omits `is_sigma_rewinding` (emits Schnorr simulator with `synthesized=true` for a 1-round plaintext-leaking malicious protocol), `!oracles.is_empty()` misclassifies `AGM(G)` as `LazyRomProgrammed`, and `synthesized: false` is dead code | Confirmed (CLI `--synthesize-sim`) |
| `R4-PRV-09` | `NAME-BASED` / `HARDCODED` | **MED** | `oven mutate --source` (`mutate.rs`, companion to `mutants.rs`, beyond `DEEP-AUX-15`): 19 hardcoded literal-substring operators abort (`exit 1`) or silently drop coverage on alpha-renamed valid V3 files, kill `SRC-MUT-MAC-01/02` via Stage 1 `E_TYPE_MISMATCH`, and never run Lean 4 | Confirmed (CLI `mutate --source`) |

**Totals:** **9 new findings** — **4 CRITICAL**, **3 HIGH**, **2 MED**, **0 LOW** (all 9 empirically confirmed against `oven 0.5.1`; all 4 CRITICALs dual-certified by BOTH Rust `proofoven-certcheck` AND live Lean 4.16.0).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R4-PRV-01` — `game_ir.rs` `InlineCall` & `splice_callee_call`: Unconstrained Oracle Fabrication, Ignored `oracle_name`, Caller-Local Clobbering, and Sequential-Parameter Clobbering

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via 3 independent exploits passing `oven verify-cert --both` (`✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)`, `rc=0`).
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/game_ir.rs:765-832` (`splice_callee_call`, `inline_oracle_at`), `904-954` (`inline_all_oracle_calls`), `1254-1277` (`PrhlStep::InlineCall`)
  - 1-to-1 Lean mirror: `lean/ProofOven/Kernel/GameIr.lean:591-650, 795-803`
```rust
// game_ir.rs:774-779 (splice_callee_call)
for (p, a) in callee.params.iter().zip(args.iter()) {
    spliced.push(GameStmt::Assign { var: p.clone(), expr: a.clone() });
}
// game_ir.rs:806-822 (inline_oracle_at)
let GameStmt::OracleCall { dst, args, .. } = stmt else { ... }; // oracle_name IGNORED!
for priv_v in &callee.private_state {
    if ctx_vars.contains(priv_v.as_str()) { return Err(...); }
}
```
- **Observed vs. Expected:**
  1. **Unconstrained oracle fabrication & ignored `oracle_name`:** `ProofCertificateV2` has no oracle-definition map; `PrhlStep::InlineCall { stmt_idx, callee }` lets the certificate supply an **arbitrary `callee: GameIr`** directly inside a `ProgramEquiv` proof step and completely ignores `OracleCall.oracle_name` (`..`). Replacing `y = RealSecretOracle(m); return y` with `callee = { name: "TotallyDifferentFakeOracle", params: ["p"], stmts: [Return(Zero)] }` certifies `G0 === [Assign("y", Zero), Return(Var("y"))]` at **loss 0** in BOTH Rust and live Lean 4.
  2. **Caller-local clobbering:** `inline_oracle_at` and `inline_all_oracle_calls` enforce disjointness **only** for `callee.private_state`, never checking `callee.params` or `callee`'s non-private local writes (`stmts_writes(callee.stmts)`). Inlining `callee(params: ["x"], stmts: [Return(Zero)])` into `x = secret; y = PureNoop(0); return x` emits `x = 0`, silently overwriting the caller's live variable `x` from `secret` to `0` (`✓ PARITY ACCEPTED`, Rust + live Lean 4).
  3. **Sequential-parameter clobbering on multi-arg calls:** `splice_callee_call` emits sequential `Assign` statements `p_i = a_i` without fresh temporaries. When a `ReductionV2` calls canonical `IND_CPA` (`params: ["m0", "m1"]`) with swapped arguments `O_CPA(m1, m0)`, `inline_all_oracle_calls` emits `m0 = m1; m1 = m0; ct = Enc(cpa_sk, m0)` (left) and `m0 = m1; m1 = m0; ct = Enc(cpa_sk, m1)` (right) — clobbering `m0` before reading it so **both** endpoints encrypt `m1` (`✓ PARITY ACCEPTED`, Rust + live Lean 4).
- **Commands & Verbatim Output:**
```text
# 1. Arbitrary oracle fabrication (RealSecretOracle replaced by TotallyDifferentFakeOracle returning 0)
$ oven --format plain verify-cert t2a_inline_fab.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=b944d519a06fb511
EXIT=0

# 2. Caller local variable `x = secret` clobbered to `0` by callee parameter `x`
$ oven --format plain verify-cert t2b_clobber.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=d85e39f303016597
EXIT=0

# 3. Canonical IND_CPA(m1, m0) sequential parameter clobbering (both sides encrypt m1)
$ oven --format plain verify-cert t5c_cpa_clobber.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=a8d85d06b58d223c
EXIT=0
```
- **Proposed Fix:** (1) Bind `OracleCall` targets to a certificate-level immutable oracle table (never an ad-hoc `callee` inside `PrhlStep::InlineCall`) and verify `callee.name == oracle_name`; (2) alpha-rename **all** of `callee.params ∪ stmts_writes(callee.stmts) ∪ callee.private_state` to variables strictly disjoint from `game_all_vars(caller)` (or evaluate all `args` into fresh temporaries before binding `callee.params`).

---

### `R4-PRV-02` — `game_ir.rs` `inline_all_oracle_calls` + `ReductionV2`: Uncharged Loop/Multi-Call Amplification (`1000 × DDH` at `1 * Adv(DDH)`) and Stateless-PRF Two-Time Pad Dual-Certified in `ProofCertificateV2`

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via 2 independent canonical `ReductionV2` exploits (`custom_assumption_games: None`, valid symbolic `Adv(DDH)` / `Adv(PRF)` bounds) passing `oven verify-cert --both` (Rust + live Lean 4, `rc=0`).
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/game_ir.rs:835-954` (`inline_calls_recursive`, `inline_all_oracle_calls`)
  - `compiler/crates/proofoven-certcheck/src/hop_v2.rs:230-258` (`canonical_assumption_games("PRF")`), `940-1035` (`ReductionV2`)
  - 1-to-1 Lean mirror: `lean/ProofOven/Kernel/GameIr.lean:619-654`, `lean/ProofOven/Kernel/HopProofV2.lean:454-479`
- **Deduplication Note:** Distinct from `R3-PRV-01` (which targeted `proofoven-prover/src/game_lower.rs`) and `R2-LEAN-05` item 3 (which targeted `custom_assumption_games` and empty `posTerms`). This breaks **canonical** `ProofCertificateV2` reductions with valid `Adv(...)` terms.
- **Observed vs. Expected:**
  1. **Uncharged multi-call / loop challenge amplification:** `inline_all_oracle_calls` recursively inlines `O_DDH()` at **every** call site — including inside `Loop { bound_val: 1000, ... }` — and only checks `inlined_count > 0`. `validate_hop_v2` never scales `advantage_factor` by the number of challenge invocations (nor forbids calling a one-shot challenge assumption like `DDH`/`MLWE`/`CDH` inside a loop). Consequently, a reduction invoking `O_DDH()` **1,000 times** inside a loop is dual-certified at cost **`1 * Adv(DDH)`** instead of `1000 * Adv(DDH)` (arbitrary tightness loss).
  2. **Stateless canonical `PRF_ideal` certifies Two-Time Pad:** `canonical_assumption_games("PRF")` defines `PRF_ideal` as `[Sample("y", Bits(128)), Return(Var("y"))]`. When `reduction_ctx` calls `O_PRF(0)` twice on the **same input `0`**, `inline_all_oracle_calls` splices two independent `Sample` statements into `G1`, dual-certifying `(PRF(prf_k, 0), PRF(prf_k, 0))` (deterministic equality `c1 == c2` with probability 1) as `Adv(PRF)`-indistinguishable from two independent random 128-bit pads (`Pr[c1 == c2] = 2^-128`).
- **Commands & Verbatim Output:**
```text
# 1. Canonical PRF Two-Time Pad (repeated O_PRF(0) -> two independent 128-bit samples)
$ oven --format plain verify-cert t5a_prf_ttp.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=cfa5695fa73f18f4
EXIT=0

# 2. Canonical DDH invoked inside a 1000-iteration loop certified at 1 * Adv(DDH)
$ oven --format plain verify-cert t5b_ddh_loop.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=a58f5afdae3b127a
EXIT=0
```
- **Proposed Fix:** (1) Distinguish single-challenge assumptions (`DDH`, `MLWE`, `CDH`, `DLOG`) from stateful multi-query oracle assumptions (`PRF`, `PRP`, `IND_CPA`): reject `inlined_count > 1` or calls inside `Loop` for single-challenge assumptions unless `advantage_factor` scales by the exact execution count; (2) model `PRF_ideal`/`PRP_ideal` with a persistent memoization table (`rf_tbl[x]`) rather than stateless `Sample`, or restrict stateless `PRF_ideal` inlining to single-call / provably distinct-input sites.

---

### `R4-PRV-03` — `game_ir.rs` `PrhlStep::AlphaRename`: Renaming Unbound Free/Ambient Variables Proves `[Return(secret)] === [Return(public_zero)]` at Loss 0

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via `oven verify-cert --both` (`✓ PARITY ACCEPTED`, Rust + live Lean 4, `rc=0`).
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/game_ir.rs:532-607, 1002-1020`
  - 1-to-1 Lean mirror: `lean/ProofOven/Kernel/GameIr.lean:660-669`
```rust
// game_ir.rs:1002-1020
PrhlStep::AlphaRename { old_var, new_var } => {
    if old_var.trim().is_empty() || new_var.trim().is_empty() { return Err(...); }
    if old_var == new_var { return Err(...); }
    if g.params.iter().any(|p| p == old_var) { return Err(...); }
    if game_all_vars(g).contains(new_var.as_str()) { return Err(...); }
    rename_var_in_game(g, old_var, new_var)
}
```
- **Observed vs. Expected:** `AlphaRename` checks only `old_var ∉ g.params` and `new_var ∉ game_all_vars(g)`, **never verifying that `old_var` is actually bound (written before any read) inside `g`**. Consequently, any free/ambient variable (e.g., global generator `g`, secret `secret`, or message `m` omitted from `params`) can be renamed to any arbitrary distinct free variable `public_zero`. In `GameIr.evalGame`, for any initial environment `ρ` with `ρ("secret") ≠ ρ("public_zero")`, `G0 = [Return(Var("secret"))]` and `G1 = [Return(Var("public_zero"))]` have disjoint outputs (TVD = `1.0`), yet `AlphaRename { old_var: "secret", new_var: "public_zero" }` certifies `G0 === G1` with loss `0` in BOTH Rust and live Lean 4.
- **Command & Verbatim Output:**
```text
$ oven --format plain verify-cert t3_alpha_free.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=3efdd02b83ac0be7
EXIT=0
```
- **Proposed Fix:** Require `old_var` to be strictly locally bound (never live-in at entry of `g.stmts`: every path must write `old_var` before reading it, and `old_var ∉ g.params`), or reject free variables outside `g.params` during `validate_game_limits`.

---

### `R4-PRV-04` — `game_ir.rs` `subst_var_in_stmts` / `LoopUnroll`: Missing Shadowing Propagation Across `If` Branches and `SetFlag` Proves `return 99 === return 0` and `return 1 === return 0`

- **Class:** `SOUND-FP` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via 2 independent exploits passing `oven verify-cert --both` (`✓ PARITY ACCEPTED`, Rust + live Lean 4, `rc=0`).
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/game_ir.rs:617-715` (`subst_var_in_stmts_with_map`), `1279-1306` (`PrhlStep::LoopUnroll`)
  - 1-to-1 Lean mirror: `lean/ProofOven/Kernel/GameIr.lean:558-575, 804-812`
```rust
// game_ir.rs:657-668 & 699-706
GameStmt::If { cond, then_stmts, else_stmts } => {
    out.push(GameStmt::If {
        cond: subst_expr(map, cond),
        then_stmts: subst_var_in_stmts_with_map(then_stmts, x, map),
        else_stmts: subst_var_in_stmts_with_map(else_stmts, x, map),
    });
    // BUG: `shadowed` is NEVER updated when `then_stmts` or `else_stmts` writes `x`!
}
...
GameStmt::SetFlag { bad_flag } => {
    out.push(GameStmt::SetFlag { bad_flag: bad_flag.clone() });
    // BUG: `shadowed` is NEVER updated when `bad_flag == x`!
}
```
- **Deduplication Note:** Distinct from `R2-LEAN-05` item 2 (which targeted `return i` *after* the loop exits because `evalLoop` leaves `idxVar` in `ρ`). This is an **intra-body substitution unsoundness** in `subst_var_in_stmts` (shared by both `LoopUnroll` and `HybridLiftV2` template instantiation).
- **Observed vs. Expected:**
  1. **`If`-branch reassignment ignored (`t4a_loop_if.json`):** In `G0 = [Loop(bound=1, idx="i", body=[If(One, [Assign("i", Nat(99))], []), Return(Var("i"))])]`, `evalGame` sets `i = 0`, executes `i = 99`, and **returns `99`**. `LoopUnroll` calls `subst_var_in_stmts(body, "i", Nat(0))`, which fails to mark `i` shadowed after `If`, substituting `Return(Var("i"))` to `Return(Nat(0))`. Subsequent `BranchCollapse(0)` + `DeadAssignElim(0)` reduce `G0` to `[Return(Nat(0))]` (**returns `0`**) — dual-certified at loss `0` in BOTH Rust and live Lean 4.
  2. **`SetFlag` write ignored (`t4b_loop_setflag.json`):** In `G0 = [Loop(bound=1, idx="bad", body=[SetFlag("bad"), Return(Var("bad"))])]`, `evalGame` sets `bad = 1` via `SetFlag` and **returns `1`**. `LoopUnroll` leaves `shadowed = false` across `SetFlag("bad")` and substitutes `Return(Var("bad"))` to `Return(Nat(0))` (**returns `0`**) — dual-certified at loss `0` in BOTH Rust and live Lean 4.
- **Commands & Verbatim Output:**
```text
# 1. If-branch reassignment to loop index `i`: runtime 99 certified === 0
$ oven --format plain verify-cert t4a_loop_if.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=ef50eca857ebadfa
EXIT=0

# 2. SetFlag writing loop index `bad`: runtime 1 certified === 0
$ oven --format plain verify-cert t4b_loop_setflag.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=db1710c1c0ea7e68
EXIT=0
```
- **Proposed Fix:** In `LoopUnroll`, either (a) emit an explicit `GameStmt::Assign { var: idx_var, expr: Nat(i) }` before each unrolled iteration (which also fixes `R2-LEAN-05` item 2 and `AdvCall.read_state`), or (b) forbid `LoopUnroll` whenever `stmts_writes(body)` contains `idx_var` (and reject `subst_var_in_stmts` whenever `x` is conditionally written in an `If`/`Loop` or written by `SetFlag`).

---

### `R4-PRV-05` — `game_ir.rs:1056-1063` (`SwapIndependent`): Release-Mode Integer Wrap Causes Live Out-of-Bounds Panic (`exit 101`) on Untrusted V2 Certificate JSON

- **Class:** `ROBUSTNESS`, `PANIC` · **Severity:** **HIGH**
- **Confirmation:** Confirmed via live release-binary crash (`exit 101`).
- **Location:** `compiler/crates/proofoven-certcheck/src/game_ir.rs:1055-1063`
```rust
PrhlStep::SwapIndependent { stmt_idx } => {
    if stmt_idx + 1 >= g.stmts.len() {
        return Err(...);
    }
    let s1 = &g.stmts[*stmt_idx];       // PANICS when stmt_idx == usize::MAX!
    let s2 = &g.stmts[*stmt_idx + 1];
```
- **Observed vs. Expected:** Unlike `DeadAssignElim`, `BijectiveSample`, `ExprRewriteAt`, `LoopUnroll`, and `BranchCollapse` (which call `g.stmts.get(*stmt_idx)` first), `SwapIndependent` computes `stmt_idx + 1 >= g.stmts.len()` directly. When an untrusted V2 certificate supplies `"stmt_idx": 18446744073709551615` (`usize::MAX`), release-mode arithmetic wraps `stmt_idx + 1` to `0`, bypassing the bounds check whenever `g.stmts.len() >= 1`, and line 1060 panics immediately. Expected: clean `Err(...)` rejection (`exit 3`).
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain verify-cert t1_panic.json --rust
thread 'main' (215770) panicked at crates/proofoven-certcheck/src/game_ir.rs:1060:30:
index out of bounds: the len is 2 but the index is 18446744073709551615
EXIT=101
```
- **Proposed Fix:** Replace the arithmetic guard with `let (Some(s1), Some(s2)) = (g.stmts.get(*stmt_idx), stmt_idx.checked_add(1).and_then(|j| g.stmts.get(j))) else { return Err(...); };`.

---

### `R4-PRV-06` — `game_ir.rs` `is_identical_until_bad`: Unreachable `SetFlag` After `Return` and Attacker-Controlled `bad_flag ∈ params` Bypass Identical-Until-Bad Verification

- **Class:** `SOUND-FP` · **Severity:** **HIGH**
- **Confirmation:** Confirmed via `oven verify-cert --rust` (both malformed game pairs pass `is_identical_until_bad` without raising `E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED`; blocked only by PC-03's downstream fail-closed `BadEventV2` rejection).
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/game_ir.rs:1506-1532` (`stmts_guarantee_bad`), `1606-1684` (`check_stmts_identical_until_bad`, `is_identical_until_bad`)
  - 1-to-1 Lean mirror: `lean/ProofOven/Kernel/GameIr.lean:872-944`
```rust
// game_ir.rs:1506-1532
fn stmts_guarantee_bad(stmts: &[GameStmt], bad_flag: &str) -> bool {
    for stmt in stmts {
        match stmt {
            GameStmt::SetFlag { bad_flag: f } if f == bad_flag => return true,
            ...
            _ => {} // Does NOT stop on GameStmt::Return!
        }
    }
    false
}
```
- **Observed vs. Expected:**
  1. **Dead `SetFlag` after `Return` (`t6a_iub_ret.json`):** `stmts_guarantee_bad` scans past `GameStmt::Return`, concluding that `If(b, [Return(0), SetFlag("bad")], [SetFlag("bad")])` unconditionally guarantees `bad = true` on exit, even though the `SetFlag("bad")` in the `then` branch is unreachable dead code. The same dead-code scan affects `contains_flag_set` and straight-line `check_stmts_identical_until_bad`.
  2. **Attacker-controlled `bad_flag ∈ params` (`t6b_iub_param.json`):** `is_identical_until_bad` never checks `bad_flag ∉ g_from.params` (nor ensures `bad_flag` starts at `false`). Passing `params: ["bad", "secret"]` with `G0 = [If(Var("bad"), [SetFlag("bad"), Return(Var("secret"))], [Return(0)])]` and `G1 = [If(Var("bad"), [Return(0)], [Return(0)])]` satisfies monotonicity, `contains_flag_set(G0)`, and the `c1 == Var(bad_flag)` branch skip — even though `G1` never sets `bad` and `G0` leaks `secret` whenever the caller passes `bad = 1`.
- **Commands & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain verify-cert t6a_iub_ret.json --rust
Verdict  ✗ REJECTED (465 µs, 1 cert(s))
  cert[0] rejected: [E_CERT_V2_PR_BAD_PROOF_FAILED] PrBadProofFailed { hop_index: 0, detail: "unsupported BadEventV2 evidence: PrBadProof arithmetic is not bound to the hop's game ASTs (fail closed)" }

$ compiler/target/release/oven --format plain verify-cert t6b_iub_param.json --rust
Verdict  ✗ REJECTED (496 µs, 1 cert(s))
  cert[0] rejected: [E_CERT_V2_PR_BAD_PROOF_FAILED] PrBadProofFailed { hop_index: 0, detail: "unsupported BadEventV2 evidence: PrBadProof arithmetic is not bound to the hop's game ASTs (fail closed)" }
```
*(Control: `MUT-V2-BAD-EVENT-DIFF-BEFORE` fails earlier at `is_identical_until_bad` with `E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED`.)*
- **Proposed Fix:** (1) Stop scanning in `stmts_guarantee_bad`, `contains_flag_set`, and `check_stmts_identical_until_bad` upon encountering `GameStmt::Return` (returning `false` for `stmts_guarantee_bad` if `Return` precedes `SetFlag`); (2) reject `is_identical_until_bad` whenever `bad_flag` appears in `g_from.params` or `g_to.params`, and require both games to agree on every `SetFlag` reachable while `bad_flag == 0`.

---

### `R4-PRV-07` — `relational.rs`: `is_effectful_node` Omits `OpaqueCall` (Deletes Adversary Calls in `oven bake`), Non-Transitive `dependent`, `max_facts` Drops Negative Facts, Unchecked RHS Purity in `rw_frame_fresh_comm`, and Unwired `prove_equiv_relational`

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **HIGH**
- **Confirmation:** `OpaqueCall` deletion confirmed live via `oven bake --no-lean`; Datalog/guard/wiring flaws verified `(read-only)` against source.
- **Locations:**
  - `compiler/crates/proofoven-rewrite/src/relational.rs:41-66` (`is_effectful_node`), `171-250` (`assert_reused`/`assert_overlap`/`assert_dependent`/`assert_impure`), `425-510` (`saturate_datalog`, `seed_node`)
  - `compiler/crates/proofoven-rewrite/src/rules.rs:902-921` (`RelationalFreshCommGuard`), `1633, 1662`
  - `compiler/crates/proofoven-rewrite/src/engine.rs:60-100` (`prove_equiv_relational`)
- **Deduplication Note:** Distinct from `R3-PRV-12` (which targeted `replay_trace` passing `facts = None`).
- **Observed vs. Expected:**
  1. **Confirmed — `is_effectful_node` omits `CryptoLang::OpaqueCall` (`relational.rs:41-66`):** Every non-builtin `.oven` oracle/adversary/function call lowers to `CryptoLang::OpaqueCall` (`(opaque head (opaque_args ...))`), yet `is_effectful_node` omits `OpaqueCall`. As a result, `is_pure_eclass` marks `(opaque A_leak (opaque_args sk opaque_nil))` as **pure**, and `rw_game_dead_assign_elim` deletes the adversary call in `oven bake` (`RC=0`, `◐ PAR-BAKED`), whereas the control `(game_let tmp (ro h sk) out)` is properly rejected (`RC=5`, `🔥 BURNT`).
  2. **`(read-only)` Non-transitive `dependent` derives unsound `indep` (`relational.rs:437-510`):** `seed_node` inserts direct 1-hop dependencies `(v, fv)` for `FrameBind`/`GameLet`/`Sample` and inserts every symbol leaf into `pure_exprs`. `saturate_datalog` has no transitivity rule (`dependent(a, b) ∧ dependent(b, c) => dependent(a, c)`). Thus for `y = f(x); z = g(y)` with `fresh(x)`, Rule 3 (`fresh(x) ∧ pure(z) ∧ ¬dependent(x, z) => indep(x, z)`) **unsoundly derives `indep(x, z)`**.
  3. **`(read-only)` Negative invalidation facts silently dropped at `max_facts` (`relational.rs:171-250`):** `assert_reused`, `assert_overlap`, `assert_dependent`, and `assert_impure` all gate insertion behind `if self.total_facts() < self.max_facts` (`16_384`, reached by $O(n^2)$ `fresh × pure` pairs for ~129 symbols). Once full, negative invalidation facts are dropped and subsequent queries fail open.
  4. **`(read-only)` `rw_frame_fresh_comm` ignores RHS purity (`rules.rs:902-921`):** `RelationalFreshCommGuard` checks `fresh(a) ∧ fresh(b) ∧ indep(a, b)` and syntactic free-variable disjointness, but **never checks `is_pure_eclass(ea)` or `is_pure_eclass(eb)`**, allowing two effectful table/RO mutations on the same table to be swapped; similarly `rw_frame_disjoint_table_swap` does not check purity of `k1, v1, k2, v2`.
  5. **`(read-only)` `prove_equiv_relational` is unwired from production:** Zero callers exist outside `proofoven-rewrite/tests/phase6_relational_egglog_tests.rs`. Because `seed_from_expr` never inserts `fresh` or `disjoint` facts, `rw_frame_fresh_comm`, `rw_frame_disjoint_table_swap`, and `rw_presample_reprogram_disjoint` are dead code during `oven bake`.
- **Commands & Verbatim Output:**
```text
# Exploit: adversary call (opaque A_leak ...) deleted by rw_game_dead_assign_elim
$ compiler/target/release/oven --format plain bake --no-lean rel_l2_opaque.oven
== ProofOven Bake [◐ PAR-BAKED [231ms]] ==
  [W_PROVER_UNCHECKED_TACTIC] ... by egg ("(game_let tmp (opaque A_leak (opaque_args sk opaque_nil)) out)", "out")
EXIT=0

# Control: (ro h sk) is in is_effectful_node and is blocked
$ compiler/target/release/oven --format plain bake --no-lean rel_l2_ro.oven
== ProofOven Bake — Burnt Forensics [🔥 BURNT [233ms]] ==
  [E_PROVER_REWRITE_FAIL] (error · 🔥 BURNT) rewrite equivalence failed: e-graph saturated (6 nodes, 5 iters) without proving equivalence
EXIT=5
```
- **Proposed Fix:** (1) Add `CryptoLang::OpaqueCall(_)` (and `DeadSample`/`Seq`/`UniformFilt`) to `is_effectful_node` so unknown calls default to impure; (2) transitively close `dependent` (and key facts by alpha-normalized binder IDs rather than flat symbols); (3) never drop negative invalidation facts at `max_facts` (set a `poisoned` flag that fails closed on positive queries instead); (4) require `is_pure_eclass` on `?ea`/`?eb` in `RelationalFreshCommGuard` (and on keys/values in disjoint table swap); (5) either wire `prove_equiv_relational` from `proofoven-prover` with verified freshness/disjointness facts or remove dead rules.

---

### `R4-PRV-08` — `cegis.rs` (`--synthesize-sim`): Missing `is_sigma_rewinding` Guard Emits Schnorr Simulator for Arbitrary Malicious Plaintext-Leaking Protocols, `!oracles.is_empty()` Misclassifies `AGM(G)`, and `synthesized: false` Is Dead Code

- **Class:** `SOUND-FP`, `HARDCODED` · **Severity:** **MED**
- **Confirmation:** Confirmed via live `oven bake --no-lean --synthesize-sim`.
- **Locations:** `compiler/crates/proofoven-prover/src/cegis.rs:141-145, 226-260, 330-346, 365-388, 465-481`
- **Deduplication Note:** Extends Spec 14 `PRO-12` (which noted hardcoded template strings not wired into proofs) with concrete classification and synthesis-reporting bugs inside `cegis.rs`.
- **Observed vs. Expected:**
  1. **`RewindingZk` accepts arbitrary malicious plaintext-leaking protocols (`L365-374`):** `check_template_counterexamples(SimTemplate::RewindingZk, f)` never checks `if !f.is_sigma_rewinding`. On a 1-round malicious protocol `PlaintextLeak` that literally transmits `A -> B: sk` (triggering `[E_INFOFLOW_SECRET_LEAK]`), `HonestTranscript` is refuted by `is_malicious` and `RewindingZk` is immediately accepted with `synthesized=true`, `"ACCEPTED (0 counterexamples)"`, and a hardcoded Schnorr `A = g^z * pk^(-c)` simulator — even though the protocol has no group, no challenge, and leaks `sk` in the clear.
  2. **`!oracles.is_empty()` misclassifies non-ROM oracles (`L141-145`):** `let has_rom = !oracles.is_empty() || oracles.iter().any(... "rom" ...)` makes the ROM check dead code, so `protocol AgmProto realizes F_Agm oracles G_o: AGM(G)` is misclassified as `LazyRomProgrammed` with `ROM.LazyProgrammingEquivalence` obligations.
  3. **Unreachable `synthesized: false` & AST gaps (`L226-260, 335, 384-388, 477`):** `ExtractorIdeal` produces `0` counterexamples unconditionally, so `synthesize_simulator` can **never** return `synthesized: false` for any protocol; `scan_stmt` omits `Stmt::Return`/`Assert`/`Match`/`Leak`/`Deliver`; and `render_expr` drops binary operators (`format!("{} {}", lhs, rhs)`).
- **Commands & Verbatim Output:**
```text
# 1. Malicious 1-round plaintext-leaking protocol gets Schnorr RewindingZk (`synthesized=true`)
$ compiler/target/release/oven --format plain bake --no-lean --synthesize-sim cegis_malicious_leak.oven
  [E_INFOFLOW_SECRET_LEAK] protocol `PlaintextLeak`: secret `sk` -> sink `A -> B` ...
CEGIS Simulator Synthesis (1 protocol(s))
  Protocol      : PlaintextLeak (realizes `F_Secret`)
  Template      : RewindingZk  ·  iterations=2  ·  synthesized=true
  Notes         : iter 1: HonestTranscript refuted by [malicious_corruption_requires_extraction_or_rewinding]; iter 2: RewindingZk ACCEPTED (0 counterexamples)
    simulator Sim_PlaintextLeak for PlaintextLeak realizing F_Secret:
      c <-$ Z_q; z <-$ Z_q; A = g^z * pk^(-c); output (A, c, z)
EXIT=0

# 2. Valid AGM(G) oracle protocol misclassified as LazyRomProgrammed
$ compiler/target/release/oven --format plain bake --no-lean --synthesize-sim cegis_agm.oven
  Protocol      : AgmProto (realizes `F_Agm`)
  Template      : LazyRomProgrammed  ·  iterations=3  ·  synthesized=true
  Obligations   : 2 (- ROM.LazyProgrammingEquivalence, - ROM.CollisionBadEvent)
EXIT=0
```
- **Proposed Fix:** Require `f.is_sigma_rewinding` for `RewindingZk`, remove the `!oracles.is_empty()` short-circuit in `has_rom`, refuse synthesis (`synthesized: false`) when no template matches or when `check_infoflow` reports a secret leak, and scan all `Stmt` variants.

---

### `R4-PRV-09` — `oven mutate --source`: Hardcoded Literal-Substring Operators Abort or Silently Drop Coverage on Alpha-Renamed V3 Files, Kill MAC Mutants at Stage 1 Typecheck, and Skip Lean 4

- **Class:** `NAME-BASED`, `HARDCODED` · **Severity:** **MED**
- **Confirmation:** Confirmed via live `oven mutate --source` on alpha-renamed copies of the reference V3 files.
- **Locations:** `compiler/crates/proofoven-cli/src/mutate.rs:1244-1575` (`generate_source_mutants`), `1677-1689` (`evaluate_source_bake_verdict`)
- **Deduplication Note:** Distinct from `DEEP-AUX-15` (which audited `oven mutate --suite soundness` / `mutants.rs`).
- **Observed vs. Expected:**
  1. **Brittle literal-substring mutation matching:** All 19 `SRC-MUT-*` operators use hardcoded `source.contains(...)` / `source.replacen(...)` tuned to the exact variable names and constants of the 4 reference test files (`" * pk ^ r"`, `"(G.g ^ sk, sk)"`, `"return F(k, m)"`, `"(msg + pad) % 257"`, `"(secret + r * 2) % 17"`, `"D.encrypt(ss, m)"`, `"return (c_kem, c_dem)"`).
     - Alpha-renaming locals in `tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven` (`ss -> key_s`, `c_dem -> ct_dem`, `K -> Kem`, `D -> Dem`) still bakes `✓ BAKED`, yet `oven mutate --source` fails with `EXIT=1` (`no source-level cryptographic mutation operators matched target file`).
     - Alpha-renaming `k -> key, m -> msg` in `tests/phase11_slices234/prf_mac_euf_cma_v3.oven` silently drops 3/4 mutants (`SRC-MUT-MAC-01/02/03`) while reporting `✓ 1/1 (100.0%)` (`EXIT=0`).
     - Alpha-renaming `sk -> s_key, r -> nonce` in `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` silently drops all 3 scheme mutants (`SRC-MUT-01/02/04`) while reporting `✓ 3/3 (100.0%)` (`EXIT=0`).
  2. **Stage 1 type-error kills masquerading as semantic kills:** On unmodified `tests/phase11_slices234/prf_mac_euf_cma_v3.oven`, `SRC-MUT-MAC-01` (`return 0` in `tag() -> Bits(128)`) and `SRC-MUT-MAC-02` (`return (F(k, m), k)`) both fail Stage 1 with `E_TYPE_MISMATCH` (`✗ RAW`), never exercising the CoreV3 MAC verifier.
  3. **Lean 4 never invoked:** `evaluate_source_bake_verdict` (`mutate.rs:1677-1689`) hardcodes `certify_rust: true, certify_lean: false, certify_both: false`, ignoring live Lean 4 even when `--lean-root` is passed.
- **Commands & Verbatim Output:**
```text
# 1. Alpha-renamed HybridPKE bakes cleanly (✓ BAKED) but aborts mutate --source (EXIT=1)
$ compiler/target/release/oven --format plain bake --no-lean hyb_renamed.oven
== ProofOven Bake [✓ BAKED [286ms]] ==
$ compiler/target/release/oven --format plain mutate --source hyb_renamed.oven
error: no source-level cryptographic mutation operators matched target file
EXIT=1

# 2. Alpha-renamed PRF-MAC drops 3/4 mutants and still awards 100.0% (EXIT=0)
$ compiler/target/release/oven --format plain mutate --source mac_renamed.oven
Source    mac_renamed.oven
Baseline  ✓ BAKED (V3 semantic certified)
Killed: 1 / 1 (100.0%)  (required: 100.0%, 387.5ms)
EXIT=0

# 3. Unmodified PRF-MAC: SRC-MUT-MAC-01 and SRC-MUT-MAC-02 killed at Stage 1 E_TYPE_MISMATCH (✗ RAW)
$ compiler/target/release/oven --format plain mutate --source tests/phase11_slices234/prf_mac_euf_cma_v3.oven
 SRC-MUT-MAC-01   tag   Replace PRF-MAC tag with constant 0 (`return 0`)              E_TYPE_MISMATCH  ✗ RAW  KILLED
 SRC-MUT-MAC-02   tag   Leak secret key `k` alongside MAC tag (`return (F(k, m), k)`) E_TYPE_MISMATCH  ✗ RAW  KILLED
```
- **Proposed Fix:** Implement AST-based mutation operators over `SourceFile` / `TypedIr` (independent of identifier spelling and concrete modulus literals), ensure type-preserving semantic mutations (e.g., `return 0:128` for `Bits(128)`), exclude `✗ RAW` parse/type errors from counting as semantic kills, and wire `--certify-both` / Lean 4 execution into `evaluate_source_bake_verdict`.

---

## 3. Clean Invariants & Convergence Assessment per Target File

1. **`compiler/crates/proofoven-certcheck/src/game_ir.rs` (1,685 LOC) — NOT CONVERGED (4 CRITICAL + 2 HIGH new bugs):**
   - *Clean invariants verified:* `validate_game_limits` is iterative (stack-safe on deep nesting) and validates all sampling domains (`Bits(0)`, `Fin(0)`, `order_bits > 1024`, empty identifiers); `Domain::is_valid` enforces `MAX_POW2_BITS = 1024`; `BranchCollapse` properly requires `Const::One`, `Const::Zero`, or syntactically identical branches; `DeadAssignElim` / `BijectiveSample` / `ExprRewriteAt` / `LoopUnroll` / `BranchCollapse` safely use `.get(*stmt_idx)` (only `SwapIndependent` had the `stmt_idx + 1` overflow panic); `SwapIndependent` properly restricts to `Assign`/`Sample` and checks RAW/WAW/WAR disjointness on `stmt_reads`/`stmt_writes`.
   - *Convergence verdict:* **High residual risk** — together with `R2-LEAN-05` and `R3-BRG-02`, nearly every `PrhlStep` (`InlineCall`, `AlphaRename`, `LoopUnroll`, `BijectiveSample`, `DeadAssignElim`, `SwapIndependent`) and `is_identical_until_bad` has now been audited end-to-end across both Rust and Lean 4. No unaudited code remains in `game_ir.rs`.

2. **`compiler/crates/proofoven-rewrite/src/relational.rs` (582 LOC) — CONVERGED after `R4-PRV-07`:**
   - *Clean invariants verified:* `canon_pair` canonicalizes symmetric relations (`Disjoint`, `Overlap`, `Indep`, `Dependent`) deterministically via `BTreeSet`; `sync_with_egraph` computes a genuine union-sound bottom-up least fixpoint for `impure_eclasses` (correctly handling e-graph cycles); `estimated_mem_bytes` and `max_facts` prevent unbounded heap growth; no panics or integer overflows exist in `relational.rs`.
   - *Convergence verdict:* Fully audited. Beyond `R4-PRV-07` (and `R3-PRV-12` in `engine.rs`), no further bugs remain in `relational.rs`.

3. **`compiler/crates/proofoven-prover/src/cegis.rs` (482 LOC) — CONVERGED after `R4-PRV-08`:**
   - *Clean invariants verified:* Pure deterministic AST scan + template formatting; no panics, crashes, integer overflows, or secret leakage inside the generated simulator code itself (templates never copy secret variables from the protocol body into `oven_code`). Emitted `.oven` skeletons for `RewindingZk` and `LazyRomProgrammed` parse and pass `oven check`.
   - *Convergence verdict:* Fully audited; all issues are captured by Spec 14 `PRO-12` + `R4-PRV-08`.

4. **`compiler/crates/proofoven-prover/src/mutants.rs` (412 LOC) & `oven mutate --source` — CONVERGED after `R4-PRV-09`:**
   - *Clean invariants verified:* `mutants.rs` is a pure static data definition of 22 `MutantSpec` records (no executable logic, no panics, no crashes). `run_v2_soundness_mutant_suite` (`mutate.rs:640-965`) cleanly kills 12/12 V2 mutants with exact expected rejection codes (`Observed Verdict: 🔥 BURNT`) — though note that its base helpers `make_v2_valid_bad_event_cert` and `make_v2_valid_hybrid_cert` rely on `BadEventV2` which now fails closed downstream (post-IUB) under PC-03.
   - *Convergence verdict:* Fully audited; all issues are captured by `DEEP-AUX-15` (suite soundness) + `R4-PRV-09` (`mutate --source`).
