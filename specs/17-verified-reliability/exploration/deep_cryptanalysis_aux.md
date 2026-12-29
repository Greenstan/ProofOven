# Deep-Dive Exploration Report #6: Cryptanalysis Engines, Symbolic/Equiv, CLI Tools, LaTeX & WASM

- **Scope:** `compiler/crates/proofoven-cryptanalysis/` (excluding ZK circuit detectors covered by Subagent #4), `compiler/crates/proofoven-latex/`, `compiler/crates/proofoven-wasm/`, and `compiler/crates/proofoven-cli/src/{resolve,cook,rust_codegen,mutate,artifact,roast,bake}.rs` + `compiler/crates/proofoven-ir/src/{resolve,freshness}.rs`.
- **Binary tested:** `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`).
- **Exclusions:** Already-logged issues in `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01`..`S17-A-12`, `KI-01`, `KI-02`, fixed Spec 16 `at01`..`at11`) are NOT re-reported unless materially broader or newly broken. A dedicated subsection pinpoints the exact root cause of `KI-02` as requested.

---

## 1. Summary Table of New Findings

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `DEEP-AUX-01` | `NAME-BASED`, `HARDCODED`, `SOUND-FN`, `SOUND-FP` | **CRITICAL** | `reduction_falsify.rs` fabricates a hardcoded `1/4` TVD `🔥 BURNT` witness (`RED-PSI-QUARTER`, `✓ VERIFIED`) for any theorem named `*guess*`/`*prop_a2*`/`*prop_a3*`, even on identical games | Confirmed |
| `DEEP-AUX-02` | `SOUND-FP`, `INCOMPLETE-SILENT`, `TRANSLATION-UNSOUND` | **CRITICAL** | `oven attack --pillar equiv` (`trace_equiv.rs`) silently drops loops/handlers, collapses lists/hex/fields to `"opaque"`, truncates `encrypt` past 2 args, and mishandles `if ... != ...`, reporting `✓ EQUIVALENT` on secret-leaking protocols | Confirmed |
| `DEEP-AUX-03` | `SOUND-FP`, `MAPPING-WRONG` | **CRITICAL** | `bake.rs` `KEY_RECOVERY_REFUTED_NOTIONS` omits `IND_EAV`, demoting a verified 1-query `BRK-19` key-recovery witness on Caesar cipher to a warning and awarding `◌ PROOFED` + `Provable: ∞ (IT) b` (`exit 0`) | Confirmed |
| `DEEP-AUX-04` | `SOUND-FN`, `NAME-BASED` | **CRITICAL** | `bake.rs` `scope_matches_ident` matches bare leaf names across modules: an unclaimed broken `LegacyMod.Cipher` wrongly burns `claim: SecureMod.Cipher is IND_CPA` (`🔥 BURNT`, `exit 5`) | Confirmed |
| `DEEP-AUX-05` | `SOUND-FP` | **CRITICAL** | All cipher probes (`BRK-22`/`23`/`24`/`25`) explicitly skip `ct == pt` and cap scalar XOR at 64 bits; an identity cipher (`return m`) claiming `IND_CPA` gets `◌ PROOFED` (`Provable: ∞ (IT) b`, `exit 0`), and 128-bit fixed-key XOR gets `NO ATTACK FOUND` | Confirmed |
| `DEEP-AUX-06` | `SELF-ASSERTED`, `TRANSLATION-UNSOUND`, `SOUND-FP` | **CRITICAL** | `oven cook --to rust --certify` prints `✓ CERTIFIED` + `Lean 4 translation cert: VERIFIED` without running Lean 4 on a tautological `.cert.lean` (`rfl`/`.length = 64`), while generated Rust silently wraps `Int` in `i64`, uses truncating `/` vs `oven roast` floor `/`, and emits duplicate `fn main()` | Confirmed |
| `DEEP-AUX-07` | `SOUND-FP`, `UNCERTAINTY-HIDDEN`, `NAME-BASED` | **CRITICAL** | Native `symbolic_msr.rs` returns `MsrVerdict::Verified` after hitting `budget.max_depth` / `max_branching_per_rule`, uses name-based secret detection & DH recognition, and collapses same-length hex literals | `(read-only)` |
| `DEEP-AUX-08` | `SOUND-FP`, `UNCERTAINTY-HIDDEN` | **HIGH** | `run_l1_falsifier` defaults `AnalysisReport.verdict` to `OvenVerdict::Baked` even with no proofs/claims or `W_ATTACK_INCONCLUSIVE`, exposed directly by `oven --format json attack` and `proofoven-wasm::attack` (`ok: true, verdict: "Baked"`) | Confirmed |
| `DEEP-AUX-09` | `NAME-BASED`, `SOUND-FP`, `SOUND-FN` | **HIGH** | Standalone `BRK-22`/`BRK-23` gate on `param_name_is_key`: renaming `k` → `material` bypasses 8-bit brute force (`NO ATTACK FOUND`), while a benign `add_offset(x: Byte, k: Byte)` helper triggers `🔥 BURNT` (`BRK-22`) | Confirmed |
| `DEEP-AUX-10` | `NAME-BASED`, `SOUND-FP` | **HIGH** | `ConcurrentRosDetector` (`zk_detectors.rs`) suppresses `E_PROTO_CONCURRENT_ROS` if any dead/unused `H(sid)` call appears anywhere in the protocol, without checking dataflow to the challenge | Confirmed |
| `DEEP-AUX-11` | `SOUND-FP` | **HIGH** | `BRK-25` (`extract_output_pair`) strictly requires 2-element return tuples: a 3-message three-time pad `return (c1, c2, c3)` evades `BRK-25` in `oven attack` (`NO ATTACK FOUND`, `exit 0`) | Confirmed |
| `DEEP-AUX-12` | `SOUND-FP`, `UNCERTAINTY-HIDDEN` | **HIGH** | `oven verify-artifact` awards `◐ SILVER / FUNCTIONAL` (`ok: true`, `exit 0`) to empty comment-only files and unclaimed broken Caesar ciphers (and defaults to `RustOnly` for `Gold` without running Lean 4) | Confirmed |
| `DEEP-AUX-13` | `DRIFT`, `SOUND-FP` | **HIGH** | `oven resolve` advertises 40 primitives (e.g. `FROST` → `stdlib/frontier_advanced.oven`) as `"L3-certified self-hosted .oven stdlib"` when `verify-artifact` marks `frontier_advanced.oven` `🔥 BURNT` (0/13 stdlib files are L3-certified), and recommends non-runtime-backed `MLDSA` as `#1` | Confirmed |
| `DEEP-AUX-14` | `INCOMPLETE-SILENT`, `DRIFT` | **HIGH** | `oven cook --to latex` silently drops all `theorem`/`lemma`/`reduction`/`simulator` declarations (hiding `admit`s in default mode), drops `game` base (`from G0`), drops protocol `threat`/`assuming` headers, and corrupts `~=_s` → `\approx_c_s` in `ascii_to_latex_text` | Confirmed |
| `DEEP-AUX-15` | `NAME-BASED`, `HARDCODED`, `SOUND-FP` | **HIGH** | `oven mutate --suite soundness` reports `22/22 (100.0%) KILLED` using two private name-based AST checks absent from `oven bake`, counts `✓ BAKED` verdicts as `KILLED` (`MUT-ZKP-DROP`, `MUT-REPLAY-GUARD`), and relies on `DEEP-AUX-01` for `MUT-PSI-QUARTER` | Confirmed |
| `DEEP-AUX-16` | `SOUND-FN` | **MED** | (a) `NONCE-REUSE` falsely flags a long-term key `k <-$ Bits(128)` reused across a `for` loop even when each `AES_GCM.encrypt` call samples a fresh nonce `n <-$ Bits(96)`; (b) `trace_equiv` falsely marks observationally equivalent `if diff(0,1)==0: output 42 else: output 42` as `✗ DISTINGUISHED` (`exit 5`) | Confirmed |

---

## 2. Detailed Findings (§6 Format)

### `DEEP-AUX-01` — Hardcoded Name-Based `RED-PSI-QUARTER` Falsifier Burns Clean Proofs (`CRITICAL`)

- **Class:** `NAME-BASED`, `HARDCODED`, `SOUND-FN`, `SOUND-FP`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/reduction_falsify.rs:422-454`
```rust
    let mentions_quarter_bug = low_name.contains("prop_a2")
        || low_name.contains("prop_a3")
        || low_name.contains("psi_guess")
        || (claim_text.contains("guess") && !claim_text.contains("fresh"))
        || (low_name.contains("guess") && (bound_is_zero || bound_is_negl));
    ...
    if mentions_quarter_bug && !conditioned_on_fresh && (bound_is_zero || bound_is_negl) {
        // Exact 4-outcome finite-domain guessing experiment:
        // Real = (1/2, 1/4, 1/4, 0), Ideal = (1/4, 1/4, 1/4, 1/4) => exact TVD = 1/4.
        let dist_real = [(1u64, 2u64), (1, 4), (1, 4), (0, 1)];
        let dist_ideal = [(1u64, 4u64), (1, 4), (1, 4), (1, 4)];
        if let Some(w) = falsify_finite_bound_named("RED-PSI-QUARTER", name, span, 0, 1, &dist_real, &dist_ideal) {
            witnesses.push(w);
        }
    }
```
- **Observed vs Expected & Ground Truth:** For mathematically identical games `G0` (`(x xor k) xor k`) and `G1` (`x`), exact total variation distance is $\mathrm{TVD}(G_0, G_1) = 0 \le 0$. Renaming the theorem from `my_clean_bound` to `my_guess_bound` causes `oven bake` to emit `🔥 BURNT` (`exit 5`) with a fabricated 4-outcome distribution `(1/2, 1/4, 1/4, 0)` vs `(1/4, 1/4, 1/4, 1/4)` labeled `✓ VERIFIED (re-executed)`, violating §2 Principles 3, 4, and 7. Conversely, `benchmarks/v2/correctness_suite/cases/broken/b14_psi_ca_broken_quarter_bound.oven` is only caught by its name substring.
- **Minimal Repro & Verbatim Output:**
```oven
level L3
game G0:
  k <-$ Bits(256)
  y = (x xor k) xor k
  return y

game G1:
  k <-$ Bits(256)
  y = x
  return y

theorem my_guess_bound
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 0
```
Command: `compiler/target/release/oven --format plain bake --no-lean prop_a2_clean.oven`
```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT [233ms]] ==
Verdict  🔥 BURNT  (1 verified witness(es) · 233.0ms)
Defect #1 · [RED-PSI-QUARTER] ReductionCounterexample · target `my_guess_bound` · ✓ VERIFIED (re-executed)
  Summary: Reduction bound falsified on `my_guess_bound`: exact finite-domain TVD = 1/4 (0.2500) strictly
           exceeds claimed bound 0 (0.0000).
  Code: E_REDUCTION_FALSIFIED · Advantage: 0.2500 (bound: 0.0000)
    1. Evaluate exact rational TVD over 4 finite-domain outcomes: 1/4 (0.250000)
    2. Optimal distinguisher event T = [0]: Pr[T|Real] = 1/2, Pr[T|Ideal] = 1/4
    3. Exact check 1/4 > 0 -> COUNTEREXAMPLE VERIFIED!
EXIT=5
```
- **Control:** Renaming `my_guess_bound` → `my_clean_bound` produces `== ProofOven Bake [◌ PROOFED [266ms]] ==` (`0 verified attack witnesses found`, `EXIT=0`).
- **Family Search:** Also in `reduction_falsify.rs:459`, `witness_from_rat_violation` synthesizes a dummy 2-outcome distribution `(loss, 1-loss)` vs `(0, 1)` and sets `reexecuted_verified: true` without executing games; it also returns `None` if `loss > 1` (`loss.num > loss.den`) and ignores sums of multiple hop losses (only checks individual hops).
- **Proposed General Fix:** Delete the name-based `mentions_quarter_bug` branch completely. Finite-domain TVD falsification must enumerate exact distributions by executing the actual lowered games on small parameter instantiations (Oracle O2), never hardcoding canned distributions or matching theorem identifiers.

---

### `DEEP-AUX-02` — `oven attack --pillar equiv` (`trace_equiv.rs`) Silently Drops Constructs & Reports `EQUIVALENT` on Secret-Leaking Protocols (`CRITICAL`)

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`, `TRANSLATION-UNSOUND`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:2905-2913, 3026-3028, 3182, 3305-3337, 3421-3454`
```rust
// line 3182:
ProtoStmt::State(_) | ProtoStmt::OnHandler { .. } | ProtoStmt::Stmt(_) => {}
// line 3305-3316:
let (l, r) = match &cond.node {
    Expr::Binary { op: BinOp::Eq, lhs, rhs } => (...),
    other => (lower_oven_expr_to_biterm(other, party, ctx), BiTerm::pub_const("true")),
};
// line 3337:
_ => {} // silently drops For, While, Loop, Match, Return, Recv, Deliver
// line 3421-3423:
"senc" | "encrypt" if lowered.len() >= 2 => BiTerm::senc(lowered[0].clone(), lowered[1].clone()),
// line 3454:
_ => BiTerm::pub_const("opaque"), // silently collapses List, HexBytes, Unary, Field, Index, IfExpr
```
- **Observed vs Expected & Ground Truth:** By Dolev–Yao observational equivalence, any two processes whose observable outputs differ on public constants (`[1, 2]` vs `[3, 4]`), leak a key+ciphertext of distinct plaintexts (`(k, n, encrypt(k, n, ad, diff(m0, m1)))`), branch asymmetrically on `diff(0, 1) != 0`, or output `diff(k, i)` in a `for` loop are trivially distinguishable with advantage $1$. Instead, `oven attack --pillar equiv` returns `✓ EQUIVALENT` (`exit 0`) on all four!
  - Additionally `(read-only)`: `lower_oven_pair_to_biprocess` (`lines 2905-2913`) and `zip_bi_actions` (`lines 3026-3028`) clone the left-side `BiAction` (creating a symmetric `BiTerm::same`) whenever action counts differ, action variants differ, `IfElse` is zipped, or `Guard.negate` differs; tuple destructuring (`line 3214`) maps all elements at index $\ge 1$ to `snd(x)`.
- **Minimal Repros & Verbatim Outputs:**
  1. **Loop leak** (`equiv_loop_leak.oven`):
     ```oven
     level L1
     protocol LoopLeak:
       round 1:
         Alice:
           k <-$ Z_q
           for i in [0, 1]:
             output diff(k, i)
         Alice -> Bob: 0
     ```
     Command: `compiler/target/release/oven --format plain attack --pillar equiv equiv_loop_leak.oven`
     ```text
     == ProofOven Attack [TRACE EQUIVALENT [223ms]] ==
       ✓ `LoopLeak` — EQUIVALENT (nodes=3, depth=2, por_pruned=0, static_checks=2)
     EXIT=0
     ```
  2. **Opaque expression collapse** (`equiv_opaque_list.oven`):
     ```oven
     level L1
     protocol ListLeak:
       round 1:
         Alice:
           tag = diff([1, 2], [3, 4])
         Alice -> Bob: tag
     ```
     Output: `✓ ListLeak — EQUIVALENT (nodes=3, depth=2, por_pruned=0, static_checks=2)` (`EXIT=0`).
  3. **AEAD/4-arg `encrypt` truncation** (`equiv_aead_drop.oven`):
     ```oven
     level L1
     protocol AeadDrop:
       round 1:
         Alice:
           k <-$ Z_q
           n <-$ Z_q
           ct = encrypt(k, n, ad, diff(m0, m1))
         Alice -> Bob: (k, n, ct)
     ```
     Output: `✓ AeadDrop — EQUIVALENT (nodes=5, depth=4, por_pruned=0, static_checks=2)` (`EXIT=0`).
  4. **`if ... != ...` mishandling** (`equiv_if_ne.oven`):
     ```oven
     level L1
     protocol BranchNeLeak:
       round 1:
         Alice:
           if diff(0, 1) != 0:
             output secret_leak
           else:
             output 0
         Alice -> Bob: 0
     ```
     Output: `✓ BranchNeLeak — EQUIVALENT (nodes=1, depth=0, por_pruned=0, static_checks=1)` (`EXIT=0`).
- **Control:** `equiv_control_dist.oven` (`H(diff(m0, m1))`) and `equiv_if_eq.oven` (`if diff(0, 1) == 0:`) both report `✗ DISTINGUISHED` (`EXIT=5`).
- **Family Search:** Same silent-drop pattern appears in `symbolic_msr.rs:3912` (`Expr::HexBytes` collapsing distinct bytes to `hex_<len>`) and `proofoven-latex/src/cryptocode.rs:1053` (`_ => {}` dropping theorems).
- **Proposed General Fix:** Fail closed (`Err(Unsupported(...))` → `UNSUPPORTED`) on any unhandled `ProtoStmt`, `Stmt`, `Expr`, `If` condition operator, or mismatched arity/action in `lower_oven_to_biprocess` and `lower_oven_pair_to_biprocess`. Never emit `BiTerm::pub_const("opaque")`, drop extra call arguments, or clone one side onto the other.

---

### `DEEP-AUX-03` — `KEY_RECOVERY_REFUTED_NOTIONS` Omits `IND_EAV`, Letting Caesar Cipher Pass as `◌ PROOFED` (`CRITICAL`)

- **Class:** `SOUND-FP`, `MAPPING-WRONG`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:2496-2553`
```rust
const KEY_RECOVERY_REFUTED_NOTIONS: &[&str] = &[
    "IND_CPA", "SYM_IND_CPA", "IND_CCA", "IND_CCA2", "OW_CPA",
    "KEM_IND_CPA", "KEM_IND_CCA", "PRF", "PRP", "SPRP", "EUF_CMA", "SUF_CMA",
];
...
    let refuted = match w.attack_id.as_str() {
        "BRK-19" | "BRK-20" => KEY_RECOVERY_REFUTED_NOTIONS,
        "BRK-21" | "BRK-ECB" | "BRK-25" => CPA_DISTINGUISHER_REFUTED_NOTIONS,
        ...
    };
    Some(refuted.iter().any(|n| *n == key))
```
- **Observed vs Expected & Ground Truth:** A Caesar shift cipher over $\mathbb{Z}_{26}$ has keyspace $|K| = 26$ ($\log_2 26 \approx 4.7$ bits); a 1-query ciphertext-only/known-plaintext adversary recovers $k$ and breaks `IND_EAV` with advantage $1 - 1/26 > 0.96$ (Katz–Lindell §3.2). Yet because `IND_EAV` is missing from `KEY_RECOVERY_REFUTED_NOTIONS`, `explicit_notion_witness_refutes` returns `Some(false)`, demoting the verified `BRK-19` witness to `W_ATTACK_OUTSIDE_THREAT_MODEL` and awarding `◌ PROOFED` + `✓ MEETS TARGET` + `Provable: ∞ (IT) b` (`exit 0`).
- **Minimal Repro & Verbatim Output:**
```oven
level L1

module BrokenShiftCustomEav:
  game IND_EAV:
    b <-$ Bits(1)
    return b

  scheme ShiftCipher is SymEnc:
    fn keygen() -> Z_26:
      k <-$ Z_26
      return k
    fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + k) % 26 | c in pt ]
    fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + 26 - (k % 26)) % 26 | c in ct ]

  theorem shift_ind_eav
    threat passive adversary (PPT)
    claim: ShiftCipher is IND_EAV
    bound: 0
  proof:
    IND_EAV ~> IND_EAV by egg | loss: 0
```
Command: `compiler/target/release/oven --format plain bake --no-lean caesar_eav_proofed.oven`
```text
== ProofOven Bake [◌ PROOFED [269ms]] ==
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
shift_ind_eav  ✓ MEETS TARGET  ·  Regime: Perfect-IT  ·  Metric: br-fixed
  Provable: ∞ (IT) b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b
[W_ATTACK_OUTSIDE_THREAT_MODEL] (warning · ◌ PROOFED) Attack witness [BRK-19] on `encrypt` (goal=KeyRecovery, access=KnownPlaintext, queries=1) lies outside the stated threat model of [theorem `shift_ind_eav` (threat: passive adversary (PPT))] ...
EXIT=0
```
- **Control:** `compiler/target/release/oven --format plain bake --no-lean tests/phase11_wave5/claims/broken_shift_ind_cpa.oven` (`claim: ShiftCipher is IND_CPA`) returns `🔥 BURNT` (`BRK-19`, `EXIT=5`).
- **Family Search:** `explicit_notion_witness_refutes` also omits `BRK-22`, `BRK-23`, `BRK-24` from its match table and hardcodes string lists instead of deriving refutation from `(AttackGoal, AccessModel, queries)` and structured notion semantics.
- **Proposed General Fix:** Remove the hardcoded `*_REFUTED_NOTIONS` allowlists in `bake.rs` and derive refutation uniformly from the witness's `(goal, access_model, queries, observed_advantage)` and the notion's formal security definition (in particular, `KeyRecovery` under `CiphertextOnly`/`KnownPlaintext` and any 1-query distinguisher always refute `IND_EAV`, `IND_CPA`, `IND_CCA`, `PRP`, `SPRP`, `AEAD`).

---

### `DEEP-AUX-04` — Cross-Module Leaf-Name Collision in `claim_scopes_witness` Falsely Burns Unrelated Secure Scheme (`CRITICAL`)

- **Class:** `SOUND-FN`, `NAME-BASED`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:2383-2420`
```rust
fn scope_matches_ident(targets: &BTreeSet<String>, ident: &str) -> bool {
    if targets.contains(ident) {
        return true;
    }
    let leaf = ident.rsplit('.').next().unwrap_or(ident);
    targets.contains(leaf)
        || targets
            .iter()
            .any(|t| t.rsplit('.').next() == Some(leaf))
}
```
- **Observed vs Expected & Ground Truth:** A file containing two distinct schemes `LegacyMod.Cipher` (unclaimed Caesar cipher) and `SecureMod.Cipher` (AES-GCM with fresh 96-bit nonce) with `claim: SecureMod.Cipher is IND_CPA` must NOT burn `SecureMod.Cipher` using `LegacyMod.Cipher`'s `BRK-19` witness. Because `scope_matches_ident` strips module qualifiers and compares leaf `"Cipher" == "Cipher"`, `oven bake` returns `🔥 BURNT` (`exit 5`) citing `LegacyMod.Cipher.encrypt`.
- **Minimal Repro & Verbatim Output:**
```oven
level L1
import std.crypto.AES_GCM

module LegacyMod:
  scheme Cipher is SymEnc:
    fn keygen() -> Z_26:
      k <-$ Z_26
      return k
    fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + k) % 26 | c in pt ]
    fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + 26 - (k % 26)) % 26 | c in ct ]

module SecureMod:
  scheme Cipher is SymEnc:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    fn encrypt(k: Bits(128), m: Bits(128)):
      n <-$ Bits(96)
      return (n, AES_GCM.encrypt(k, n, "", m))
    fn decrypt(k: Bits(128), c):
      (n, ct_tag) = c
      (ct, tag) = ct_tag
      return AES_GCM.decrypt(k, n, "", ct, tag)

  game G0:
    r <-$ Bits(128)
    return r

  theorem secure_cipher_cpa
    threat chosen-plaintext adversary (PPT)
    claim: SecureMod.Cipher is IND_CPA
    bound: 0
  proof:
    G0 ~> G0 by egg | loss: 0
```
Command: `compiler/target/release/oven --format plain bake --no-lean cross_scheme_collision.oven`
```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT [496ms]] ==
Defect #1 · [BRK-19] KeyRecovery · target `encrypt` · ✓ VERIFIED (re-executed)
  Summary: ... Target scheme: `LegacyMod.Cipher`, kind SymEnc; dispatched via canonical qualified
           method `LegacyMod.Cipher.encrypt`.
EXIT=5
```
- **Control:** Renaming `LegacyMod.Cipher` → `LegacyMod.LegacyCipher` changes the verdict to `== ProofOven Bake [◌ PROOFED [313ms]] ==` (`EXIT=0`) with `W_UNCLAIMED_ATTACK_FOUND` for `LegacyMod.LegacyCipher`.
- **Family Search:** `witness_scheme_owner` (`bake.rs:2396-2409`) also parses human prose (`"Target scheme: `"`) rather than a structured `target_scheme: Option<String>` field on `AttackWitness`; `BRK-25` does not emit `"Target scheme: `"` at all.
- **Proposed General Fix:** Carry a structured canonical `qualified_target: String` (e.g. `LegacyMod.Cipher.encrypt`) on `AttackWitness` and compare fully resolved canonical module paths in `claim_scopes_witness` (only matching unqualified leaves when the claim itself was written unqualified inside that same module).

---

### `DEEP-AUX-05` — Identity Cipher (`return m`) & 128-bit Fixed-Key XOR Evade All Cryptanalysis Probes (`CRITICAL`)

- **Class:** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:5364, 5603, 5881, 5928, 5987, 6497, 6836`
```rust
// BRK-22 (line 5364):
if ct1 == pt1 && ct2 == pt2 { return Ok(None); }
// BRK-23 (line 5603, 5881, 5928):
if w == 0 || w > 64 { return None; } // excludes Bits(128)
if k_add != 0 && ... && c4 != pts[3] { ... }
if k_xor != 0 && ... && p(c4) != p(pts[3]) { ... }
// BRK-24 (line 6497):
if (0..26).all(|i| table[i] == i as u8) { continue; }
```
- **Observed vs Expected & Ground Truth:** An encryption scheme `encrypt(k, m) = m` (cleartext identity) has $\mathrm{Adv}^{\text{IND-CPA}} = 1$ in 1 query, and deterministic fixed-key XOR `encrypt(k, m) = m xor k` over `Bits(128)` leaks $k = m \oplus c$ in 1 known plaintext ($\mathrm{Adv} = 1$). Because every probe explicitly excludes `ct == pt` and caps scalar linear/XOR solving at 64 bits (while `BRK-ECB` only probes $\ge 32$-byte inputs), BOTH report `NO ATTACK FOUND WITHIN MODEL` in `oven attack`, and `ClearText is IND_CPA` gets `◌ PROOFED` + `Provable: ∞ (IT) b` (`exit 0`) in `oven bake`.
- **Minimal Repro & Verbatim Output:**
```oven
level L1
scheme ClearText is SymEnc:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m
  fn decrypt(k: Bits(128), ct: Bits(128)) -> Bits(128):
    return ct

game G0:
  r <-$ Bits(128)
  return r

theorem cleartext_cpa
  threat chosen-plaintext adversary (PPT)
  claim: ClearText is IND_CPA
  bound: 0
proof:
  G0 ~> G0 by egg | loss: 0
```
Command: `compiler/target/release/oven --format plain bake --no-lean identity_claim.oven`
```text
== ProofOven Bake [◌ PROOFED [251ms]] ==
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  [◌ PROOFED] cleartext_cpa  claimed=`0`  summed=`0`  (bound valid)
  Provable: ∞ (IT) b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: None (Information-Theoretic Perfect)
EXIT=0
```
Similarly, `fn enc_xor128(k: Bits(128), m: Bits(128)) -> Bits(128): return m xor k` under `oven attack` prints `Result  NO ATTACK FOUND WITHIN MODEL` (`EXIT=0`).
- **Control:** `fn toy_enc(k: Bits(8), m: Bits(8)) -> Bits(8): return (m xor k) ^ 0x5A` triggers `🔥 BURNT` (`BRK-22`, `EXIT=5`).
- **Family Search:** `probe_linear_vector_1arg` (`line 6208`) also only handles 1-arg functions (`cand.params.len() == 1`), not 2-arg `(k: Bits(128), m: Bits(128))` or `(k: Bytes, m: Bytes)` fixed-key XOR/identity schemes.
- **Proposed General Fix:** Add generic re-executed distinguishers for (1) determinism/repetition (`E(k, m) == E(k, m)` across two encryptions of the same message → breaks `IND-CPA` for `SymEnc`), (2) cleartext/identity leakage (`E(k, m) == m` → breaks even `IND-EAV`/`OW-CPA`), and (3) multi-byte/arbitrary-width `Bits(w)` XOR/affine key recovery (`c1 xor m1 == c2 xor m2`).

---

### `DEEP-AUX-06` — `oven cook --to rust --certify` Emits Tautological Self-Asserted Certs While Generated Rust Diverges Semantically from `oven roast` (`CRITICAL`)

- **Class:** `SELF-ASSERTED`, `TRANSLATION-UNSOUND`, `SOUND-FP`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/cook.rs:610-690, 1200-1300` and `compiler/crates/proofoven-cli/src/rust_codegen.rs:1576-1580`
```rust
// rust_codegen.rs:1576-1580:
BinOp::Add => format!("(({l}).wrapping_add({r}))"),
BinOp::Sub => format!("(({l}).wrapping_sub({r}))"),
BinOp::Mul => format!("(({l}).wrapping_mul({r}))"),
BinOp::Div => format!("(({l}) / ({r}))"),
BinOp::Mod => format!("(({l}).rem_euclid({r}))"),
```
```lean
// cook.rs:660-681 (generated .cert.lean):
  hops := [ .eggEquiv "OvenTypedIR" "SafeRustStageB" ["forbid_unsafe_code", "blake3_provenance_lock"] ]
theorem witness_safe_rust : witness.forbidUnsafeCode = true ∧ witness.zeroUnsafeTokens = true := by exact ⟨rfl, rfl⟩
theorem witness_digests_valid : witness.ovenSourceBlake3.length = 64 ∧ ... := by decide
```
- **Observed vs Expected & Ground Truth:**
  1. **Silent semantic divergence:** In `oven roast`, `Int` uses arbitrary-precision arithmetic (`10000000000 * 10000000000 = 100000000000000000000`) and Euclidean/floor division (`-7 / 2 = -4`, `-7 % 2 = 1`, satisfying `(-4)*2 + 1 = -7`). In `rust_codegen.rs`, `Int` compiles to `i64` with `wrapping_mul` (`10000000000i64.wrapping_mul(10000000000i64) == 7766279631452241920`) and truncating `/` (`-7i64 / 2i64 == -3`, violating `(-3)*2 + 1 = -5 != -7`).
  2. **Broken codegen on user `fn main()`:** Defining `fn main() -> Int:` emits TWO `fn main()` functions in the generated `.rs` file (does not even compile!).
  3. **Self-asserted "VERIFIED" certificate without running Lean 4:** Running `oven cook --to rust --certify` (without `--verify`) STILL prints `[✓ CERTIFIED]` and `Tier 0 Lean 4 translation cert: VERIFIED (forbid_unsafe=true)` even on the uncompilable duplicate-`main` Rust file, and the `.cert.lean` proves only `rfl`/`.length = 64` tautologies and a dummy `.eggEquiv "OvenTypedIR" "SafeRustStageB"` hop.
- **Minimal Repro & Verbatim Output:**
```oven
fn mul_big(a: Int, b: Int) -> Int:
  return a * b

fn div_neg(a: Int, b: Int) -> Int:
  return a / b

fn mod_neg(a: Int, b: Int) -> Int:
  return a % b

print(mul_big(10000000000, 10000000000))
print(div_neg(-7, 2))
print(mod_neg(-7, 2))
```
Commands:
1. `compiler/target/release/oven --format plain roast arith_pure.oven`
```text
Output
100000000000000000000
-4
1
```
2. `compiler/target/release/oven --format plain cook --to rust arith_pure.oven --out rust_pure`
```rust
fn mul_big(mut a: i64, mut b: i64) -> i64 { return ((a).wrapping_mul(b)); }
fn div_neg(mut a: i64, mut b: i64) -> i64 { return ((a) / (b)); }
fn mod_neg(mut a: i64, mut b: i64) -> i64 { return ((a).rem_euclid(b)); }
```
3. `compiler/target/release/oven --format plain cook --to rust --certify arith_diverge.oven --out rust_cert` (where `arith_diverge.oven` defines `fn main() -> Int:` and generates duplicate `fn main()`):
```text
== ProofOven Cook (Certified Rust) [✓ CERTIFIED] ==
Tier 0   Lean 4 translation cert: VERIFIED (forbid_unsafe=true)
```
- **Control:** Small positive `Int` inputs (e.g. `div_neg(7, 2) = 3`, `mul_big(3, 4) = 12`) match between `oven roast` and generated Rust.
- **Family Search:** `has_unsafe_rust_token` (`cook.rs:537-545`) only scans identifier tokens (can false-positive on comments/strings and proves nothing about semantics).
- **Proposed General Fix:** (1) Reject `Int` in `rust_codegen.rs` unless bounded/checked (`checked_add`/`checked_mul`/`div_euclid` or `BigInt`), and never emit a second `fn main()`. (2) Remove the fake `VERIFIED` / `✓ CERTIFIED` banner and dummy `ProofCertificateV1` hop from `emit_rust_codegen_cert_lean`; label unverified exports `PROVENANCE RECEIPT ONLY (UNVERIFIED)` until real translation validation (e.g. Aeneas/Lean refinement) succeeds.

---

### `DEEP-AUX-07` — Native `symbolic_msr.rs` Returns `MsrVerdict::Verified` After Silent Depth/Branching Cutoffs `(read-only)` (`CRITICAL`)

- **Class:** `SOUND-FP`, `UNCERTAINTY-HIDDEN`, `NAME-BASED`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs:2356-2445, 3880-3935`
```rust
// lines 2356-2358:
if depth >= budget.max_depth {
    continue;
}
...
// lines 2442-2445:
MsrVerdict::Verified {
    states_explored,
    max_depth_reached,
}
// lines 3880-3892:
fn is_secret_var_name(name: &str) -> bool {
    let lc = name.to_lowercase();
    lc.contains("k_sess") || lc.contains("session_key") || ...
}
// line 3912:
Expr::HexBytes(bs) => Term::pub_const(format!("hex_{}", bs.len())),
```
- **Observed vs Expected & Ground Truth `(read-only)`:** Although currently unwired (`S17-A-04`), if wired into CLI/WASM, `verify_msr_protocol` violates §2 Principle 1 (fail closed):
  1. When BFS reaches `depth >= budget.max_depth`, it silently prunes deeper states and returns **`MsrVerdict::Verified`** instead of `BudgetExhausted` / `Inconclusive`. The same silent truncation occurs when `find_rule_firings` hits `budget.max_branching_per_rule` or `close_intruder_knowledge` hits its internal cap.
  2. `is_secret_var_name` (`line 3880`) selects secrecy targets by variable spelling (`k_sess`, `secret`, `mk`, etc.), silently ignoring secrets named `sk`, `key`, `password`, or `token`.
  3. `BinOp::Mul` (`lines 3926-3930`) infers DH exponentiation from variable name substrings (`'R'`, `'B'`, `"pub"`), and `Expr::HexBytes` (`line 3912`) collapses distinct byte literals of equal length to `hex_<len>`.
  4. Equational theory (`rebuild_dh`, `lines 404-425`) does not reduce `inv(inv(x)) = x` or `inv(x * y)` and never equips the intruder with `inv(att_e)` or fresh nonces.
- **Proposed General Fix:** Track `truncated: bool` across depth, branching, and knowledge-closure caps and return `MsrVerdict::BudgetExhausted` whenever `truncated == true`. Replace name-based secret/DH heuristics with typed IR annotations and keep native MSR `EXPERIMENTAL` behind reference Tamarin/ProVerif adapters (§5.4).

---

### `DEEP-AUX-08` — `run_l1_falsifier` Defaults `AnalysisReport.verdict` to `OvenVerdict::Baked` Even Without Proofs or on `W_ATTACK_INCONCLUSIVE` (`HIGH`)

- **Class:** `SOUND-FP`, `UNCERTAINTY-HIDDEN`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/lib.rs:146`, `compiler/crates/proofoven-wasm/src/lib.rs:216-247, 348`
```rust
// proofoven-cryptanalysis/src/lib.rs:143-147:
    } else if ir.theorem_items.iter().any(|t| t.admit_count > 0) {
        OvenVerdict::ParBaked
    } else {
        OvenVerdict::Baked
    };
// proofoven-wasm/src/lib.rs:347-349 (attack):
    to_json(&AttackResponse {
        ok: true,
        verdict: format!("{:?}", analysis.verdict),
```
- **Observed vs Expected & Ground Truth:** Bounded falsification can NEVER establish `Baked` (verified proof). Yet `run_l1_falsifier` returns `OvenVerdict::Baked` whenever no `Burnt`/`BurntWeak`/`Underbaked` diagnostic fired—even on files with zero proofs, zero claims, or `W_ATTACK_INCONCLUSIVE`! This flows directly into `oven --format json attack` and `proofoven-wasm::attack` (`ok: true, verdict: "Baked"`). Furthermore, `proofoven-wasm::attack` ignores Stage 1 `compiled.diagnostics` errors, and `proofoven-wasm::roast` (`line 216`) silently swallows `run_tests` errors (`Err(_) => []`) and returns `ok: true` despite Stage 1 errors.
- **Minimal Repro & Verbatim Output:**
Command 1: `compiler/target/release/oven --format json attack no_proof.oven` (`fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128): return m`)
```text
ok: True  report.verdict: Baked  horizon: NO ATTACK FOUND WITHIN MODEL
```
Command 2: `compiler/target/release/oven --format json attack compiler/crates/proofoven-eval/stdlib/frontier_modes.oven`
```text
elapsed_ms: 1408.28887
verdict: Baked
DIAG: W_ATTACK_INCONCLUSIVE [complete_subtree_cover] attack probe inconclusive: step limit exceeded (200000 steps).
```
- **Control:** `oven --format json attack brk22_control.oven` reports `verdict: "Burnt"`.
- **Proposed General Fix:** Replace `OvenVerdict` inside `AnalysisReport` with an explicit attack-only status enum (`AttackFound`, `SuspectedStatic`, `Inconclusive`, `NoAttackWithinModel`), never `Baked`. Propagate Stage 1 errors and `Inconclusive` status in both CLI JSON and `proofoven-wasm::{attack, roast}`.

---

### `DEEP-AUX-09` — Standalone `BRK-22` / `BRK-23` Gate on `param_name_is_key` (Rename Bypass & Non-Crypto Helper FP) (`HIGH`)

- **Class:** `NAME-BASED`, `SOUND-FP`, `SOUND-FN`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:5070-5078, 5267-5269, 5812-5815`
```rust
fn param_name_is_key(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(low.as_str(), "k" | "key" | "sym_key" | "secret_key" | "mac_key" | "enc_key" | "auth_key" | "sk")
        || low.ends_with("_key") || low.ends_with("key")
}
// BRK-22 (line 5267) and BRK-23 (line 5813):
if cand.scheme.is_none() && !param_name_is_key(&cand.params[key_idx].name) {
    return Ok(None);
}
```
- **Observed vs Expected & Ground Truth:** (Distinct from `S17-A-08`, which affects `proofoven-prover/src/keyspace.rs`.) Security probes must be invariant under alpha-renaming (§7 O5). Renaming `k` → `material` on an 8-bit cipher completely bypasses both `BRK-22` and `BRK-23`. Conversely, naming a benign non-crypto arithmetic offset `k` triggers a `🔥 BURNT` `BRK-22` witness.
- **Minimal Repros & Verbatim Outputs:**
  1. **Bypass** (`brk22_rename.oven`):
     ```oven
     fn toy_enc(material: Bits(8), m: Bits(8)) -> Bits(8):
       return (m xor material) ^ 0x5A
     ```
     Command: `compiler/target/release/oven --format plain attack brk22_rename.oven`
     `Result  NO ATTACK FOUND WITHIN MODEL` (`EXIT=0`).
  2. **Control** (`brk22_control.oven`, identical with `k: Bits(8)`):
     `Verdict  🔥 BURNT`, `Defect #1 · [BRK-22] KeyRecovery · target toy_enc` (`EXIT=5`).
  3. **False positive on benign helper** (`helper_byte_fp.oven`):
     ```oven
     fn add_offset(x: Byte, k: Byte) -> Byte:
       return (x + k) % 256
     ```
     Command: `compiler/target/release/oven --format plain attack helper_byte_fp.oven`
     `Verdict  🔥 BURNT`, `Defect #1 · [BRK-22] KeyRecovery · target add_offset` (`EXIT=5`).
- **Family Search:** `is_bare_scalar_zmod_helper` (`proto_falsify.rs:5225`) also skips standalone `Z(q)` pairs `(Z(q), Z(q))` in `BRK-22`/`BRK-23`, and `cand.params.len() != 2` skips 3-parameter ciphers (e.g. `(k, nonce, m)`).
- **Proposed General Fix:** Drop `param_name_is_key` gating; infer key/message roles from `scheme` method contracts (or probe all finite-domain parameter slots for standalone targets), and gate burning on declared security claims rather than flagging arbitrary standalone arithmetic helpers.

---

### `DEEP-AUX-10` — `ConcurrentRosDetector` Bypassed by Dead/Unused `H(sid)` Call (`HIGH`)

- **Class:** `NAME-BASED`, `SOUND-FP`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:3297-3345`
```rust
let has_session_var = arg_refs.iter().any(|v| {
    let l = v.to_ascii_lowercase();
    l == "sid" || l.contains("session") || l.contains("domain") || l.contains("transcript")
        || l == "ctx" || l == "tag" || l == "nonce_set"
});
if has_session_var || (has_domain_str && args.len() >= 3) {
    return true;
}
```
- **Observed vs Expected & Ground Truth:** Concurrent blind Schnorr (`R = g^r`, `z = r + c*sk` with attacker-chosen `c`) is broken in polynomial time under $\ell \ge \log_2 q$ concurrent sessions (Benhamouda et al., EUROCRYPT 2021). Adding an unused statement `dummy = H(sid)` has zero cryptographic effect on `c` or `z`, yet completely suppresses `E_PROTO_CONCURRENT_ROS`.
- **Minimal Repro & Verbatim Output:**
```oven
level L1
@concurrent
protocol BlindSchnorrBypass
  threat malicious concurrent (PPT)
:
  parties: [Signer, User]
  round 1:
    Signer:
      r <-$ Z_q
      R = g ^ r
      dummy = H(sid)
    Signer -> User: R
  round 2:
    User:
      c <-$ Z_q
    User -> Signer: c
  round 3:
    Signer:
      z = r + c * sk
    Signer -> User: z
```
Command: `compiler/target/release/oven --format plain attack --pillar ros ros_bypass.oven`
```text
== ProofOven Attack [NO WITNESS [194ms]] ==
Result  NO ATTACK FOUND WITHIN MODEL
EXIT=0
```
- **Control:** Removing `dummy = H(sid)` (`ros_vuln.oven`) triggers `#1: [E_PROTO_CONCURRENT_ROS | error | concurrent_ros | protocol | static]` (`EXIT=5`).
- **Proposed General Fix:** Verify dataflow from the challenge `c` (used in `z = r + c * sk`) back to a non-malleable hash/transcript computation over `(session_id, pk, commitment, msg)` rather than scanning for any hash call with a magic variable name anywhere in the protocol; also downgrade non-re-executed static ROS findings from `error` to `warning` unless concretely verified.

---

### `DEEP-AUX-11` — `BRK-25` Two-Time Pad Probe Evaded by 3-Message Tuple Return (`HIGH`)

- **Class:** `SOUND-FP`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:6809-6815`
```rust
fn extract_output_pair(out: &Value) -> Option<(Value, Value)> {
    match out {
        Value::Tuple(xs) | Value::List(xs) if xs.len() == 2 => {
            Some((xs[0].clone(), xs[1].clone()))
        }
        _ => None,
    }
}
```
- **Observed vs Expected & Ground Truth:** Reusing a one-time pad across 3 plaintexts (`c1 = m1 xor pad; c2 = m2 xor pad; c3 = m3 xor pad; return (c1, c2, c3)`) is strictly more broken than reusing it across 2 plaintexts (every pair satisfies `c_i xor c_j == m_i xor m_j`, $\mathrm{Adv} = 1$). Because `extract_output_pair` rejects any tuple/list with `len != 2`, `oven attack` reports `NO ATTACK FOUND WITHIN MODEL` (`exit 0`).
- **Minimal Repro & Verbatim Output:**
```oven
fn ttp_three(m1: Bits(128), m2: Bits(128), m3: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  c3 = m3 xor pad
  return (c1, c2, c3)
```
Command: `compiler/target/release/oven --format plain attack brk25_3tuple_bypass.oven`
```text
Result  NO ATTACK FOUND WITHIN MODEL
EXIT=0
```
- **Control:** 2-message `fn ttp_two(m1: Bits(128), m2: Bits(128)): ... return (c1, c2)` triggers `Defect #1 · [BRK-25] Distinguisher · target ttp_two · ✓ VERIFIED (re-executed)` (`EXIT=5`). (Note: `oven check` still catches `ttp_three` statically via `E_TYPE_NONCE_REUSE`.)
- **Proposed General Fix:** Extract all distinct pairwise ciphertext outputs `(xs[a], xs[b])` from tuples/lists of length $\ge 2$ (and maps/concatenated byte slices) when checking `BRK-25` XOR/additive mask reuse relations.

---

### `DEEP-AUX-12` — `oven verify-artifact` Awards `◐ SILVER / FUNCTIONAL` (`exit 0`) to Empty Files & Unclaimed Broken Ciphers (`HIGH`)

- **Class:** `SOUND-FP`, `UNCERTAINTY-HIDDEN`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/artifact.rs:254-265, 475-489, 953-990`
```rust
    if has_no_claims {
        ...
        analysis.witnesses.clear();
        analysis.verdict = OvenVerdict::NoClaims;
    }
    ...
    } else if is_gold {
        ("Gold / Certified".to_string(), true, 0)
    } else {
        ("Silver / Functional".to_string(), true, 0)
    };
```
- **Observed vs Expected & Ground Truth:** A conference artifact verification badge (`Silver / Functional` — `"ProofOven Functional · L1 Executable"`, `ok: true`, `exit 0`) should never be awarded to an empty comment-only file (`0` theorems, `0` tests, `0` claims) or a file containing an actively broken Caesar cipher whose `BRK-19` witness was cleared because no theorem claim was written. Additionally, `resolve_cert_mode` (`line 264`) defaults to `ArtifactCertMode::RustOnly`, allowing `★ GOLD / CERTIFIED` without invoking Lean 4 unless `--certify-both` or `--strict` is explicitly passed.
- **Minimal Repro & Verbatim Output:**
```oven
// Totally empty specification — no schemes, no theorems, no tests
```
Command: `compiler/target/release/oven --format plain verify-artifact empty_comment.oven`
```text
== ProofOven Conference Artifact Verification [◐ SILVER / FUNCTIONAL] ==
Summary  1 file(s) · 0 theorem(s) (0 certified, 0 failed) · 0 test(s) (0 passed, 0 failed) · 0 admit(s) · 0 witness(es)
Badge    ProofOven Functional · L1 Executable · BLAKE3:831857249934
  empty_comment.oven  [L1]  ○ NO CLAIMS  (theorems=0, certs=0/0, tests=0/0, admits=0, witnesses=0)
EXIT=0
```
Command 2 (`broken_caesar_noclaim.oven`):
```text
== ProofOven Conference Artifact Verification [◐ SILVER / FUNCTIONAL] ==
Badge    ProofOven Functional · L1 Executable · BLAKE3:44411778bfcb
  broken_caesar_noclaim.oven  [L1]  ○ NO CLAIMS  (theorems=0, certs=0/0, tests=0/0, admits=0, witnesses=0)
    · unclaimed cryptanalysis witness (non-burning, run `oven attack`): BRK-19 (encrypt)
EXIT=0
```
- **Control:** A file with an invalid parse or failing test receives `✗ FAILED` (`exit 1` / `exit 3`).
- **Proposed General Fix:** Require at least one verified executable test/claim for `Silver / Functional` (return `NoClaims / Unverified` on empty/no-claim files), never award `Silver` when unclaimed `reexecuted_verified` attack witnesses exist, and require live Lean 4 certification for `Gold / Certified`.

---

### `DEEP-AUX-13` — `oven resolve` Advertises `🔥 BURNT` / `◔ UNDERBAKED` Stdlib Modules as `"L3-certified"` & Recommends Non-Runtime-Backed `MLDSA` (`HIGH`)

- **Class:** `DRIFT`, `SOUND-FP`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-ir/src/resolve.rs:212-360, 745-755` and `compiler/crates/proofoven-cli/src/resolve.rs:479-485`
```rust
/// All Layer-1 primitives migrated to L3-certified Phase 8 self-hosted `.oven` stdlib modules.
pub static CERTIFIED_SELF_HOSTED_PRIMITIVES: &[SelfHostedCertifiedMeta] = &[
    ...
    SelfHostedCertifiedMeta {
        primitive: "FROST",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
```
- **Observed vs Expected & Ground Truth:** `oven resolve` recommends `FROST` with the explicit note `L3-certified self-hosted .oven stdlib: stdlib/frontier_advanced.oven (frontier_advanced_security)` (and similarly tags 40 primitives across `stdlib/*.oven`, including `Caesar`, `AES_ECB`, `TextbookRSA`, `AES_CTR`, `ElGamal`, `HMAC_SHA256`). Yet running `oven verify-artifact` across all 13 `compiler/crates/proofoven-eval/stdlib/*.oven` files shows **0/13 are L3-certified (`Baked`)**: `frontier_advanced.oven` is **`🔥 BURNT` (`✗ FAILED`)**, 8 files are `◔ UNDERBAKED`, and 4 are `◌ PROOFED` (V3 pending). Furthermore, `oven resolve` defaults `require_runtime_backed: false`, returning `MLDSA` (`metadata-only`, non-executable) as `#1` for `PQ_SAFE` signatures (`exit 0`).
- **Minimal Repro & Verbatim Output:**
```oven
level L1
stub ThresholdSig : ThresholdSig:
  properties: [THRESHOLD]

stub PqSig : Signature:
  threat: QPT
  properties: [EUF_CMA, PQ_SAFE]
```
Command 1: `compiler/target/release/oven --format plain resolve resolve_drift.oven`
```text
== ProofOven Pillar 6.6 Primitive Resolver [✓ RESOLVED] ==
Stub  ThresholdSig : ThresholdSig
  #1 FROST [ThresholdSig | runtime-backed | self-hosted L3: stdlib/frontier_advanced.oven | classical=126b, quantum=0b, tier=3]
      • L3-certified self-hosted .oven stdlib: stdlib/frontier_advanced.oven (frontier_advanced_security)
Stub  PqSig : Signature
  #1 MLDSA [Signature | metadata-only | classical=192b, quantum=164b, tier=2]
      • metadata-only (not yet runtime-backed in proofoven-eval)
EXIT=0
```
Command 2 (Ground Truth): `compiler/target/release/oven --format plain verify-artifact compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven`
```text
== ProofOven Conference Artifact Verification [✗ FAILED] ==
  frontier_advanced.oven  [L3]  🔥 BURNT  (theorems=1, certs=0/1, tests=0/0, admits=0, witnesses=0)
EXIT=3
```
- **Proposed General Fix:** Derive self-hosted certification status from verified V3 certificate artifacts (never a hardcoded static array in `resolve.rs`), strip `"L3-certified"` labels from uncertified/broken modules, and warn or require `--allow-metadata-only` when resolving non-runtime-backed primitives.

---

### `DEEP-AUX-14` — `oven cook --to latex` Silently Drops Theorems, `admit`s, Game Base Clauses, and Protocol Threat Models (`HIGH`)

- **Class:** `INCOMPLETE-SILENT`, `DRIFT`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-latex/src/cryptocode.rs:99-103, 878-977, 1022-1055` and `compiler/crates/proofoven-latex/src/lib.rs:84-99`
```rust
// cryptocode.rs:1022-1055:
fn render_decls_cryptocode(decls: &[Spanned<TopDecl>], level: Level, blocks: &mut Vec<String>) {
    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { name, params, body, .. } => ... // drops threat, assuming, requires, realizes
            TopDecl::Game { name, params, patches, body, .. } => ... // drops `base`!
            ...
            _ => {} // silently drops Theorem, Lemma, Reduction, Simulator, Assumption!
        }
    }
}
// cryptocode.rs:99-103:
if rest.starts_with("~=") { out.push_str(r"\approx_c"); i += 2; continue; } // corrupts ~= _s -> \approx_c_s
```
- **Observed vs Expected & Ground Truth:**
  1. `TopDecl::Theorem`, `TopDecl::Lemma`, `TopDecl::Reduction`, `TopDecl::Simulator`, and `TopDecl::Assumption` are silently dropped from `.tex` output. In default non-strict mode, a file with `by admit("missing reduction")` exports with `exit 0` and ZERO `\PODraft` or unproved warning!
  2. `game H1 = G0 with: replace c with r` silently drops `base` (`G0`) from `H1` and misrenders `replace c with r` as `\pcbox{c \mapsto \mathsf{with}} \\ \pcbox{r}`!
  3. `protocol` exports silently drop `threat`, `assuming`, `requires`, and `realizes`.
  4. `(read-only)` `ascii_to_latex_text` matches `"~="` before `"~=_s"` / `"~=_c"`, turning statistical indistinguishability `~=_s` into invalid `\approx_c_s`.
- **Minimal Repro & Verbatim Output:**
```oven
level L2
game G0:
  k <-$ Bits(128)
  c = m xor k
  return c

game H1 = G0 with:
  replace c with r

theorem t_admit
  threat malicious active (PPT)
  claim: G0 ~=_s H1
  bound: 0
proof:
  G0 ~> H1 by admit("missing reduction")
```
Command: `compiler/target/release/oven --format plain cook --to latex latex_patch.oven`
```latex
\procedure[linenumbering]{
  $\mathsf{H1}$
}{
  \pcbox{c \mapsto \mathsf{with}} \\
  \pcbox{r}
}
EXIT=0
```
(Notice `G0` is missing from `H1`, and `theorem t_admit` with its `admit` is completely absent!)
- **Control:** `oven cook --to latex --strict-camera-ready latex_patch.oven` rejects the unresolved `admit` (`EXIT=1`).
- **Proposed General Fix:** Render `Theorem`/`Lemma` statements (including `claim`, `bound`, `threat`, `assuming`, and explicit `\POAdmit{...}` markers on any `admit` hop, plus `\PODraft` whenever `admit_count > 0`), render `base` in `render_game_cryptocode` (`$\mathsf{H1}$ (from $\mathsf{G0}$)`), fix `GamePatch::Replace` rendering, include protocol `threat`/`assuming` headers, and match `~=_s` / `~=_c` / `===` before `~=` in `ascii_to_latex_text`.

---

### `DEEP-AUX-15` — `oven mutate --suite soundness` Inflates 100% Kill Rate Using Private Name-Based Checks & Counting `✓ BAKED` as `KILLED` (`HIGH`)

- **Class:** `NAME-BASED`, `HARDCODED`, `SOUND-FP`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/mutate.rs:64-156, 206-218, 287-293`
```rust
// mutate.rs:64-156: private checks ONLY in mutate.rs (not in oven bake!):
if let Some(msg) = check_fs_missing_commitment(&ast) {
    codes.push("W_HEURISTIC_FINDING".to_string());
}
if let Some(msg) = check_constant_reused_nonce(&ast) {
    codes.push("W_HEURISTIC_FINDING".to_string());
}
// mutate.rs:287-293: kills solely by diagnostic code presence, ignoring Baked verdict!
let matched_code = spec.expected_codes.iter().find(|ec| codes.iter().any(|c| c == **ec));
let killed = matched_code.is_some();
```
- **Observed vs Expected & Ground Truth:** `oven mutate --suite soundness` (also executed by `oven verify-artifact --strict`) claims `✓ 22/22 (100.0%)` killed, yet:
  1. `MUT-ZKP-DROP` and `MUT-REPLAY-GUARD` are marked **`KILLED`** even though their observed verdict is **`✓ BAKED`** (merely emitting a warning code!).
  2. `MUT-FS-OMIT` and `MUT-NONCE-REUSE` are killed via two private, hardcoded name-based AST checks (`check_fs_missing_commitment` matching `"c"|"chal"|"challenge"` & `"R"|"A"|"comm"`, and `check_constant_reused_nonce` matching `"k"|"r"|"nonce"|"iv"`) that do not exist in `oven bake`!
  3. `MUT-PSI-QUARTER` is killed by the hardcoded name-based `RED-PSI-QUARTER` backdoor (`DEEP-AUX-01`).
- **Minimal Repro & Verbatim Output:**
Command: `compiler/target/release/oven --format plain mutate --suite soundness`
```text
== ProofOven Soundness Mutant Kill Matrix [✓ 22/22 (100.0%)] ==
 MUT-ZKP-DROP     PSI-CA      W_MISSING_ZKP_VFY    ✓ BAKED    KILLED
 MUT-PSI-QUARTER  PSI-CA      E_REDUCTION_FALSIFIED 🔥 BURNT   KILLED
 MUT-REPLAY-GUARD PSI-CA      W_HEURISTIC_FINDING  ✓ BAKED    KILLED
EXIT=0
```
- **Proposed General Fix:** Delete `check_fs_missing_commitment` and `check_constant_reused_nonce` from `mutate.rs`, run the exact real `oven bake` pipeline on each mutant, and require a mutant to be rejected (verdict $\notin \{\text{Baked}, \text{Proofed}\}$), never `✓ BAKED`, to count as `KILLED`.

---

### `DEEP-AUX-16` — False Positives (`SOUND-FN`) in `NONCE-REUSE` (Long-Term Key Loop) and `trace_equiv` (Identical `IfElse` Branches) (`MED`)

- **Class:** `SOUND-FN`
- **Severity:** `MED`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:1945-1980` and `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:2150-2175`
- **Observed vs Expected & Ground Truth:**
  - **(a) `NONCE-REUSE` loop-hoist false positive:** Encrypting multiple messages under ONE long-term AES-GCM key `k <-$ Bits(128)` with a FRESH random nonce `n <-$ Bits(96)` per loop iteration is textbook IND-CPA/AEAD usage. Yet `detect_nonce_reuse_in_fn` flags ANY sampled variable defined outside a loop and used inside it as `[NONCE-REUSE]` (`AttackGoal::KeyRecovery`), advising `"Sample fresh ephemeral randomness inside each iteration of the loop"`.
  - **(b) `trace_equiv` lockstep `IfElse` false positive:** Two processes `if diff(0, 1) == 0: output 42 else: output 42` emit the exact same observable trace (`out(pub, 42)`), so they are observationally and trace equivalent. `trace_equiv.rs:2155` checks lockstep branch-condition equality (diff-equivalence) and falsely reports `✗ DISTINGUISHED` (`exit 5`) while labeling the output `"Observational / Trace Equivalence"`.
- **Minimal Repros & Verbatim Outputs:**
  - **(a)** (`longterm_key_loop.oven`):
    ```oven
    import std.crypto.AES_GCM
    fn encrypt_many(msgs):
      k <-$ Bits(128)
      out = []
      for m in msgs:
        n <-$ Bits(96)
        c = AES_GCM.encrypt(k, n, "", m)
        out = append(out, (n, c))
      return out
    ```
    Command: `compiler/target/release/oven --format plain attack longterm_key_loop.oven`
    ```text
    #1: [W_HEURISTIC_FINDING | warning | protocol_falsifier | protocol | static] target=`encrypt_many` — [NONCE-REUSE] Sampled value `k` in function `encrypt_many` is defined outside the loop (line 3) and reused across loop iterations without resampling.
    ```
  - **(b)** (`equiv_same_branches_fn.oven`):
    ```oven
    level L1
    protocol ObsEquivBranches:
      round 1:
        Alice:
          if diff(0, 1) == 0:
            output 42
          else:
            output 42
        Alice -> Bob: 0
    ```
    Command: `compiler/target/release/oven --format plain attack --pillar equiv equiv_same_branches_fn.oven`
    ```text
    ✗ `ObsEquivBranches` — DISTINGUISHED (reexecuted_verified=true, nodes=1)
      Branch  : thread `Alice` IfElse condition was `true` on Left vs `false` on Right (L=true, R=false)
    EXIT=5
    ```
- **Control:** For (a), `brk25_aesgcm_ok.oven` (straight-line two-call `AES_GCM.encrypt` with one `k` and fresh `n1`, `n2`) has zero warnings. For (b), `equiv_alpha_fn.oven` (`diff(k, k)`) reports `✓ EQUIVALENT` (`EXIT=0`).
- **Proposed General Fix:** For (a), use `proofoven_ir::flow::ParamPolicy` (same sink-based policy as `freshness.rs`) so `ReusableKey` parameters (such as `AES_GCM` key slot) are not flagged as `NONCE-REUSE`. For (b), either label the engine honestly as `Diff-Equivalence (stronger than trace equivalence)` or explore asynchronous branch continuations when checking observational equivalence.

---

### Root Cause Pinpointing for Known Open Issue `KI-02` (`gate6_performance_budgets`, `2979.48 ms > 1000 ms`)

Per-file profiling of `compiler/target/release/oven --format json verify-artifact` across all 13 `compiler/crates/proofoven-eval/stdlib/*.oven` files isolates **two specific files** accounting for ~2.5–2.6 s of the 2.98 s total:
1. **`compiler/crates/proofoven-eval/stdlib/frontier_modes.oven`** (`882–1272 ms` in `verify-artifact` / `1408 ms` in `attack`): The L1 cipher probe calls `complete_subtree_cover` (a `BroadcastEnc` tree-traversal helper) with random probe integers until it exhausts `CA_EVAL_MAX_STEPS = 200_000`, emitting `W_ATTACK_INCONCLUSIVE [complete_subtree_cover] attack probe inconclusive: step limit exceeded (200000 steps)`.
2. **`compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven`** (`1036–1760 ms` in `verify-artifact`: `525 ms` in `attack` + `510–1200 ms` in Stage 3): Stage 3 hits `KI-01` (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`) after saturating two large e-graphs (`Red_FROST_Forking`: 1,353 nodes / 18 iters; `Red_BSW07_Pairing`: 1,959 nodes / 19 iters), plus `attack` probes 81 functions including `ggm_path_bit` (`W_ATTACK_INCONCLUSIVE`).

The remaining 11 stdlib files take `143–370 ms` each (`check` + `attack` + `prove`). Fixing `KI-01` and skipping non-encryption tree helpers (or enforcing a tighter discovery step cap before running full cipher probes) will bring the full stdlib directory well under `1000 ms`.

---

## 3. Randomized Probe, Detector & CLI Matrix

| Engine / Detector / Subcommand | Tested Cases | Bypasses / False Positives Found | Defenses That Held Up |
|---|---|---|---|
| `BRK-19` (Caesar shift) | `broken_shift_ind_cpa.oven`, `caesar_eav_proofed.oven`, `cross_scheme_collision.oven`, `scary_aes.oven` | Bypassed via `IND_EAV` claim gate (`DEEP-AUX-03`); cross-module leaf collision (`DEEP-AUX-04`) | No FP on scary-named `caesar_ecb_encrypt` (AES-GCM); catches `ShiftCipher is IND_CPA` |
| `BRK-21` / `BRK-21-CCA` (Feistel) | `tests/phase01/algorithms/feistel.oven` | — | 4-round Feistel properly returns `NO ATTACK FOUND WITHIN MODEL` (zero FP) |
| `BRK-22` (Bounded brute force) | `brk22_control.oven`, `brk22_rename.oven`, `caesar_mod251.oven`, `helper_byte_fp.oven` | Bypassed by renaming `k` → `material` (`DEEP-AUX-09`); FP on benign `add_offset(x: Byte, k: Byte)` (`DEEP-AUX-09`); skips `ct == pt` (`DEEP-AUX-05`) | Caught `mod 251` Caesar (`shift251`, `Z_251[*]`) via generic brute force |
| `BRK-23` (Linear/affine/XOR) | `xor128_fixed.oven`, `identity_cipher.oven`, `brk22_rename.oven` | Bypassed by `Bits(128)` (`w > 64`), identity `ct == pt` (`DEEP-AUX-05`), and param rename (`DEEP-AUX-09`) | No FP on `shift_index(idx: Int, k: Int)` |
| `BRK-24` (Substitution) | Code audit + identity check | Skips identity permutation (`DEEP-AUX-05`) | Uses randomized rotated/repeated & fresh probes |
| `BRK-25` (Key/mask reuse, Spec 18) | `brk25_aesgcm_ok.oven`, `brk25_control_2tuple.oven`, `brk25_3tuple_bypass.oven`, `brk25_helper_bypass.oven` | Evaded in `oven attack` by 3-tuple return `(c1, c2, c3)` (`DEEP-AUX-11`) | Zero FP on straight-line AES-GCM with 1 key + 2 fresh nonces; caught helper-wrapped pad reuse `ttp_via_helper` |
| `NONCE-REUSE` (Static AST) | `longterm_key_loop.oven` | FP on long-term `AES_GCM` key sampled before `for` loop with fresh per-iteration nonce (`DEEP-AUX-16a`) | Emits warning (`W_HEURISTIC_FINDING`) rather than burning verdict |
| `ConcurrentRosDetector` (`--pillar ros`) | `ros_vuln.oven`, `ros_bypass.oven` | Bypassed by dead `dummy = H(sid)` (`DEEP-AUX-10`) | Caught concurrent 3-move blind Schnorr control (`ros_vuln.oven`) |
| `reduction_falsify.rs` (`RED-PSI-QUARTER`) | `prop_a2_clean.oven`, `clean_control.oven` | Name-based hardcoded `1/4` witness burns clean `G0 ~= G1` (`DEEP-AUX-01`) | Clean theorem name `my_clean_bound` passes |
| `trace_equiv.rs` (`--pillar equiv`) | `equiv_loop_leak.oven`, `equiv_opaque_list.oven`, `equiv_aead_drop.oven`, `equiv_if_ne.oven`, `equiv_same_branches_fn.oven`, `equiv_control_dist.oven`, `equiv_if_eq.oven`, `equiv_alpha_fn.oven`, `equiv_dh_inv.oven` | 4 confirmed `SOUND-FP` bypasses (`DEEP-AUX-02`) + 1 `SOUND-FN` (`DEEP-AUX-16b`) + pair-zipping bugs `(read-only)` | Caught `H(diff(m0, m1))`, `if diff(0, 1) == 0`, multi-layer `senc`, and accepted DH commutativity `diff(ga^b, gb^a)` & `diff(k, k)` |
| `symbolic_msr.rs` | Code audit `(read-only)` | Silent `Verified` on depth/branching cutoff, name-based secrets/DH, hex collision (`DEEP-AUX-07`) | — (unwired, `S17-A-04`) |
| `oven cook --to rust` / `--certify` | `arith_pure.oven`, `arith_diverge.oven` | `i64` wrapping overflow & truncating `/` divergence from `roast`, duplicate `fn main()`, self-asserted `VERIFIED` Lean cert without running Lean (`DEEP-AUX-06`) | Small positive integer arithmetic matches `oven roast` |
| `oven cook --to latex` | `latex_audit2.oven`, `latex_patch.oven` | Drops theorems/`admit`s/base games/threat headers; corrupts `~=_s` in `ascii_to_latex_text` (`DEEP-AUX-14`) | `--strict-camera-ready` rejects unresolved `admit`s (`exit 1`) |
| `oven resolve` | `resolve_audit.oven`, `resolve_drift.oven` | Labels `🔥 BURNT`/`◔ UNDERBAKED` stdlib files as `"L3-certified"`, recommends non-runtime-backed `MLDSA` (`DEEP-AUX-13`) | Rejects unknown constraints (`E_RESOLVE_NO_MATCH`) with exact MUS |
| `oven verify-artifact` | `empty_comment.oven`, `broken_caesar_noclaim.oven`, all 13 `stdlib/*.oven` | Awards `Silver` (`exit 0`) to empty files & unclaimed broken ciphers; defaults to `RustOnly` (`DEEP-AUX-12`); `KI-02` root cause isolated | Properly fails on parse errors and `frontier_advanced.oven` (`exit 3`) |
| `oven mutate --suite soundness` | `oven mutate --suite soundness` | Private name-based AST checks + counts `✓ BAKED` as `KILLED` (`DEEP-AUX-15`) | Runs cleanly and deterministically |
| `oven sweep` | `sweep_test.oven` (`runs=0`, `runs=3`, div-by-zero) | — | Properly fails closed (`exit 1`) on runtime error even at `--runs 0` |
| `proofoven-wasm` (`lib.rs`) | Code audit `(read-only)` + CLI JSON parity | `attack()` returns `verdict: "Baked"`, `ok: true` with no proofs or `W_ATTACK_INCONCLUSIVE` (`DEEP-AUX-08`); `roast()` swallows `run_tests` errors | `verify_cert` maintains byte-identical parity with `proofoven-certcheck` |
