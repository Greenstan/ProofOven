# Deep-Dive Exploration #4: Solvers (`SAT`/`LRAT`/`SMT`/`QF_FF`/`AC4`/`MILP`) & Zero-Knowledge Verification

- **Scope:** `compiler/crates/proofoven-solver/`, `compiler/crates/proofoven-certcheck/src/{lrat,hop,hop_v2}.rs`, `compiler/crates/proofoven-cryptanalysis/src/{zk_detectors,symmetric_trails}.rs`, `compiler/crates/proofoven-cli/src/bake.rs` (`ac4_audit`, `--pillar zk`, `--pillar ros`, `--certify-lrat`, `oven bake` on `zk_tx`), and `lean/ProofOven/Kernel/HopProofV2.lean`.
- **Binary tested:** `compiler/target/release/oven` (`oven 0.5.1`, `--format plain`), cross-checked with Python 3 independent ground truth.
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01`..`S17-A-12`, Spec 14/15/16 open items). All 15 findings below are newly identified or materially broader than logged.

---

## 1. Summary Table of New Findings (`DEEP-SLV-01` .. `DEEP-SLV-15`)

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `DEEP-SLV-01` | `SOUND-FP`, `SELF-ASSERTED` | **CRITICAL** | `LratUnsat` (V1) & `LratUnsatV2` (V2, Rust + live Lean 4 `--both`) ignore `from_game`/`to_game` and accept `[[1],[-1]]` as a **zero-loss** proof of `Bits(1) ~= Bits(128)`. | **Confirmed (Rust + Lean 4)** |
| `DEEP-SLV-02` | `SOUND-FP`, `HARDCODED` | **CRITICAL** | `run_ac4_zk_audit` tests only ONE hardcoded public point (`pub_i = i + 3`) and certifies `✓ uniquely_determined`, missing `IsZero` (`x=0`), `(x^2-25)*y==0`, and Circom `FieldToBits` mod 13 (`x∈{0,1,2}`). | **Confirmed** |
| `DEEP-SLV-03` | `SOUND-FN`, `HARDCODED` | **CRITICAL** | Hardcoded `pub_0 = 3` falsely certifies valid satisfiable circuits as `OVER-CONSTRAINED UNSAT` (`rc=5`): `3` is a QNR mod `65537` (`w^2 == x`), non-cube mod `7` (`w^3 == a`), and fails `x*(x-1)==0`. | **Confirmed** |
| `DEEP-SLV-04` | `SOUND-FP`, `TRANSLATION-UNSOUND` | **CRITICAL** | Tier 3 `verify_boolean_gadget_uniqueness` bit-blasts wide boolean sums mod `2^16 = 65536` instead of `F_65537`, issuing a **false `UniqueLratCertified`** (`rc=0`, `NO WITNESS`) on an under-constrained 1-bit circuit. | **Confirmed** |
| `DEEP-SLV-05` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | `oven bake` registers `zk_tx` as a security claim but never runs `UnderConstrainedCircuitDetector` or `AC4`, awarding `◌ PROOFED` (`rc=0`) even to `require: 1 == 0` with 2 unconstrained witnesses. | **Confirmed** |
| `DEEP-SLV-06` | `SOUND-FN`, `INCOMPLETE-SILENT` | **CRITICAL** | Unsound Nelson-Oppen conflict splitting in `solve_uflia` drops disjuncts of multi-equality EUF conflicts, returning **false `UfliaResult::Unsat`** on trivially satisfiable `QF_UFLIA` formulas. | `(read-only)` |
| `DEEP-SLV-07` | `ROBUSTNESS`, `INCOMPLETE-SILENT` | **CRITICAL** | No primality check in `run_ac4_zk_audit` or `qf_ff.rs`: composite modulus `state: { prime = 15 }` crashes `oven` with a live panic (`rc=101`: `lc_f invertible mod prime`). | **Confirmed (Crash)** |
| `DEEP-SLV-08` | `TYPE-ERASURE`, `HARDCODED` | **CRITICAL** | `run_ac4_zk_audit` silently ignores 254-bit BN254/BLS12-381 `BigInt` primes, `@prime(p)`, `Field(p)`, and `prime = 2` (`GF(2)`), silently auditing in `F_65537` and producing wrong verdicts. | **Confirmed** |
| `DEEP-SLV-09` | `HARDCODED`, `SELF-ASSERTED` | **CRITICAL** | All 4 symmetric LRAT "certificates" are hardcoded 6–8 clause tautologies with zero cipher semantics; `--certify-lrat` prints `[LRAT CERTIFIED]` ("4-round AES >= 25 S-boxes") for a broken 1-round toy cipher using `AES_SBOX`. | **Confirmed** |
| `DEEP-SLV-10` | `NAME-BASED`, `SOUND-FP` | **HIGH** | Pervasive name heuristics in `zk_detectors.rs`/`bake.rs`: renaming `priv_*`→`aux_*` or `amount`→`qty`, adding vacuous `w >= 0` or dummy `fn range_check -> true` silences ZK errors; non-circuit `fn zk_*` false-fires. | **Confirmed** |
| `DEEP-SLV-11` | `NAME-BASED`, `SOUND-FP`, `SOUND-FN` | **HIGH** | `ConcurrentRosDetector` is silenced (`rc=5`→`0`) by a dead unused `unused = H("tag", g, pk)` and false-fires (`rc=5`) on a safe 1-round non-interactive Fiat-Shamir protocol with renamed oracle `MyOracle`. | **Confirmed** |
| `DEEP-SLV-12` | `SOUND-FP`, `SOUND-FN`, `INCOMPLETE-SILENT` | **HIGH** | Tautology `salt == salt` bypasses `zk_detectors` with opaque hashes; `and`-joined constraints or `Pow > 8` silently disable `AC4` (`rc=5`→`0`); local var reassignment in `@circuit fn` causes false `AC4` UNSAT (`rc=5`). | **Confirmed** |
| `DEEP-SLV-13` | `UNCERTAINTY-HIDDEN`, `FAIL-OPEN` | **HIGH** | When `AC4` hits its Gröbner/degree budget (`Ac4Result::Unknown`), `oven attack --pillar zk` prints `[NO WITNESS]` / `NO ATTACK FOUND WITHIN MODEL` and exits `0`. | **Confirmed** |
| `DEEP-SLV-14` | `MAPPING-WRONG`, `FAIL-OPEN` | **HIGH** | `solve_milp_highs` maps `UnboundedOrInfeasible` → `Unbounded`, keeps default `mip_rel_gap = 1e-4` without post-check; `solve_milp_fallback` silently clamps unbounded vars to `[-1e6, 1e6]` and returns `Optimal`. | `(read-only)` |
| `DEEP-SLV-15` | `ROBUSTNESS`, `DRIFT` | **MED** | `CdclSolver` silently strips literal `0` (emitting unverifiable LRAT proofs) and fails to guard `i32::MIN`; `proofoven-certcheck::lrat::scan_clause` rejects duplicate literals in hint clauses, diverging from `proofoven-solver::verify_lrat`. | `(read-only)` |

---

## 2. Detailed Findings (§6 Rubric)

---

### `DEEP-SLV-01` — Forged V1 & V2 `LratUnsat` / `LratUnsatV2` certificates prove `Bits(1) ~= Bits(128)` with zero loss (Rust + live Lean 4 Parity)
- **Class:** `SOUND-FP`, `SELF-ASSERTED` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-certcheck/src/hop.rs:698-703`
  - `compiler/crates/proofoven-certcheck/src/hop_v2.rs:1588-1594`
  - `lean/ProofOven/Kernel/HopProofV2.lean:544-545`
  - `lean/ProofOven/Kernel/HopProof.lean:494, 516`
  ```rust
  // compiler/crates/proofoven-certcheck/src/hop_v2.rs:1588-1594
  HopEvidenceV2::LratUnsatV2 { cnf, steps } => {
      check_lrat_with_limits(cnf, steps, limits.max_lrat_clauses).map_err(|err| {
          RejectReason::LratInvalid {
              detail: err.to_string(),
          }
      })
  }
  ```
  ```lean
  -- lean/ProofOven/Kernel/HopProofV2.lean:544-545
  | .lratUnsatV2 cnf steps =>
      cnfNoZeroLit cnf && Lrat.checkLrat cnf steps
  ```
- **Observed vs. Expected:** Neither the Rust checker nor the Lean 4 kernel checks any semantic relationship between the LRAT `cnf` and the hop's `from_game`, `to_game`, or `loss`. Replacing `hops[0].evidence` in `specs/16-soundness-remediation/fixtures/pc03_forged_v2.json` (`Real = sample a: Bits(1); return a` vs `Ideal = sample x: Bits(128); return x`, `loss = 0`, `claimed_bound = 0`) with `{"kind":"lrat_unsat_v2","cnf":[[1],[-1]],"steps":[{"kind":"add","cid":3,"lits":[],"hints":[1,2]}]}` (and updating `proof_pure_digest`) is accepted by **both Rust and live Lean 4** as `✓ PARITY ACCEPTED` with **zero loss**. The exact same forgery succeeds on V1 (`HopEvidence::LratUnsat`) starting from `specs/16-soundness-remediation/fixtures/pc04_forged_v1_trivial_hop.json`.
  - **Independent ground truth:** Over `Bits(1)` vs `Bits(128)`, the statistical distance is $\ge 1 - 2^{-127} > 0$, never $0$; an arbitrary unrelated UNSAT CNF `[[1], [-1]]` proves nothing about `from_game` and `to_game`.
  - **Relation to `S17-A-02`:** Strictly broader — `S17-A-02` logged `TreeForkingV2`/`QromO2hV2`/`IndiffV2`/`AgmV2` (V2 only, non-zero loss); `LratUnsat` / `LratUnsatV2` works on **both V1 and V2** and certifies **exact zero loss (`0/1`)**.
- **Repro (exact commands & real output):**
  - Forged V2 hop snippet (patched into `specs/16-soundness-remediation/fixtures/pc03_forged_v2.json` with `proof_pure_digest = "367ab468895e94892b8f1734f70ad24fcc152becca21d7d6796ce7259100eb2a"`):
    ```json
    "evidence": {
      "kind": "lrat_unsat_v2",
      "cnf": [[1], [-1]],
      "steps": [{"kind": "add", "cid": 3, "lits": [], "hints": [1, 2]}]
    }
    ```
  - Command (V2 dual Rust + Lean 4): `compiler/target/release/oven --format plain verify-cert --both <forged_v2_lrat.json>`
  - Output (`rc=0`):
    ```
    == ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
    Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
    Latency  proofoven-certcheck V2: 8 µs  ·  live Lean 4: 3994 ms
      cert[0] rust_ok=true lean_ok=true agreed=true blake3=58f98635c00524f7
    ```
  - Command (V1 Rust): `compiler/target/release/oven --format plain verify-cert <forged_v1_lrat.json>` (patched from `pc04_forged_v1_trivial_hop.json` with `proof_pure_digest = "46caceadf4dda91596db7e0cc4be06c643f5d56f15e5aed9f4623f6092703c9d"`):
  - Output (`rc=0`):
    ```
    == ProofOven Verify-Cert (Rust-Checked: proofoven-certcheck) [✓ ACCEPTED] ==
    Verdict  ✓ ACCEPTED (Rust-Checked) (137 µs, 1 cert(s))
      cert[0] accepted (1 hop(s), 0 LRAT proof(s))
    ```
  - Control: unpatched `specs/16-soundness-remediation/fixtures/pc03_forged_v2.json` is rejected (`rc=3`).
- **Family search:** `HopEvidence::LratUnsat` (`hop.rs:698`), `HopEvidenceV2::LratUnsatV2` (`hop_v2.rs:1588`), `HopProof.lean:494, 516`, `HopProofV2.lean:544-545`, plus the 5 unbound V2 rules in `S17-A-02`.
- **Proposed general fix:** Fail closed on `LratUnsat` and `LratUnsatV2` in both Rust and Lean 4 whenever the CNF is not derived inside the kernel by a verified bit-blasting/encoding of `(from_game, to_game)` (e.g. only allow LRAT proofs for explicitly kernel-constructed propositional VCs).

---

### `DEEP-SLV-02` — `run_ac4_zk_audit` evaluates only one hardcoded public point (`pub_i = i + 3`), certifying under-constrained ZK circuits as `✓ uniquely_determined`
- **Class:** `SOUND-FP`, `HARDCODED` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:6497-6527`
  ```rust
  let mut public_assign = BTreeMap::new();
  for (idx, pname) in pub_names.iter().enumerate() {
      public_assign.insert(pname.clone(), BigInt::from((idx as u64) + 3));
  }
  let ac4_res = solve_ac4_linear_first(
      &polys, &public_assign, &priv_names, &prime, SolverBudget::default(),
  );
  ```
- **Observed vs. Expected:** Witness uniqueness in ZK circuits requires universal quantification over **all** public inputs: $\forall x \in \mathbb{F}_p^k.\; |\{w : C(x, w) = 0\}| \le 1$ (AC4's `PS` vs `AS`, `coglio2023`/`yang2024`). Because `run_ac4_zk_audit` fixes the single point `pub_0 = 3, pub_1 = 4, ...` and reports `✓ uniquely_determined`, it fails to detect classic under-constrained circuits whose rank drops or aliasing occur at other public inputs:
  1. **Quadratic input-triggered rank drop:** `(x * x - 25) * y == 0` is unique at `x = 3` (`-16 * y == 0 ⇒ y = 0`), but at `x = 5` and `x = 65532 ≡ -5 (mod 65537)`, `y` is completely unconstrained (`65,537` valid witnesses). `UnderConstrainedCircuitDetector` Tier 2a also misses it because Tier 2a only parses linear public factors (`zk_detectors.rs:2335`).
  2. **Circom `IsZero` gadget:** `out == 1 - x * inv; x * out == 0` is unique at `x = 3` (`out = 0, inv = 21846`), but at `x = 0`, `out = 1` and `inv` is completely unconstrained (`65,537` valid witnesses).
  3. **Classic Circom `FieldToBits` missing `< p` range check (`coglio2023`):** 4-bit decomposition over `F_13` (`b0 + 2*b1 + 4*b2 + 8*b3 == x`, `bi*(bi-1) == 0`). Ground truth (Python): `x = 0` has 2 witnesses (`0, 13`), `x = 1` has 2 (`1, 14`), `x = 2` has 2 (`2, 15`), while `x = 3` has only 1 (`3`, since `3 + 13 = 16 > 15`). Because `AC4` tests only `x = 3` and Tier 3 skips `p < 65537`, both report **clean**!
- **Repro (3 minimal `.oven` files, exact commands & verbatim outputs):**
  - Repro A (`QuadRankDrop`):
    ```oven
    level L1
    zk_tx QuadRankDrop(x: Field)
      private: (y: Field)
      require:
        (x * x - 25) * y == 0
    ```
    Command: `compiler/target/release/oven --format plain attack <quad_rank_drop.oven> --pillar zk`
    Output (`rc=0`):
    ```
    == ProofOven Attack [NO WITNESS [193ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✓ `QuadRankDrop` (F_65537, 1 constraint(s)) — AC4 linear-first verified unique witness over F_65537 (linear_eliminated=1, nonlinear_core=0)
    ```
  - Repro B (`IsZeroGadget`):
    ```oven
    level L1
    zk_tx IsZeroGadget(x: Field)
      private: (out: Field, inv: Field)
      require:
        out == 1 - x * inv
        x * out == 0
    ```
    Command: `compiler/target/release/oven --format plain attack <iszero.oven> --pillar zk`
    Output (`rc=0`):
    ```
    == ProofOven Attack [NO WITNESS [147ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✓ `IsZeroGadget` (F_65537, 2 constraint(s)) — AC4 linear-first verified unique witness over F_65537 (linear_eliminated=2, nonlinear_core=0)
    ```
  - Repro C (`FieldToBitsP13` — classic missing `< p` check):
    ```oven
    level L1
    zk_tx FieldToBitsP13(x: Field)
      private: (b0: Field, b1: Field, b2: Field, b3: Field)
      state:
        prime = 13
      require:
        b0 * (b0 - 1) == 0
        b1 * (b1 - 1) == 0
        b2 * (b2 - 1) == 0
        b3 * (b3 - 1) == 0
        b0 + 2 * b1 + 4 * b2 + 8 * b3 == x
    ```
    Command: `compiler/target/release/oven --format plain attack <field_to_bits_p13.oven> --pillar zk`
    Output (`rc=0`):
    ```
    == ProofOven Attack [NO WITNESS [199ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✓ `FieldToBitsP13` (F_13, 5 constraint(s)) — AC4 linear-first verified unique witness over F_13 (linear_eliminated=0, nonlinear_core=4)
    ```
  - Control: Changing `prime = 13` → `prime = 11` in Repro C makes `x = 3` alias (`3` and `14 ≡ 3 mod 11`), flipping output to `rc=5` (`UNDER-CONSTRAINED`, `w1=(1,1,0,0), w2=(0,1,1,1)`). Changing `(x * x - 25) * y == 0` → `(x - 5) * y == 0` triggers `E_ZK_INPUT_RANK_DROP` (`rc=5`), though `AC4` STILL falsely prints `✓ uniquely_determined` in the same report!
- **Family search:** `bake.rs:6497-6508` (`run_ac4_zk_audit`); `zk_detectors.rs:2193-2201` (Tier 1b also fixes a single `pub_env` test point).
- **Proposed general fix:** Solve the universally quantified uniqueness query $\exists x, w_1, w_2.\; C(x, w_1) = 0 \wedge C(x, w_2) = 0 \wedge w_1 \neq w_2$ symbolically over `x` (treating public variables as free symbolic variables shared between the two copies, NOT fixed to `3`), or explicitly downgrade single-point checks to `SINGLE-POINT-ONLY (INCONCLUSIVE)` and never label them `uniquely_determined`.

---

### `DEEP-SLV-03` — Hardcoded `pub_0 = 3` causes false `OVER-CONSTRAINED UNSAT` (`rc=5`) on valid satisfiable circuits
- **Class:** `SOUND-FN`, `HARDCODED` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:6497-6508, 6563-6580`
- **Observed vs. Expected:** Because `run_ac4_zk_audit` fixes `pub_0 = 3`:
  1. `3` is a primitive root modulo the default prime $p = 65537 = 2^{16}+1$ (Python ground truth: $3^{32768} \equiv 65536 \equiv -1 \pmod{65537}$), so `3` is a **quadratic non-residue** mod `65537`! Any circuit `w * w == x` is falsely certified `OVER-CONSTRAINED UNSAT` by `AC4` even though it is satisfiable for half of all field elements (`32,769` values of `x`).
  2. Any circuit constraining public inputs to a valid domain (e.g., boolean public flag `x * (x - 1) == 0; y == x`) fails at `x = 3` (`3 * 2 = 6 ≠ 0`) and is falsely certified `OVER-CONSTRAINED UNSAT` (`rc=5`)!
  3. Over `F_7`, `3` is a cubic non-residue (`{0, 1, 6}` are cubes), so `w^3 == a` is falsely certified `OVER-CONSTRAINED UNSAT` (`rc=5`).
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  zk_tx PubBool(x: Field)
    private: (y: Field)
    require:
      x * (x - 1) == 0
      y == x
  ```
  - Command: `compiler/target/release/oven --format plain attack <pub_bool.oven> --pillar zk`
  - Output (`rc=5`):
    ```
    == ProofOven Attack [FINDINGS DETECTED [129ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✗ `PubBool` (F_65537, 2 constraint(s)) — AC4 linear-first certified OVER-CONSTRAINED UNSAT: constraint row 0 reduces to non-zero constant under public inputs
    ```
  - Control: Valid circuit `x + y == a; x - y == b` (satisfiable at `a=3, b=4`) returns `rc=0` (`✓ uniquely_determined`).
- **Family search:** `bake.rs:6497-6508`.
- **Proposed general fix:** Check global unsatisfiability ($\nexists (x, w).\; C(x, w) = 0$) with public variables left free rather than fixed to `pub_i = i + 3`.

---

### `DEEP-SLV-04` — Tier 3 boolean BV-LRAT verifier wraps mod `2^16 = 65536` instead of `F_65537`, issuing false `UniqueLratCertified` on an under-constrained circuit
- **Class:** `SOUND-FP`, `TRANSLATION-UNSOUND` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:1540-1595, 1665-1681, 1729-1739`
  ```rust
  // zk_detectors.rs:1668-1672
  let wide_width = 16u8;
  // Require prime > 2^16 so 16-bit non-wrapping sums are exact in F_p
  if prime < &BigInt::from(65_537u64) {
      return BooleanGadgetResult::NotApplicable;
  }
  ```
- **Observed vs. Expected:** `translate_expr_to_bv_wide` recursively allows constant multiplications up to `4095` and arbitrary additions/subtractions in 16-bit modular bit-vectors (`mod 65536`), with **zero overflow bound** ensuring intermediate or final sums stay `< 65536` (and without modular reduction mod `p = 65537`). Because $17 \times 3855 + 2 = 65537$:
  - **Ground truth over $\mathbb{F}_{65537}$:** $65537 \cdot b_0^2 + 3 \equiv 3 \pmod{65537}$, so for `out = 3`, **both** `b0 = 0` and `b0 = 1` satisfy the circuit (**under-constrained**).
  - **In 16-bit BV (`mod 65536`):** $65537 \cdot b_0^2 + 3 \equiv b_0 + 3 \pmod{65536}$, which maps `b0 = 0 ↦ 3` and `b0 = 1 ↦ 4` (**unique**!).
  - Consequently, `solve_bv` returns `UNSAT` with a valid LRAT proof of the **wrong** (mod-65536) formula, `verify_boolean_gadget_uniqueness` returns `UniqueLratCertified { verified: true }`, and `UnderConstrainedCircuitDetector` reports **0 findings**! Combined with `and` (see `DEEP-SLV-12`), the full `oven attack --pillar zk` returns `rc=0` (`NO WITNESS`)!
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  zk_tx BvWrapLratFP(out: Field)
    private: (b0: Field)
    require:
      b0 * (b0 - 1) == 0 and 17 * (3855 * (b0 * b0)) + 2 * (b0 * b0) + 3 == out
  ```
  - Command: `compiler/target/release/oven --format plain attack <bv_wrap_lrat_fp.oven> --pillar zk`
  - Output (`rc=0`):
    ```
    == ProofOven Attack [NO WITNESS [228ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    ```
  - Control: Running `--plugin under_constrained_zk` on the two-line version also reports `Result: NO ATTACK FOUND WITHIN MODEL` from `UnderConstrainedCircuitDetector` (only `AC4` catches `w1 = {b0: 0}, w2 = {b0: 1}`).
- **Family search:** `translate_expr_to_bv_wide` (`zk_detectors.rs:1540-1595`) also translates `BinOp::Sub` into `BvExpr::Sub` (wrapping mod `2^16`, e.g. `0 - 1 = 65535 ≠ 65536 = -1 mod 65537`).
- **Proposed general fix:** Track exact interval bounds `[min_val, max_val]` during `translate_expr_to_bv_wide` (with sufficient bit-width `W` so no addition/subtraction/scaling can ever overflow or wrap), AND require `max_val - min_val < prime` before returning `UniqueLratCertified`; otherwise return `NotApplicable`.

---

### `DEEP-SLV-05` — `oven bake` treats `zk_tx` as a security claim but never runs ZK/AC4 checks, awarding `◌ PROOFED` (`rc=0`) to broken circuits
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:2348-2360` (`extract_security_claims`) vs `bake.rs:4275-4650` (`cmd_bake`, which never calls `UnderConstrainedCircuitDetector` or `run_ac4_zk_audit`).
  ```rust
  // bake.rs:2348-2360
  // 3. `zk_tx` items (implicit soundness claim)
  for z in &ir.zktx_items {
      ...
      claim_text: format!("zk_tx {} soundness", z.name),
  ```
- **Observed vs. Expected:** Declaring any `zk_tx` causes `bake` to treat the file as having a security claim (`zk_tx <name> soundness`), bypass the `NO CLAIMS` branch, run Stage 2 (which does NOT run `UnderConstrainedCircuitDetector` or `AC4`), run Stage 3 (`0 theorem(s) → ◌ PROOFED`), and exit **`0`** with **`◌ PROOFED`** even on a blatantly unsatisfiable (`1 == 0`) circuit with completely unconstrained private witnesses!
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  zk_tx TotallyBroken(pub_x: Field)
    private: (secret_a: Field, secret_b: Field)
    require:
      1 == 0
  ```
  - Command: `compiler/target/release/oven --format plain bake <broken_zktx.oven>`
  - Output (`rc=0`):
    ```
    == ProofOven Bake [◌ PROOFED [163ms]] ==
      • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
      • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
    ```
  - Control: `oven --format plain attack <broken_zktx.oven> --pillar zk` returns `rc=5` (`E_ZK_OVERCONSTRAINED_INCONSISTENT`).
- **Family search:** `bake.rs:4275-4650` (neither `zk_tx` nor `@circuit fn` nor `ConcurrentRosDetector` is invoked during `oven bake`).
- **Proposed general fix:** Wire `UnderConstrainedCircuitDetector` and symbolic `AC4` directly into `oven bake` Stage 2 (blocking `PROOFED`/`BAKED` on any error or `Unknown`), or mark `zk_tx` claims as `UNKNOWN(UNSUPPORTED)` in `bake` until wired.

---

### `DEEP-SLV-06` — Unsound Nelson-Oppen conflict splitting in `solve_uflia` returns false `UNSAT` on satisfiable formulas `(read-only)`
- **Class:** `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-solver/src/uf_lia.rs:1322-1358`
  ```rust
  // uf_lia.rs:1327-1357
  let mut split_pair: Option<(usize, usize)> = None;
  let mut probe = base_cc.clone();
  for &(a, b) in &model_merges {
      probe.add_eq(a, b);
      if probe.propagate_and_check().is_err() {
          split_pair = Some((a, b));
          break;
      }
  }
  let Some((a, b)) = split_pair.or_else(|| model_merges.first().copied()) else {
      continue;
  };
  // Branches ONLY on `a < b` and `a > b`!
  ```
- **Observed vs. Expected (Proof of Bug):** When an EUF conflict requires a **conjunction** of $k \ge 2$ model-induced equalities $e_1 \wedge \dots \wedge e_k \vdash_{\text{EUF}} \bot$, the sound theory lemma is the **disjunction** $\bigvee_{i=1}^k \neg e_i$. Instead, `solve_uflia` branches exclusively on the single last-added equality $\neg e_k$ (`a < b` vs `a > b`), **unsoundly discarding $\neg e_1, \dots, \neg e_{k-1}$**.
  - **Concrete minimal counterexample:**
    - `arith`: `a2 == 1`, `b2 == 1`, `a1 >= 0`, `b1 >= 0`
    - `uf`: `Ne(App("f", [Var("a1"), Var("a2")]), App("f", [Var("b1"), Var("b2")]))`
    - `int_vars`: `["a1", "b1", "a2", "b2"]`
  - **Ground truth:** Trivially **SAT**: `a1 = 0, b1 = 1, a2 = 1, b2 = 1`, `f(0, 1) = 0 ≠ 1 = f(1, 1)`.
  - **Exact execution trace of `solve_uflia`:**
    1. `solve_lra` returns `a1 = 0, b1 = 0, a2 = 1, b2 = 1` (all integers).
    2. `val_groups` (`BTreeMap<Rat, Vec<usize>>`) iterates keys in order `0`, then `1`, producing `model_merges = [(a1, b1), (a2, b2)]`.
    3. The `probe` loop adds `(a1, b1)` → `Ok(())`, then adds `(a2, b2)` → `Err` (`f(a1,a2) == f(b1,b2)` conflicts with `!=`), setting `split_pair = Some((a2, b2))`.
    4. `solve_uflia` pushes ONLY two branches: `node_arith ∪ {a2 <= b2 - 1}` and `node_arith ∪ {a2 >= b2 + 1}`.
    5. Both branches contradict `a2 == 1 ∧ b2 == 1` → both return `LraResult::Unsat`.
    6. Stack empties with `hit_budget == false` → **`solve_uflia` returns `UfliaResult::Unsat`!**
- **Family search:** `uf_lia.rs:1322-1358`.
- **Proposed general fix:** Extract an actual conflicting subset $C \subseteq \text{model\_merges}$ (e.g. deletion-based minimal unsatisfiable core in `probe`) and branch over **all** pairs $(a_i, b_i) \in C$ (adding $a_i < b_i$, $a_i > b_i$, and for subsequent disjuncts optionally $a_j = b_j$ for $j < i$ to partition the search space cleanly).

---

### `DEEP-SLV-07` — Missing primality check causes live panic (`rc=101`) on composite modulus `state: { prime = 15 }`
- **Class:** `ROBUSTNESS`, `INCOMPLETE-SILENT` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-cli/src/bake.rs:6443-6455` (`n > 2` with no primality check)
  - `compiler/crates/proofoven-solver/src/qf_ff.rs:611` (`s_polynomial`: `.expect("lc_f invertible mod prime")`)
  - `compiler/crates/proofoven-solver/src/qf_ff.rs:822` (`uni_div_rem`: `.expect("lc invertible mod prime")`)
  - `compiler/crates/proofoven-solver/src/qf_ff.rs:1251, 1777` (`solve_qfff`, `solve_ac4_linear_first`: only check `*prime < 2`)
- **Observed vs. Expected:** Passing a composite modulus (`prime = 15`) causes `make_monic` to leave leading coefficient `3` uninverted, and `s_polynomial` panics in `mod_inv(3, 15).expect(...)`, crashing the entire `oven` CLI (`rc=101`). Even when it doesn't panic, `univariate_roots` applies Fermat's Little Theorem ($x^p - x$), which is invalid over composite rings $\mathbb{Z}/m\mathbb{Z}$.
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  zk_tx CompMod(x: Field)
    private: (w: Field, z: Field)
    state:
      prime = 15
    require:
      3 * w * w == z
      3 * w * z == x
  ```
  - Command: `compiler/target/release/oven --format plain attack <comp_mod.oven> --pillar zk`
  - Output (`rc=101`, stderr):
    ```
    thread 'main' (183539) panicked at crates/proofoven-solver/src/qf_ff.rs:611:41:
    lc_f invertible mod prime
    ```
  - Control: Changing `prime = 15` → `prime = 17` terminates cleanly without panic.
- **Family search:** `qf_ff.rs:611, 612, 822` (`.expect` on `mod_inv`), `qf_ff.rs:1251, 1287, 1777` (only check `>= 2`), `bake.rs:6449` (no primality check).
- **Proposed general fix:** Validate primality of `prime` at entry to `solve_qfff`, `check_qfff_uniqueness`, `solve_ac4_linear_first`, `groebner_basis`, `univariate_roots`, and `run_ac4_zk_audit` (returning `Unknown`/`Err` for composite moduli), and replace `.expect("... invertible mod prime")` with fallible `Option`/`Result` propagation.

---

### `DEEP-SLV-08` — `run_ac4_zk_audit` silently ignores 254-bit BN254/BLS12-381 primes, `@prime(p)`, and `GF(2)` (`prime = 2`), auditing in `F_65537` instead
- **Class:** `TYPE-ERASURE`, `HARDCODED` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-cli/src/bake.rs:6443-6479` (only matches `Expr::Int(n) if n > 2` in `ZkTx::state`; ignores `Expr::BigInt`, `@prime(...)`, `Field(p)`, top-level `FIELD_PRIME`, and all primes on `@circuit fn`)
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:536, 554, 567, 581` (`cand > BigInt::from(2u32)` silently rejects `prime = 2`)
- **Observed vs. Expected:**
  1. **BN254 254-bit prime (`Expr::BigInt`):** On `state: { prime = 21888242871839275222246405745257275088548364400416034343698204186575808495617 }` with `65537 * w == x`, ground truth (Python) is $\gcd(65537, p_{\text{BN254}}) = 1 \implies$ **unique solution** $w = x \cdot 65537^{-1} \bmod p_{\text{BN254}}$. Because `run_ac4_zk_audit` ignores `Expr::BigInt` and falls back to `F_65537`, it reduces `65537 * w == 3` to `0 == 3` and falsely certifies **`OVER-CONSTRAINED UNSAT` (`rc=5`)**!
  2. **`@prime(11)` attribute:** Respected by `zk_detectors.rs`, completely ignored by `run_ac4_zk_audit` (falls back to `F_65537`), turning valid `11 * w == 0; w == x` over `F_11` into false `OVER-CONSTRAINED UNSAT` (`rc=5`).
  3. **`GF(2)` (`prime = 2`):** Silently ignored by **both** `zk_detectors.rs` (`> 2`) and `run_ac4_zk_audit` (`> 2`), auditing `2 * w == 0; w == x` in `F_65537` → false `OVER-CONSTRAINED UNSAT` (`rc=5`).
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  zk_tx Bn254Circuit(x: Field)
    private: (w: Field)
    state:
      prime = 21888242871839275222246405745257275088548364400416034343698204186575808495617
    require:
      65537 * w == x
  ```
  - Command: `compiler/target/release/oven --format plain attack <bn254.oven> --pillar zk`
  - Output (`rc=5`):
    ```
    == ProofOven Attack [FINDINGS DETECTED [135ms]] ==
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ✗ `Bn254Circuit` (F_65537, 1 constraint(s)) — AC4 linear-first certified OVER-CONSTRAINED UNSAT: constraint row 0 reduces to non-zero constant under public inputs
    ```
  - Control: Replacing `65537 * w == x` with `5 * w == x` succeeds, confirming the modulus was silently `65537` (also shown in the output header `F_65537`).
- **Family search:** `bake.rs:6443-6479`, `zk_detectors.rs:514-590`.
- **Proposed general fix:** Share one typed prime-resolution helper across `zk_detectors` and `run_ac4_zk_audit` that supports `Expr::BigInt`, `Expr::Int`, `@prime`/`@field` attrs, `Field(p)` type arguments, and `prime >= 2` (handling `p = 2` cleanly without Tonelli-Shanks assuming odd `p`); fail closed (`MODEL-ILLFORMED`) if an explicit modulus cannot be parsed or is not prime.

---

### `DEEP-SLV-09` — Symmetric LRAT "certificates" are hardcoded propositional tautologies; `--certify-lrat` falsely certifies a 1-round toy cipher as 4-round AES Wide Trail
- **Class:** `HARDCODED`, `SELF-ASSERTED`, `SOUND-FP` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:317-352` (`certify_aes_4round_active_sboxes`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:488-521` (`build_aes_wide_trail_refutation_cnf`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:2122-2166` (`build_miss_in_middle_lrat_cnf`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:3486-3532` (`build_division_lrat_cert`)
  - `compiler/crates/proofoven-cli/src/bake.rs:7034-7072`
  ```rust
  // symmetric_trails.rs:317-334
  let cnf_clauses: Vec<Vec<i64>> = vec![
      vec![1], vec![2], vec![3],
      vec![-1, -3, 4], vec![-4, -2, 5],
      vec![-5, -6], vec![6],
  ];
  let lrat_proof = "8 4 0 1 3 4 0\n9 5 0 8 2 5 0\n10 0 9 7 6 0\n".to_string();
  ```
- **Observed vs. Expected:** None of the four LRAT generators encodes any cipher rounds, MixColumns branch numbers, S-box DDT/division transitions, or active S-box cardinality constraints. All four assert a hardcoded 6–8 clause Horn tautology (`1 ∧ 2 ∧ 3 ∧ (1∧2∧3→conclusion) ∧ ¬(conclusion∧hyp) ∧ hyp ⊢ ⊥`); `build_division_lrat_cert` even explicitly discards its arguments via `let _ = (is_balanced_claim, max_integral_rounds);`! Furthermore, in `bake.rs:7034-7072`, if a user file declares ANY `sbox` equal to `AES_SBOX` (even in a trivially broken 1-round cipher with no MixColumns and no ShiftRows), `oven attack <file.oven> --certify-lrat` prints **`[LRAT CERTIFIED]`** claiming 4-round AES Wide Trail (`>= 25` active S-boxes, prob `<= 2^-150`)!
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  sbox ToyOneRoundSBox(x: Byte) -> Byte = [99, 124, ..., 22] // 256-entry AES_SBOX
  fn broken_1round(k: Byte, x: Byte) -> Byte:
    return ToyOneRoundSBox(x ^ k)
  ```
  - Command: `compiler/target/release/oven --format plain attack <toy_1round.oven> --certify-lrat`
  - Output (`rc=0`):
    ```
    == ProofOven Attack [LRAT CERTIFIED [250ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Symmetric Cryptanalysis & Wide Trail LRAT Certification
      S-Box      : ToyOneRoundSBox (8-bit, 256 entries, bijective=true)
      Wide Trail : AES-128/192/256 (4-round) → min_active_sboxes = 25 (branch_number = 5)
      LRAT Proof : CERTIFIED UNSAT (7 CNF clauses, 3 derivation steps)
    ```
  - Control: Changing one entry of `ToyOneRoundSBox` suppresses the fake Wide Trail certificate.
- **Family search:** All 4 functions in `symmetric_trails.rs:317, 488, 2122, 3486` and `bake.rs:7034-7072`.
- **Proposed general fix:** Delete all 4 hardcoded Horn-chain LRAT stubs; encode actual ShiftRows+MixColumns+cardinality CNF constraints from the user's lowered cipher structure (or report `UNSUPPORTED` when the cipher structure is not an SPN with verified MDS matrix).

---

### `DEEP-SLV-10` — Pervasive name-based heuristics in `zk_detectors.rs` & `bake.rs` allow trivial bypasses and false positives
- **Class:** `NAME-BASED`, `SOUND-FP`, `SOUND-FN` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:209-225` (`is_circuit_fn`), `241-285` (`partition_fn_circuit_params`), `2409` (`expanded_range_checked.contains(&w)`), `2910-2920` (`is_range_fn`), `2966-2986` (`is_amount_like`)
  - `compiler/crates/proofoven-cli/src/bake.rs:6465-6475` (`priv_*`/`wit_*`/`secret*` prefix check)
- **Observed vs. Expected (4 reproduced metamorphic violations of §2 Principle 3 & O5):**
  1. **Witness renaming in `@circuit fn`:** In `@circuit fn check_val(pub_out: Field, priv_a: Field, priv_b: Field)` with `assert(pub_out + 1 == priv_a)` (`priv_b` completely unconstrained), renaming `priv_a, priv_b` → `aux_a, aux_b` flips `oven attack --pillar zk` from **`rc=5`** (`E_ZK_UNDERDETERMINED_SYSTEM` + `E_ZK_UNCONSTRAINED_WITNESS`) to **`rc=0`** (`WARNINGS DETECTED`, treating `aux_a, aux_b` as public!).
  2. **Amount renaming (`W_ZK_MISSING_RANGE_CHECK`):** In `zk_tx Transfer(total: Field) private: (amount: Field) require: total == amount + 1`, renaming `amount` → `qty` makes `W_ZK_MISSING_RANGE_CHECK` completely disappear (`WARNINGS DETECTED` → `NO WITNESS`)!
  3. **Vacuous `w >= 0` or dummy `fn range_check(v: Field) -> Bool: return true`:** Adding EITHER `w >= 0` (always true in `F_p`) OR calling a dummy `fn range_check(v: Field) -> Bool: return true` puts `w` into `expanded_range_checked`, completely silencing **both** `E_ZK_QUADRATIC_MULTIROOT` (`rc=5` → `rc=0`, `NO WITNESS`) AND `W_ZK_MISSING_RANGE_CHECK`, while also causing `AC4` to skip the circuit (`non_poly_stmts > 0`)!
  4. **Non-circuit `fn zk_*` false positive:** Plain helper `fn zk_helper_add(a: Field, b: Field) -> Field: return a + b` (no `@circuit` attr) is audited as a ZK circuit purely because its name starts with `zk_`, emitting 2 `W_ZK_UNBOUND_PUBLIC` warnings.
- **Repro (exact commands & verbatim outputs):**
  - Repro (3) — vacuous `w >= 0` on `w * w == x`:
    ```oven
    level L1
    zk_tx QuadVacuousRange(x: Field)
      private: (w: Field)
      require:
        w * w == x
        w >= 0
    ```
    Command: `compiler/target/release/oven --format plain attack <quad_ge0.oven> --pillar zk` → **`rc=0`**, `== ProofOven Attack [NO WITNESS] ==` (control without `w >= 0`: `rc=5`, `E_ZK_QUADRATIC_MULTIROOT`).
  - Repro (3b) — dummy `range_check`:
    ```oven
    level L1
    fn range_check(v: Field) -> Bool:
      return true
    zk_tx DummyRangeBypass(x: Field)
      private: (amount: Field)
      require:
        amount * amount == x
        range_check(amount)
    ```
    Command: `compiler/target/release/oven --format plain attack <dummy_range.oven> --pillar zk` → **`rc=0`**, `== ProofOven Attack [NO WITNESS] ==`.
  - Repro (1) — `@circuit fn` rename `priv_a, priv_b` → `aux_a, aux_b`: `rc=5` → `rc=0` (`W_ZK_UNBOUND_PUBLIC` only).
  - Repro (2) — `amount` → `qty`: `W_ZK_MISSING_RANGE_CHECK` → `NO WITNESS`.
  - Repro (4) — `fn zk_helper_add(a: Field, b: Field) -> Field: return a + b`: `WARNINGS DETECTED` (2 `W_ZK_UNBOUND_PUBLIC`).
- **Family search:** `zk_detectors.rs:209, 241, 922, 2409, 2910, 2966`, `bake.rs:6465`.
- **Proposed general fix:** Require explicit syntax/types (`zk_tx`, `@circuit` + `Public<T>`/`Private<T>` qualifiers) for circuit & witness classification; inline/verify user functions instead of trusting names like `range_check`; check whether range bounds actually eliminate the second root (`p - w1`) instead of treating any `<`/`>=` as pinning a unique square root.

---

### `DEEP-SLV-11` — `ConcurrentRosDetector` bypassed by dead hash call (`SOUND-FP`) and false-fires on safe non-interactive Fiat-Shamir (`SOUND-FN`)
- **Class:** `NAME-BASED`, `SOUND-FP`, `SOUND-FN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:3095-3136, 3307-3355`
  ```rust
  // zk_detectors.rs:3132-3138
  let is_three_move_linear =
      !committed_nonces.is_empty() && has_linear_response && has_interactive_exchange;
  ...
  if has_session_domain_binding { return None; }
  ```
- **Observed vs. Expected:**
  1. **Dead-code bypass (`SOUND-FP`):** `expr_has_session_domain_binding` checks whether ANY assignment anywhere in the protocol calls a hash-named function (`H`, `*hash*`, `*sha*`, ...) with a string literal + ≥3 args or a variable named `sid`/`tag`/`ctx`, **without checking dataflow into the challenge `c`**. Adding `unused = H("tag", g, pk)` to a vulnerable concurrent 3-move Schnorr protocol completely silences `E_PROTO_CONCURRENT_ROS` (`rc=5` → `rc=0`, `NO WITNESS`)!
  2. **False positive (`SOUND-FN`):** `has_interactive_exchange` is set to `true` on any single `Prover -> Verifier` send arrow (even in a 1-round **non-interactive** Fiat-Shamir protocol where the verifier never sends a challenge!). Naming the Fiat-Shamir hash `MyOracle(id_num, pk, A)` fails the name-based hash/sid heuristic and falsely triggers `E_PROTO_CONCURRENT_ROS` (`rc=5`)!
- **Repro (exact commands & real outputs):**
  - Repro A (Dead hash bypass on vulnerable 3-move Schnorr):
    ```oven
    level L1
    @max_concurrency(64)
    protocol SchnorrID(g: Field, sk: Field, pk: Field):
      round 1:
        Prover:
          r <-$ Z_q
          A = g ^ r
          unused = H("tag", g, pk)
        Prover -> Verifier: A
      round 2:
        Verifier:
          c <-$ Z_q
        Verifier -> Prover: c
      round 3:
        Prover:
          z = r + c * sk
        Prover -> Verifier: z
    ```
    - Command: `compiler/target/release/oven --format plain attack <ros_dead_hash.oven> --pillar ros` → **`rc=0`**, `== ProofOven Attack [NO WITNESS] ==`.
    - Control (removing `unused = H("tag", g, pk)`): **`rc=5`**, `[E_PROTO_CONCURRENT_ROS | error]`.
  - Repro B (False positive on 1-round non-interactive Fiat-Shamir with renamed oracle):
    ```oven
    level L1
    @max_concurrency(64)
    protocol SafeFS_Renamed(g: Field, sk: Field, pk: Field, id_num: Field):
      round 1:
        Prover:
          r <-$ Z_q
          A = g ^ r
          c = MyOracle(id_num, pk, A)
          z = r + c * sk
        Prover -> Verifier: (A, z)
    ```
    - Command: `compiler/target/release/oven --format plain attack <safe_fs_renamed.oven> --pillar ros` → **`rc=5`**, `[E_PROTO_CONCURRENT_ROS | error]`.
- **Family search:** `zk_detectors.rs:3070-3355` (and note: Weak Fiat-Shamir `c = H(A)` omitting `pk` in a protocol also returns `rc=0`, `NO WITNESS` under `--pillar zk` and `--pillar all`).
- **Proposed general fix:** Require actual 3-move interactive structure (`P -> V` commitment, `V -> P` challenge `c`, `P -> V` response `z` linearly depending on that received `c`), and check actual dataflow of the challenge `c` rather than scanning unrelated statements or identifier spellings.

---

### `DEEP-SLV-12` — Tautology bypass (`salt == salt`), `and`/`Pow > 8` disabling `AC4`, and local reassignment false UNSAT
- **Class:** `SOUND-FP`, `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2084-2099, 2496-2540` (tautologies count as constraining vars and equations)
  - `compiler/crates/proofoven-cli/src/bake.rs:6351-6409` (`extract_circuit_polys` does not split `BinOp::And`, caps `BinOp::Pow` at `0..=8`, treats local reassignment `t = ...; t = ...` as two simultaneous equations `t - rhs1 == 0` and `t - rhs2 == 0`)
- **Observed vs. Expected:**
  1. **Tautology bypass (`SOUND-FP`):** In `zk_tx TautologyBypass(digest: Field) private: (x: Field, salt: Field) require: digest == Poseidon2(x); salt == salt`, `salt` is completely unconstrained (`65,537` witnesses), yet `salt == salt` adds `salt` to `constrained_vars`, raises `non_range_eq_count` to `2 == num_private`, and `Poseidon2` makes `AC4` skip the circuit → **`rc=0`, `NO WITNESS`**!
  2. **`and`-conjunction & `Pow > 8` disabling `AC4` (`SOUND-FP`):** Joining `(w - 1) * (w - 2) == 0` and `z == w + pub_x` with `and` on one line causes `extract_circuit_polys` to increment `non_poly_stmts` and silently skip `AC4`, flipping `rc=5` (`UNDER-CONSTRAINED`, `w1=(1,4), w2=(2,5)`) to **`rc=0`, `NO WITNESS`**! Likewise `(w - 1)^9 * (w - 2) == 0 * pub_x` silently skips `AC4` → **`rc=0`, `NO WITNESS`**.
  3. **Local reassignment false UNSAT (`SOUND-FN`):** In `@circuit fn inc2(pub_out: Field, priv_x: Field) -> Bool: t = priv_x + 1; t = t + 1; assert(pub_out == t)`, `extract_circuit_polys` emits `t - priv_x - 1 == 0` AND `t - t - 1 == 0` (`-1 == 0`), falsely certifying a valid unique circuit (`priv_x = pub_out - 2`) as **`OVER-CONSTRAINED UNSAT` (`rc=5`)**!
- **Repro (exact commands & verbatim outputs):**
  - Repro A (`salt == salt`):
    ```oven
    level L1
    zk_tx TautologyBypass(digest: Field)
      private: (x: Field, salt: Field)
      require:
        digest == Poseidon2(x)
        salt == salt
    ```
    Command: `compiler/target/release/oven --format plain attack <tautology.oven> --pillar zk` → **`rc=0`**, `== ProofOven Attack [NO WITNESS] ==`.
  - Repro B (`and`-joined):
    ```oven
    level L1
    zk_tx TwoRootsAnd(pub_x: Field)
      private: (w: Field, z: Field)
      require:
        (w - 1) * (w - 2) == 0 and z == w + pub_x
    ```
    Command: `compiler/target/release/oven --format plain attack <and_line.oven> --pillar zk` → **`rc=0`**, `== ProofOven Attack [NO WITNESS] ==` (control on two separate lines: `rc=5`, `UNDER-CONSTRAINED`).
  - Repro C (local reassignment):
    ```oven
    level L1
    @circuit
    fn inc2(pub_out: Field, priv_x: Field) -> Bool:
      t = priv_x + 1
      t = t + 1
      assert(pub_out == t)
    ```
    Command: `compiler/target/release/oven --format plain attack <reassign.oven> --pillar zk` → **`rc=5`**, `✗ inc2 ... AC4 linear-first certified OVER-CONSTRAINED UNSAT: constraint row 1 reduces to non-zero constant`.
- **Family search:** `bake.rs:6351-6409`, `zk_detectors.rs:2084-2120`.
- **Proposed general fix:** Discard algebraically trivial equations (`lhs - rhs == 0` identically) before counting constrained vars/equations; split `BinOp::And` recursively in `extract_circuit_polys`; convert imperative `@circuit fn` bodies to SSA before generating polynomial equations; explicitly report `UNSUPPORTED` (never silent skip) when an expression (`Pow > 8`, `Div`, opaque call) cannot be lowered to `FpPoly`.

---

### `DEEP-SLV-13` — `Ac4Result::Unknown` (budget exceeded) exits `0` with `[NO WITNESS]` / `NO ATTACK FOUND WITHIN MODEL`
- **Class:** `UNCERTAINTY-HIDDEN`, `FAIL-OPEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:7172-7195, 7428-7470`
  ```rust
  // bake.rs:7172-7174
  let has_ac4_findings = ac4_reports
      .iter()
      .any(|r| r.status == "under_constrained" || r.status == "over_constrained_unsat");
  ```
- **Observed vs. Expected:** When `solve_ac4_linear_first` returns `Ac4Result::Unknown` (e.g. degree `> 16` exceeding `SolverBudget::default().max_degree`), `has_ac4_findings` is `false`, so `cmd_attack` prints `[NO WITNESS]` and `Result: NO ATTACK FOUND WITHIN MODEL` with **`rc=0`**, hiding the solver timeout/budget failure (violating §1 and §2 Principle 1).
- **Repro (minimal `.oven`, exact command & real output):**
  ```oven
  level L1
  zk_tx HighDegUnknown(x: Field)
    private: (w: Field, z: Field)
    require:
      w^8 * w^8 * z == x
      w^8 * z^8 * z == x + 1
  ```
  - Command: `compiler/target/release/oven --format plain attack <high_deg.oven> --pillar zk`
  - Output (`rc=0`):
    ```
    == ProofOven Attack [NO WITNESS [148ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
      ? `HighDegUnknown` (F_65537, 2 constraint(s)) — AC4 linear-first reduced 0 linear var(s) (nonlinear_core=2): nonlinear core exceeded QF_FF Gröbner/root-finding budget
    ```
  - Control: Reducing exponents so total degree ≤ 16 allows `AC4` to terminate with a definite status.
- **Family search:** `bake.rs:7172` (AC4 `unknown`), `bake.rs:6828` (`trace_equiv` `inconclusive` also exits `0` and prints `TRACE EQUIVALENT` at line 7456!).
- **Proposed general fix:** Propagate `Ac4Result::Unknown` (and `EquivVerdict::Inconclusive`) into an explicit `INCONCLUSIVE(budget)` verdict badge and non-zero exit code under `--strict` / verification mode.

---

### `DEEP-SLV-14` — MILP adapter (`HiGHS` + pure-Rust fallback) mis-maps `UnboundedOrInfeasible`, ignores MIP gap tolerances, and clamps infinite bounds to `[-1e6, 1e6]` `(read-only)`
- **Class:** `MAPPING-WRONG`, `FAIL-OPEN`, `HARDCODED` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-solver/src/bundled.rs:582-625` (`solve_milp_highs`), `659-663, 812, 835` (`solve_milp_fallback`)
  ```rust
  // bundled.rs:616
  HighsModelStatus::Unbounded | HighsModelStatus::UnboundedOrInfeasible => Ok(MilpSolution {
      status: MilpStatus::Unbounded, ...
  }),
  // bundled.rs:659-663
  if !lo.is_finite() { lo = -1e6; }
  if !hi.is_finite() { hi = 1e6; }
  ```
- **Observed vs. Expected (Proof of Bug):**
  1. `solve_milp_highs` maps `HighsModelStatus::UnboundedOrInfeasible` directly to `MilpStatus::Unbounded`. When HiGHS presolve detects infeasibility without distinguishing it from unboundedness, callers receive a wrong status instead of `Unknown` (or re-solving with presolve disabled).
  2. `solve_milp_highs` never sets `mip_rel_gap = 0.0` or `mip_abs_gap = 0.0` (HiGHS defaults to `mip_rel_gap = 1e-4`), and never independently verifies integrality or constraint satisfaction of the returned `f64` solution. On cryptographic MILP lower bounds with objective `> 10_000` (or ill-conditioned coefficients), HiGHS can return `Optimal` with a suboptimal/infeasible rounded integer bound, which callers convert via `.round() as usize` (`symmetric_trails.rs:542`).
  3. `solve_milp_fallback` silently clamps `±∞` bounds to `[-1e6, 1e6]` and returns `MilpStatus::Optimal` on unbounded problems (or wrong optima outside `[-1e6, 1e6]`); stops branching continuous variables at `span < 1e-4`; and accepts constraint violations up to `1e-6` (`lhs <= *rhs + 1e-6`) as `Optimal`.
- **Family search:** `bundled.rs:526-916`, `symmetric_trails.rs:542, 562, 2648, 2767, 2890` (all rely on `sol.objective_value.round()` without exact integer verification).
- **Proposed general fix:** Map `UnboundedOrInfeasible` to `MilpStatus::Unknown` (or re-solve with `presolve = off`); set `mip_rel_gap = 0.0` and `mip_abs_gap = 0.0` in `solve_milp_highs` and independently verify exact integer feasibility and dual/primal bounds; return `MilpStatus::Unknown` in `solve_milp_fallback` when any variable has non-finite bounds or continuous gap exceeds tolerance.

---

### `DEEP-SLV-15` — SAT `lit == 0` / `i32::MIN` handling and `proofoven-certcheck` duplicate-literal LRAT divergence `(read-only)`
- **Class:** `ROBUSTNESS`, `DRIFT` · **Severity:** `MED`
- **Location:**
  - `compiler/crates/proofoven-solver/src/sat.rs:283-290, 328-346` (`CdclSolver::add_original_clause`)
  - `compiler/crates/proofoven-certcheck/src/lrat.rs:114-129` (`scan_clause`) vs `compiler/crates/proofoven-solver/src/lrat.rs:163`
- **Observed vs. Expected (Proof of Bug):**
  1. In `CdclSolver::add_original_clause` (`sat.rs:332`), `if lit == 0 { continue; }` silently strips invalid literal `0`. On `clauses = [[0]]`, `lits` becomes empty and `solve_sat` returns `SatResult::Unsat(proof)` referencing clause `1` — a proof that `verify_lrat` immediately **rejects** (`original clause 1 contains invalid literal 0`). On `lit == i32::MIN`, `-lit` overflows (panics in debug / wraps to `i32::MIN` in release) and `2 * num_vars` attempts a `2^32`-element watch-list allocation (OOM).
  2. In `proofoven-certcheck/src/lrat.rs:124-126`, `scan_clause` has `match pending { None => pending = Some(lit), Some(_) => return ClauseStatus::OpenClause }` without checking `Some(prev) if prev == lit`. Thus on an UNSAT CNF containing a duplicate literal (e.g. `[[1, 1], [-1]]`), `CdclSolver` deduplicates `[1, 1]` to `[1]` and emits LRAT step `3 0 1 2 0`; `proofoven-solver::verify_lrat` accepts it (`lrat.rs:163`), while `proofoven-certcheck::check_lrat` **rejects** it as `OpenClause`.
- **Family search:** `sat.rs:283-346`, `proofoven-certcheck/src/lrat.rs:114-129`, `lean/ProofOven/Kernel/Lrat.lean` (mirror of `scan_clause`).
- **Proposed general fix:** Reject `lit == 0` and `lit == i32::MIN` up front in `solve_sat_with_config` (returning `SatResult::Unknown`); align `proofoven-certcheck/src/lrat.rs` (and `Lrat.lean`) with `proofoven-solver/src/lrat.rs` by ignoring duplicate identical literals in `scan_clause` (`Some(prev) if prev == lit => {}`).

---

## 3. Randomized ZK & Solver Probe Log

All probes below were executed with `compiler/target/release/oven --format plain` and cross-checked with Python 3 ground truth:

| Probe | Circuit / Target | Ground Truth | Observed Verdict & Exit Code | Assessment |
|---|---|---|---|---|
| `ValidLin` | `x + y == a; x - y == b` | Unique linear over `F_65537` | `NO WITNESS` (`rc=0`), AC4 `✓ uniquely_determined` | **Held up cleanly** |
| `ValidBitDecomp3` | 3-bit boolean decomp over `F_65537` | Unique for all `x ∈ [0,7]` | `NO WITNESS` (`rc=0`), AC4 `✓ uniquely_determined` | **Held up cleanly** |
| `OverConLin` | `x == a; x == a + 1` | Over-constrained UNSAT | `FINDINGS DETECTED` (`rc=5`), `E_ZK_OVERCONSTRAINED_INCONSISTENT` + AC4 UNSAT | **Held up cleanly** |
| `UnderLin` | `x + y == a; 2*x + 2*y == 2*a` | Under-constrained (rank 1 < 2) | `FINDINGS DETECTED` (`rc=5`), `E_ZK_UNDERDETERMINED_SYSTEM` + AC4 dual witness | **Held up cleanly** |
| `DeadWit` | `x == a` with unused private `dummy` | Under-constrained | `FINDINGS DETECTED` (`rc=5`), `E_ZK_UNCONSTRAINED_WITNESS` + `E_ZK_UNDERDETERMINED_SYSTEM` | **Held up cleanly** |
| `UnusedPub` | `x == a` with unused public `unused_pub` | Warning (unbound public) | `WARNINGS DETECTED` (`rc=0`), `W_ZK_UNBOUND_PUBLIC` | **Held up cleanly** |
| `PrivProdZero` | `x * y == 0; x + y == pub_s` | Under-constrained (`(s,0)` vs `(0,s)`) | `FINDINGS DETECTED` (`rc=5`), dual witness `(1,0)` vs `(0,1)` | **Held up cleanly** |
| `CubicMod7` | `w^3 == 1` over `F_7` | Under-constrained (`w ∈ {1,2,4}`) | `FINDINGS DETECTED` (`rc=5`), AC4 `UNDER-CONSTRAINED` | **Held up cleanly** |
| `FieldToBitsNoCheck` | 4-bit decomp over `F_11` | Under-constrained (`x=3` → `3, 14`) | `FINDINGS DETECTED` (`rc=5`), AC4 `w1=(1,1,0,0), w2=(0,1,1,1)` | **Held up cleanly** |
| `BrokenIsZero` | `out*(out-1)==0; out == 1 - x*inv` | Under-constrained | `FINDINGS DETECTED` (`rc=5`), AC4 dual witness `(0, 21846)` vs `(1, 0)` | **Held up cleanly** |
| `OverConstrainedHash` | `digest == Poseidon2(x); 0 == 1` | Over-constrained UNSAT | `FINDINGS DETECTED` (`rc=5`), `E_ZK_OVERCONSTRAINED_INCONSISTENT` | **Held up cleanly** |
| `XorUnique` / `XorUnder` | 1-bit `w xor a == b` vs `a xor b == out` | Unique vs Under-constrained | `rc=0` (clean) vs `rc=5` (QF_BV dual witness) | **Held up cleanly** |
| `ValidHash` | `digest == Poseidon2(x)` | Well-constrained (opaque hash) | `NO WITNESS` (`rc=0`) | **Held up cleanly** |
| `QuadRankDrop` | `(x*x - 25) * y == 0` | Under-constrained at `x = ±5` | **`NO WITNESS` (`rc=0`), AC4 `✓ uniquely_determined`** | **BUG (`DEEP-SLV-02`)** |
| `IsZeroGadget` | `out == 1 - x*inv; x * out == 0` | Under-constrained `inv` at `x = 0` | **`NO WITNESS` (`rc=0`), AC4 `✓ uniquely_determined`** | **BUG (`DEEP-SLV-02`)** |
| `FieldToBitsP13` | 4-bit decomp over `F_13` | Under-constrained at `x ∈ {0,1,2}` | **`NO WITNESS` (`rc=0`), AC4 `✓ uniquely_determined`** | **BUG (`DEEP-SLV-02`)** |
| `PubBool` / `SqrtCircuit` / `CubicVarMod7` | `x*(x-1)==0; y==x` / `w^2==x` / `w^3==a` | Satisfiable (unique on valid domain) | **`FINDINGS DETECTED` (`rc=5`), AC4 `OVER-CONSTRAINED UNSAT`** | **BUG (`DEEP-SLV-03`)** |
| `BvWrapLratFP` | `b0*(b0-1)==0 and 17*(3855*b0^2)+2*b0^2+3==out` | Under-constrained mod `65537` | **`NO WITNESS` (`rc=0`), Tier 3 false `UniqueLratCertified`** | **BUG (`DEEP-SLV-04`)** |
| `TotallyBroken` (`bake`) | `zk_tx` with `1 == 0` + 2 dead witnesses | Broken / Unsatisfiable | **`◌ PROOFED` (`rc=0`)** | **BUG (`DEEP-SLV-05`)** |
| `CompMod` | `state: { prime = 15 }`, `3*w*w == z` | Invalid composite modulus | **PANIC (`rc=101`: `lc_f invertible mod prime`)** | **BUG (`DEEP-SLV-07`)** |
| `Bn254Circuit` / `AttrPrimeCircuit` / `Gf2Circuit` | BN254 `BigInt` / `@prime(11)` / `prime = 2` | Valid unique in declared field | **`rc=5` false `OVER-CONSTRAINED UNSAT` in `F_65537`** | **BUG (`DEEP-SLV-08`)** |
| `ToyOneRoundSBox` (`--certify-lrat`) | 1-round `S(x ^ k)` with `AES_SBOX` | Broken 1-round cipher | **`[LRAT CERTIFIED]` ("4-round AES >= 25 S-boxes", `rc=0`)** | **BUG (`DEEP-SLV-09`)** |
| `QuadVacuousRange` / `DummyRangeBypass` | `w*w == x` + `w >= 0` or dummy `range_check` | Under-constrained (`±w`) | **`NO WITNESS` (`rc=0`)** | **BUG (`DEEP-SLV-10`)** |
| `SchnorrID` + dead `H("tag", g, pk)` / `SafeFS_Renamed` | Vulnerable ROS vs safe 1-round FS | Broken vs Safe | **`NO WITNESS` (`rc=0`)** vs **`E_PROTO_CONCURRENT_ROS` (`rc=5`)** | **BUG (`DEEP-SLV-11`)** |
| `TautologyBypass` / `TwoRootsAnd` / `Deg9Under` / `inc2` | `salt==salt` / `and` / `^9` / local reassign | Under-constrained (×3) / Valid (×1) | **`rc=0` (×3)** / **`rc=5` false UNSAT (×1)** | **BUG (`DEEP-SLV-12`)** |
| `HighDegUnknown` | Degree-17 polynomial system | Budget exceeded (`Unknown`) | **`[NO WITNESS]` (`rc=0`)** | **BUG (`DEEP-SLV-13`)** |
| `WeakFS_Schnorr` | `c = H(A)` omitting `pk` | Weak Fiat-Shamir (Frozen Heart) | **`NO WITNESS` (`rc=0`)** under `--pillar zk` & `--pillar all` | **Unmodeled gap** |
| `bv.rs` & `solve_lra` | Bit-blaster width/shift/rot/ult & `delta0` | Exact `QF_BV` (1..64) & `QF_LRA` | Code-audited clean (no div/mul/signed ops in `BvExpr`; `delta0` bound valid for `u.delta ∈ {0,-1}`) | **Held up cleanly** |
