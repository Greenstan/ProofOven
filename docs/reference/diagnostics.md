# Diagnostics Reference (`E_*`, `W_*`, `BRK-*`)

ProofOven emits structured, machine-readable diagnostics across CLI cards, `--format json`, `--format sarif`, and `oven lsp`. Every error (`E_*`), warning (`W_*`), and verified cryptanalysis break (`BRK-*`) carries a stable code, source span, root-cause explanation, and repair hint.

---

## 1. Syntax, Type & Purity Errors (`E_SYN_*`, `E_TYPE_*`, `E_PROOF_*`, `E_PACK_*`)

| Code | Severity | Meaning & Typical Trigger | Recommended Fix |
| :--- | :---: | :--- | :--- |
| **`E_SYN_AMBIGUOUS_XOR`** | Error | C-style `^` used on bitvectors/bytes/words where bitwise XOR was intended (`^` is strictly exponentiation) | Replace `^` with `xor` (or `^^`) |
| **`E_SYN_UNEXPECTED_TOKEN`** | Error (`✗ RAW`) | Lexer or parser encountered an unexpected token, malformed literal, unterminated block comment, or inconsistent indentation | Fix syntax at the reported span, close unterminated comments or literals, or align block indentation |
| **`E_SYN_PARSE`** | Error (`✗ RAW`) | Browser WASM playground parse-error envelope emitted when `.oven` source fails syntax parsing | Fix the syntax error at the reported line and column |
| **`E_TYPE_SECRET_BRANCH`** | Error (`✗ RAW`) | Secret-tainted value controls a conditional branch inside a `[constant_time]` function | Replace with constant-time selection (`ct_select`) or move outside secret scope |
| **`E_TYPE_SECRET_INDEX`** | Error (`✗ RAW`) | Secret-tainted value used as an array or slice index inside a `[constant_time]` function (cache-timing risk) | Replace secret-indexed lookups with constant-time selection (`ct_select`) or linear scans, or wrap non-secret indices with `declassify(...)` |
| **`E_TYPE_SECRET_VARTIME_OP`** | Error (`✗ RAW`) | Secret-tainted operand passed to variable-time division (`/`) or remainder (`%`) inside a `[constant_time]` function | Replace `/` or `%` on secret operands with Barrett/Montgomery reduction or constant-time bit shifts, or wrap with `declassify(...)` |
| **`E_TYPE_LINEAR_USE_AFTER_MOVE`** | Error (`✗ RAW`) | Linear quantum or resource variable (`Qubit`, `QReg`, `Note`) reused, cloned, or moved more than once (e.g., `(q, q)`, `CNOT(q, q)`, double `measure(q)`, `copy(reg)`, or multi-party `send` of the same qubit), violating the Quantum No-Cloning Theorem | Consume linear state at most once (`measure`, `send`, or discard), allocate a fresh qubit/register via `qalloc(...)` / `QReg.alloc(...)`, or measure into a classical variable before reusing |
| **`E_PROOF_IMPURE_IO`** | Error | `std.io.*` file I/O called inside a `protocol`, `functionality`, `game`, or proof-targeted `fn` | Move external I/O to a `test`, `property`, `bench`, `scenario`, or top-level driver script |
| **`E_L3_ADMIT_FORBIDDEN`** | Error | `by admit(...)` encountered while baking at rigor level `L3` (or with `--strict`) | Replace every `admit` with a verified proof tactic (`egg`, `canonicalize`, `reduce`, `hybrid`, `stat_tvd`, `h_coeff`, `indiff`, `agm`, `lean`) |
| **`E_L3_UNPINNED_AUTO_RESOLVE`** | Error (`◔ UNDERBAKED`) | `oven bake --strict --auto-resolve` encountered an unpinned constrained `stub` at rigor level `L3` | Run `oven resolve <file.oven> --write` or replace the `stub` with an explicit concrete `import` before L3 certification |
| **`E_RESOLVE_IMPOSSIBLE_SPEC`** | Error (`🔥 BURNT`) | Constrained `stub` requests a theoretically impossible combination of cryptographic properties (e.g., `DETERMINISTIC + IND_CPA`, `PublicKey + UnconditionalIt`, `PerfectSecrecy + KeyShorterThanMsg`, or contradictory `properties`/`forbid`/`view` clauses) | Relax the contradictory cryptographic requirements in the `stub` specification |
| **`E_RESOLVE_NO_MATCH`** | Error (`◔ UNDERBAKED`) | No current recommended stdlib primitive or curated combinator satisfies all constraints in a `stub` (or all candidates failed a behavioral `law`); output includes the exact Minimal Unsatisfiable Subset (MUS) and rejected near-misses | Relax at least one constraint in the reported MUS or adjust the behavioral `law` |
| **`E_RESOLVE_LEGACY_ONLY`** | Error (`⚠ BURNT (WEAK)`) | No recommended primitive matches a `stub` query, and matching primitives exist only in deprecated/legacy/broken entries | Upgrade the stub constraints to match a recommended primitive, or pass `--allow-legacy` only for educational/cryptanalysis scenarios |
| **`E_COHORT_THRESHOLD_EXCEEDS_SIZE`** | Error (`◔ UNDERBAKED`) | A `cohort` declaration specifies a corruption `threshold` greater than or equal to the cohort's `size` | Lower `threshold` so `threshold < size` (or increase the cohort size) |
| **`E_PANTRY_SHA256_MISMATCH`** | Error | Offline/mirror `@pack/*` archive failed SHA-256 verification against the mirror manifest; staging files were atomically rolled back without modifying `ProofOven.kitchen` or `proofoven.lock` | Re-download or regenerate the mirror archive and verify its SHA-256 entry in `manifest.json` |
| **`E_PACK_VERIFY_RUST_MISSING`** | Error | `oven cook --to rust --verify-aeneas` invoked without the optional `@pack/verify-rust` binaries (`charon` and `aeneas`) installed | Run `oven pantry install @pack/verify-rust`, or omit `--verify-aeneas` to use Tier-0 `--certify` |
| **`E_IO_OR_CLI`** | Error | Invalid CLI flags, missing input file, or disallowed workspace path | Check path and CLI arguments via `oven <cmd> --help` |

---

## 2. Model Adequacy Gates 1–6 & Info-Flow (`E_ADEQ_*`, `E_INFOFLOW_*`)

| Code | Gate / Pass | Meaning & Typical Trigger | Recommended Fix |
| :--- | :---: | :--- | :--- |
| **`E_ADEQ_STATEFUL_COLLAPSE`** | Gate 1 | Attempting to prove a stateful multi-round reactive `functionality` using a single-round stateless IND game | State a multi-round simulation theorem (`claim: Pi realizes F`) with explicit `Sim` and `hybrid` lifting |
| **`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`** | Gate 2 | Security experiment or game references a hand-copied toy protocol whose `BLAKE3(TypedIR)` differs from `Pi` | Reference `Real(Pi)` directly and use `game H1 = Real(Pi) with:` incremental diffs |
| **`E_ADEQ_WEAK_PRIMITIVE`** | Gate 3 | Simulator calls `Extract`, but protocol only requires plain `Soundness` instead of `KnowledgeSoundness` | Upgrade protocol requirement to `requires ZKP.KnowledgeSoundness` and supply an extractable proof system |
| **`E_ADEQ_QUANTUM_RO_MISMATCH`** | Gate 3 | Classical `ROM` used under a quantum (`QPT`) threat model | Switch oracle model to `QROM` and use `qrom_o2h` / semi-classical O2H bounds |
| **`E_ADEQ_QROM_CLASSICAL_INSPECT`** | Gate 3 | Proof attempts classical inspection of `RO.query_list` inside `QROM` | Replace classical query-list inspection with compressed-oracle or O2H reprogramming |
| **`E_ADEQ_DOMAIN_SEP_COLLISION`** | Gate 3 | Two distinct oracle calls or `ZKP.prove`/`verify` contexts reuse the same `Domain<"...">` tag | Assign unique, hierarchical domain tags (e.g., `"psica/c"`, `"psica/s"`, `"psica/round_w"`) |
| **`E_ADEQ_SIM_ISOLATION_VIOLATION`** | Gate 4 | Simulator reads an honest party's private inputs, secret keys, or private randomness | Restrict simulator strictly to corrupted views, ideal `F` leakage, and programmable oracles |
| **`E_ADEQ_UNDECLARED_ASSUMPTION`** | Gate 4 | A proof hop or imported primitive relies on a hardness assumption omitted from the theorem's `assuming` clause | Declare the transitive assumption explicitly in `assuming ...` |
| **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`** | Gate 4 | Quantum-broken assumption (`DDH`, `DLOG`, `RSA`, `Factoring`) used under `--quantum` / `QPT` without a hybrid `\|` PQ combiner | Migrate to PQ assumptions (`MLWE`, `MSIS`, `CRHF`) or use a hybrid combiner (`DDH \| MLWE`) |
| **`E_ADEQ_VACUOUS_PROTOCOL`** | Gate 5 | Protocol always aborts or fails to realize `F` during honest execution (trivial vacuous security) | Fix honest execution path and ensure `case honest:` completes |
| **`E_ADEQ_MOBILE_MISSING_ON_HEAL`** | Gate 6 | Protocol declares `threat: Mobile(...)` without an `on_heal(...):` epoch-refresh / proactive key-resharing hook (`◔ UNDERBAKED`) | Add an `on_heal(party):` hook that samples fresh randomness (`<-$`) and refreshes or reshares secret state |
| **`E_INFOFLOW_SECRET_LEAK`** | `Owl` Pre-Pass | Un-blinded, un-declassified `Secret`-labeled value flows to `send`, public `output`, or adversary view | Blind/encrypt the value first or explicitly justify intended leakage via `declassify(...)` |

---

## 3. Security Prover, Rewrite Engine, Bound Algebra & Lean 4 Kernel (`E_PROVER_*`, `E_REWRITE_*`, `E_LEAN_*`, `E_REDUCTION_*`, `E_COMPLEX_*`)

| Code | Severity | Meaning & Typical Trigger | Recommended Fix |
| :--- | :---: | :--- | :--- |
| **`E_REDUCTION_FALSIFIED`** | Error (`🔥 BURNT`) | `ReductionFalsifier` found a concrete counterexample disproving a reduction step (e.g., invalid `1/4` guessing reduction where wrong-guess bias fails to cancel) | Abort/output uniform random bit on bad guesses or prove an exact conditional reduction |
| **`E_PROVER_UNSAT_OBLIGATION`** | Error (`🔥 BURNT`) | A reduction hop or bound term references an assumption not declared in the theorem's `assuming` or `requires` header | Add the assumption to `assuming` or `requires`, or remove the ungrounded hop |
| **`E_PROVER_UNKNOWN_GAME`** | Error (`🔥 BURNT`) | A rewrite hop references an undefined game endpoint (`from_game ~> to_game`) | Define intermediate games with `game H = ...` or use canonical `Real`, `Ideal`, `H*`, or `G*` anchors |
| **`E_PROVER_UNKNOWN_STRATEGY`** | Error (`🔥 BURNT`) | A proof hop invokes an unrecognized `by <strategy>` tactic | Use a supported tactic (`egg`, `canonicalize`, `reduce`, `hybrid`, `bad_event`, `stat_tvd`, `renyi`, `qrom_o2h`, `forking`, `tree_forking`, `h_coeff`, `indiff`, `agm`, `ggm`, `induct`, `sim_synth`, `admit`, `lean`) |
| **`E_PROVER_UNKNOWN_REWRITE`** | Error (`🔥 BURNT`) | An `egg`/rewrite hop has no rewrite rule or S-expression obligation, or names an unregistered rewrite hint | Pass registered rule IDs from the 152-rule `proofoven-rewrite` manifest or explicit S-expression obligations |
| **`E_PROVER_REWRITE_FAIL`** | Error (`🔥 BURNT`) | E-graph equality saturation could not establish equivalence between the source and target game expressions or rewrite obligation | Verify algebraic preconditions, split the step into intermediate games, or supply the needed rewrite hints |
| **`E_PROVER_REWRITE_BUDGET`** | Error (`🔥 BURNT`) | E-graph equality saturation exhausted its node or iteration budget before proving equivalence | Break the rewrite into smaller hops or pass targeted rule hints to narrow search |
| **`E_PROVER_REWRITE_REPLAY`** | Error (`🔥 BURNT`) | Independent trace replay of an extracted e-graph rewrite proof failed verification | Simplify the rewrite obligation and verify rule side conditions on intermediate terms |
| **`E_PROVER_REWRITE_NONZERO_LOSS`** | Error (`🔥 BURNT`) | An exact equivalence (`egg`/rewrite) hop declared a non-zero `loss:` term | Remove the non-zero `loss:` (exact rewrites have zero loss) or switch to `reduce`, `bad_event`, or `stat_tvd` |
| **`E_PROVER_REDUCE_INVALID_LOSS`** | Error (`🔥 BURNT`) | A `reduce` hop claims zero or negative loss, or omits `Adv(<TargetAssump>)` matching the reduced assumption | Specify a strictly positive loss referencing `Adv(<Assump>)` for the target assumption |
| **`E_PROVER_BAD_EVENT_INVALID_LOSS`** | Error (`🔥 BURNT`) | A `bad_event` hop or its bound lemma specifies a zero or negative statistical/collision loss | Provide a strictly positive upper bound for `Pr[bad_event]` |
| **`E_PROVER_BADEVENT_DIFF_OUTSIDE`** | Error (`🔥 BURNT`) | A `bad_event` hop violates the identical-until-bad invariant (`identical_outside = false` / games diverge when the bad flag is false) | Ensure both games behave identically whenever the bad-event flag does not trigger |
| **`E_HCOEFF_MISSING_BAD_BOUND`** | Error (`🔥 BURNT`) | An `h_coeff` hop omits the bad-transcript probability bound (`bad: ...`) or claims zero loss without bounding `Pr[Bad]` | Provide both `bad: ...` and `ratio: ...` bounds plus a strictly positive `| loss: ...` term |
| **`E_HCOEFF_INVALID_BOUND`** | Error (`🔥 BURNT`) | An `h_coeff` hop specifies a negative `bad`, `ratio`, or `loss` bound | Supply non-negative probability bounds for `bad` (`eps2`) and `ratio` (`eps1`) |
| **`E_INDIFF_MISSING_SIMULATOR`** | Error (`🔥 BURNT`) | An `indiff` claim or `by indiff` hop omits an explicit simulator (`using Sim`) | Declare a simulator via `claim: C indiff IdealRO using Sim` and `by indiff (Sim, ...)` |
| **`E_INDIFF_LENGTH_EXTENSION`** | Error (`🔥 BURNT`) | Plain un-chopped Merkle-Damgard claimed indifferentiable from an ideal Random Oracle (broken by length-extension attacks) | Switch to a sponge construction (`Sponge(P)`), chop/truncate the chaining state, or apply prefix-free/HMAC domain separation |
| **`E_INDIFF_INVALID_LOSS`** | Error (`🔥 BURNT`) | An `indiff` hop omits its loss bound or declares a zero or negative indifferentiability loss | Specify a strictly positive indifferentiability loss bound (such as `q^2 / 2^c`) |
| **`E_PROVER_AGM_REQUIRES_MODEL`** | Error (`🔥 BURNT`) | A `by agm` or `by ggm` hop was used without `in AGM(G)` or `in GGM(G)` declared on the theorem `threat` header | Add `in AGM(G)` (or `in GGM(G)`) to the theorem `threat` clause |
| **`E_PROVER_AGM_INVALID_LOSS`** | Error (`🔥 BURNT`) | An `agm` or `ggm` hop specifies a zero or negative extraction / Schwartz-Zippel loss bound | Provide a strictly positive loss bound covering polynomial degree and target assumption advantage |
| **`E_PROVER_REJECT_NONTERM`** | Error (`🔥 BURNT`) | An unbounded `while` or `loop` rejection sampler at `L3` lacks a termination annotation (`@ expected_iters(...)` or `decreases`) | Annotate the rejection loop with `(@ expected_iters(k))`, add a `decreases` measure, or use a bounded `for` loop |
| **`E_PROVER_STAT_TVD_INVALID_LOSS`** | Error (`🔥 BURNT`) | A `stat_tvd` hop specifies a negative statistical distance loss | Replace the loss with a non-negative statistical bound (e.g., `0`, birthday bound, or `negl(lambda)`) |
| **`E_PROVER_STAT_TVD_COMPUTATIONAL`** | Error (`🔥 BURNT`) | A `stat_tvd` hop or argument references a computational assumption (`Adv(...)`); statistical TVD hops cannot rely on computational hardness | Change the hop to `by reduce <Assump> using ...` or use a purely statistical bound |
| **`E_PROVER_FORKING_REQUIRES_ROM`** | Error (`🔥 BURNT`) | A `forking` or `tree_forking` hop was invoked without a `ROM` oracle or `FiatShamir` transform in scope | Declare `in ROM(H)` on the theorem `threat` header or add a `ROM`/`FiatShamir` oracle in scope |
| **`E_PROVER_FORKING_INVALID_LOSS`** | Error (`🔥 BURNT`) | A `forking` hop declared zero or negative loss | Provide a non-zero forking-lemma loss term (such as `sqrt(q_H * Adv(...))`) |
| **`E_PROVER_SECRET_ESCAPE`** | Error (`🔥 BURNT`) | A secret variable escapes unmasked in a reduction context, or a simulator accesses honest secret state directly | Restrict reductions and simulators to public views, corrupted state, and oracle interfaces |
| **`E_REWRITE_KEY_REUSE`** | Error (`🔥 BURNT`) | `rw_otp_mask_elim` rejected OTP mask elimination because the sampled key is reused multiple times in the body (Two-Time Pad violation) | Sample a fresh independent key (`<-$`) per message or use a nonce-based authenticated cipher |
| **`E_REWRITE_SELF_DEP`** | Error (`🔥 BURNT`) | `rw_otp_mask_elim` rejected OTP mask elimination because the key variable is self-dependent in the sample body | Ensure the masked expression does not depend on the uniform mask variable itself |
| **`E_REWRITE_DEPENDENT_SAMPLE`** | Error (`🔥 BURNT`) | `rw_sample_commute` rejected commuting two random draws (`<-$`) because they are mutually dependent or shadowed | Remove the dependency or variable shadowing before reordering the sampling statements |
| **`E_LEAN_UNKNOWN_ASSUMP`** | Error (`🔥 BURNT`) | Lean 4 theorem obligation or soundness mutant check references an assumption absent from the theorem header | Declare the required assumption in the theorem's `assuming` or `requires` clause |
| **`E_LEAN_BOUND_MISMATCH`** | Error | Claimed theorem `bound:` omits or under-counts an advantage term present in the `~>` hop chain | Include all hop losses in the theorem `bound:` clause |
| **`E_LEAN_COST_MISMATCH`** | Error | Reduction runtime or oracle query count exceeds the declared adversary resource budget | Adjust reduction cost annotations or bound parameters |
| **`E_COMPLEX_BELOW_TARGET`** | Error (`⚠ BURNT (WEAK)`) | Valid proof, but concrete classical or quantum bit-security falls below `--target-bits` | Increase group/modulus/lattice parameters (`oven estimate --synthesize-params`) or tighten reduction |
| **`E_COMPLEX_TIGHTNESS_COLLAPSE`** | Error (`⚠ BURNT (WEAK)`) | Valid proof whose concrete bit-security collapses below `--target-bits` due to a non-tight reduction multiplier (`q_H`, `delta`, or forking loss) | Raise parameter sizes (`oven estimate --synthesize-params`), lower query/round budgets, or tighten the reduction |
| **`E_LEAN_TERMINATION_UNPROVED`** | Error | Unbounded `while`/`loop` lacks a `decreases` measure or proven Las Vegas termination bound at `L3` | Supply `decreases` measure or `@ expected_iters(...)` bound |
| **`E_LEAN_KERNEL_REJECT`** | Error (`🔥 BURNT`) | Lean 4 kernel rejected a generated proof term or certificate | Inspect Burnt Forensics trace; verify rewrite preconditions and coupling invariants |
| **`E_LEAN_AXIOM_AUDIT_FAIL`** | Error | Generated Lean proof depends on `sorryAx` or an unapproved axiom (`oven audit-axioms`) | Eliminate `sorry`/unapproved axioms; only `propext`, `Classical.choice`, `Quot.sound` are allowed |
| **`E_LEAN_LRAT_INVALID`** | Error | SAT UNSAT/S-box lower-bound LRAT proof failed independent verification | Re-run `--certify-lrat` or inspect solver output |
| **`E_LEAN_TOOLCHAIN_MISSING`** / **`E_LEAN_BUILD_FAILED`** / **`E_LEAN_ROOT_INVALID`** / **`E_LEAN_SPAWN_FAILED`** / **`E_LEAN_BRIDGE_ERROR`** | Error (Warning in `oven bake`) | Local Lean 4 runtime or `.olean` cache misconfigured. In `oven bake` this leaves the run uncertified (`◌ PROOFED`, exit `2` under `--strict`) rather than `🔥 BURNT`, since it says nothing about the protocol | Run `oven doctor` and `oven pantry install @pack/lean` |

---

## 4. Cryptanalysis, Protocol, ZK & ROS Findings (`E_BROKEN_*`, `E_LEGACY_*`, `E_PROTO_*`, `E_ZK_*`, `E_FS_*`, `E_NONCE_*`, `E_CA_*`, `BRK-*`)

| Code | Pillar | Meaning & Typical Trigger | Recommended Fix |
| :--- | :---: | :--- | :--- |
| **`E_BROKEN_PRIMITIVE`** | `bake` / `sym` | `oven bake` escalated a `Broken` primitive (`AES_ECB`, `MD5`, `SHA1`, `DES`, `RC4`, `TextbookRSA`, or classical ciphers) to `🔥 BURNT` (exit `5`) | Replace with a `SECURE` or `STANDARDIZED PQC` primitive from the [Stdlib Master Security Matrix](../stdlib/README.md) |
| **`E_LEGACY_PRIMITIVE_WEAK`** | `bake` / `sym` | `oven bake` escalated a deprecated `Legacy` primitive (`3DES`, `CBC_PKCS7`, `RSA_PKCS1v15`, `DSA_1024`) to `⚠ BURNT (WEAK)` (exit `4`) | Migrate to `AES-GCM`/`ChaCha20-Poly1305`, `SHA256`/`BLAKE3`, `Ed25519`/`ML-DSA`, or `MLKEM` |
| **`E_PROTO_REPLAY_FOUND`** | `proto` | Replaying a prior round's message is accepted by a receiver | Add monotonic round counter / session-ID binding and `verify r == last_round + 1` |
| **`E_PROTO_CONCURRENT_ROS`** | `ros` | `ConcurrentRosDetector` flagged a 3-move linear Schnorr-like protocol run with high concurrency (`@max_concurrency(> 1)`), vulnerable to Wagner/Benhamouda ROS forgery | Bind session transcript with Fiat-Shamir or use MuSig2-style multi-nonce commitments |
| **`E_FS_WEAK_TRANSCRIPT`** | `proto` / `zk` | Frozen Heart: Fiat-Shamir challenge hash omits public key, statement, CRS, or first-round commitment | Include domain tag + full public statement + all prover commitments via `transcript_encode(...)` |
| **`E_NONCE_REUSE`** | `proto` / `sym` | Nonce/ephemeral scalar reused across two encryptions or signatures (catastrophic for ECDSA/Schnorr/AES-GCM/OTP) | Sample fresh randomness per message (`<-$`) or derive deterministically via RFC 6979 / PRF |
| **`E_PROOF_SIM_FAIL`** | `proto` | Simulator output distribution diverges from real execution transcript | Fix simulator programming / extraction logic |
| **`E_ZK_UNCONSTRAINED_WITNESS`** | `zk` | `private:` witness wire never appears in any `require`/`verify`/`assert` constraint (dual-witness counterexample `w1 != w2`) | Constrain every private witness wire or remove unused witnesses |
| **`E_ZK_UNDERDETERMINED_SYSTEM`** | `zk` | Fewer independent constraint equations than private witness variables (`dof > 0`) | Add missing binding equations so witness is uniquely determined |
| **`E_ZK_OVERCONSTRAINED_INCONSISTENT`** | `zk` | Tier 1 sparse Gauss-Jordan RREF over `F_p` derived a contradiction (`0 == rhs mod p`), leaving no valid witness (completeness DoS bug) | Reconcile or remove conflicting `require` equations so honest witnesses satisfy all constraints |
| **`E_ZK_INPUT_RANK_DROP`** | `zk` | Tier 2 analysis found a public input assignment that zeros a private witness's multiplicative coefficient (e.g., `out * (inp - 5) == 0`), verified with concrete mod-`p` dual witnesses | Guard against zero-multiplier branches or constrain the witness unconditionally across all public inputs |
| **`E_ZK_QUADRATIC_MULTIROOT`** | `zk` | Tier 2 analysis found a quadratic constraint (`x * x == y`) admitting both `x` and `p - x` mod `p` without pinning a unique root, verified via dual witnesses | Add a sign, parity, or range constraint (`x < p / 2`) to pin a single canonical root |
| **`E_ZK_MISSING_RANGE_CHECK`** | `zk` | Baseline ZK soundness audit check (`oven attack --tui`) for unbounded amount/value arithmetic vulnerable to prime-field wrap-around (static detector emits `W_ZK_MISSING_RANGE_CHECK`) | Add explicit lower and upper range bounds on amount and balance witness wires |
| **`E_ZK_WEAK_NULLIFIER`** | `zk` | Baseline ZK soundness audit check (`oven attack --tui`) verifying that nullifiers bind both secret key material and note commitment with domain separation | Derive nullifiers via a domain-separated hash of the secret key and commitment |
| **`E_ZK_MERKLE_UNCHECKED`** | `zk` | Baseline ZK soundness audit check (`oven attack --tui`) verifying Merkle path membership against the public root | Constrain `merkle_verify(root, leaf, path)` inside `require:` before accepting the witness |
| **`E_CA_ATTACK_VERIFIED`** | `sym` / `nt` | Generic verified cryptanalysis attack re-executed successfully against `proofoven-eval` | See witness report and migrate to a `SECURE` or `STANDARDIZED PQC` primitive |
| **`E_DET_*` / `E_ATK_*` / `E_POLICY_*`** | Custom plugin | User-defined `detector` or `attack_model` rule fired (`--plugin <id>`) | Follow the plugin's declared `repair_hint` |
| **`BRK-19`** | `sym` (classical) | Verified Caesar cipher break (26-key exhaustive & frequency recovery) | Educational only; replace with `AES128`/`ChaCha20` (AEAD) |
| **`BRK-20`** | `sym` (classical) | Verified Vigenere / polyalphabetic break (Kasiski/Friedman + chi-squared recovery) | Educational only; replace with `AES128`/`ChaCha20` (AEAD) |
| **`BRK-21`** | `sym` (classical) | Verified monoalphabetic substitution / affine cipher break (frequency & hill-climbing recovery) | Educational only; replace with `AES128`/`ChaCha20` (AEAD) |
| **`BRK-ECB`** | `sym` | Verified ECB mode structural leakage / indistinguishable-plaintext violation (repeated blocks) | Replace ECB with authenticated mode (`AES-GCM`, `ChaCha20-Poly1305`, or `AES-CTR` + `HMAC_SHA256`) |
| **`BRK-RSA-GCD`** | `nt` (Mode B) | Verified RSA factoring via small/even factor, Fermat close primes, or shared prime across targets/moduli (product-tree batch-GCD); `p*q == n` independently re-verified | Regenerate independent random primes with a >=2048-bit modulus and never reuse primes across keys |
| **`BRK-RSA-POLLARD-PM1`** | `nt` (Mode B) | Verified RSA factor recovery via deterministic Pollard p-1 stages; `p*q == n` independently re-verified | Regenerate independent random primes; avoid smooth `p-1` or use >=2048-bit keys |
| **`BRK-RSA-WILLIAMS-PP1`** | `nt` (Mode B) | Verified RSA factor recovery via Williams p+1 Lucas-sequence stages; `p*q == n` independently re-verified | Regenerate independent random primes; avoid smooth `p+1` or use >=2048-bit keys |
| **`BRK-RSA-POLLARD-RHO`** | `nt` (Mode B) | Verified RSA factor recovery via deterministic Pollard rho/Brent cycle search; `p*q == n` independently re-verified | Use >=2048-bit keys with balanced random primes |
| **`BRK-RSA-ECM`** | `nt` (Mode B) | Verified RSA factor recovery via deterministic Montgomery/Suyama ECM curves; `p*q == n` independently re-verified | Use >=2048-bit keys; small or smooth-order primes are vulnerable to ECM |
| **`BRK-RSA-CFRAC`** | `nt` (Mode B) | Verified RSA factor recovery via deterministic CFRAC continued-fraction smooth relations and GF(2) parity dependency; `p*q == n` re-verified | Use >=2048-bit keys with large random primes; small/moderate moduli are vulnerable to CFRAC |
| **`BRK-RSA-SQUFOF`** | `nt` (Mode B) | Verified RSA factor recovery for <=64-bit moduli via deterministic Shanks SQUFOF square forms; `p*q == n` independently re-verified | Use >=2048-bit keys; small factors are trivially factorable |
| **`BRK-RSA-BONEH-DURFEE`** | `nt` (Mode B) | Verified RSA small-private-exponent recovery via Herrmann-May bivariate lattice reduction and delta sweep up to `N^0.292` (within deterministic lattice/budget limits); `p*q == n` and `e*d mod lcm` re-verified | Keep `d > N^0.292` and use standardized full-size private exponents |
| **`BRK-RSA-D-LEAK`** | `nt` (Mode B) | Verified RSA factor recovery from a supplied private exponent `d` (Miller splitting) or bounded partial-`d` MSB/LSB hint search; `p*q == n` and decryption probe re-verified | Never expose private exponent material or partial bits; rotate the key |
| **`BRK-RSA-CRT-EXPONENT-LEAK`** | `nt` (Mode B) | Verified RSA factor recovery from supplied `dp`/`dq` (or small-`e` partial hint via Coppersmith); `p*q == n` re-verified | Never expose CRT exponents or partial CRT bits; rotate the key |
| **`BRK-RSA-BELLCORE`** | `nt` (Mode B) | Verified RSA factor recovery from a faulty signature via `gcd(s_faulty^e - m, n)` (Bellcore CRT fault) | Use CRT fault countermeasures/verification and randomized padding; rotate the key |
| **`BRK-RSA-FRANKLIN-REITER`** | `nt` (Mode B) | Verified RSA related-message plaintext/factor recovery from ciphertexts with known linear relation (`e <= 16`) | Use randomized OAEP padding so related plaintexts do not expose polynomial relations |
| **`BRK-RSA-STEREOTYPED`** | `nt` (Mode B) | Verified RSA stereotyped/short-pad plaintext recovery via Coppersmith small-root search (`e <= 11`) | Use randomized OAEP/full-width padding and never encrypt stereotyped plaintexts with low `e` |
| **`BRK-RSA-WIENER`** | `nt` (Mode B) | Verified RSA small-private-exponent recovery (`d < (1/3) N^(1/4)`) via continued fractions; re-encryption/decryption checked | Keep `d > N^0.292` and use standard e = 65537 with independent primes |
| **`BRK-RSA-COPPERSMITH`** | `nt` (Mode B) | Verified partial-prime-bit recovery from supplied MSB/LSB hint of `p`; factor verified `p*q == n` | Use full-width random primes and never expose partial prime bits |
| **`BRK-RSA-COMMON-MODULUS`** | `nt` (Mode B) | Verified common-modulus RSA plaintext recovery via extended-GCD Bezout combination of two exponents (or exact small `m^g` root); `m^e1 == c1` and `m^e2 == c2` mod `n` re-checked | Never reuse the same RSA modulus with different exponents across identities; use distinct keys |
| **`BRK-RSA-HASTAD`** | `nt` (Mode B) | Verified Håstad broadcast recovery — plain CRT exact e-th root or affine linear-padded monic CRT + Coppersmith (`e <= 9`); `(a_i*m+b_i)^e mod n_i == c_i` re-checked | Use randomized OAEP/PSS padding, unique full-width moduli, and never broadcast affine-related plaintexts under low e |
| **`BRK-RSA-CRT`** | `nt` (Mode B) | Verified RSA private/CRT key inconsistency (2-prime or multi-prime `primes`): product mismatch, non-prime/duplicate factor, invalid `e*d`/`dp`/`dq`/`qinv`, or CRT/decryption round-trip mismatch | Regenerate key material consistently or reject the candidate key |
| **`BRK-DLP-SMALL`** | `nt` (Mode B) | Verified discrete log in a small/known-order subgroup via BSGS, Pohlig-Hellman, or memoryless Pollard-rho fallback; `g^x == h (mod p)` re-checked | Use a prime-order group of >=224 bits for elliptic curves or >=3072-bit field subgroup |
| **`BRK-ECDSA-HNP`** | `nt` (Mode B) | Verified ECDSA/Schnorr nonce reuse or hidden-number-problem key recovery from repeated nonces or leaked MSB/LSB nonce bits | Use fresh per-signature nonces (RFC 6979) and never leak nonce bits |
| **`BRK-LWE-LATTICE`** | `nt` (Mode B) | Verified small-secret LWE recovery via lattice reduction/Babai CVP; `A*s + e == b (mod q)` re-checked | Use standardized ML-KEM/ML-DSA parameter sets with proper noise/secret distributions |

---

## 5. Warnings & Security-Profile Guardrails (`W_*`)

| Code | Severity | Meaning & Typical Trigger | Recommended Fix |
| :--- | :---: | :--- | :--- |
| **`W_BROKEN_PRIMITIVE`** | Warning (Error in `--strict` / `L3`) | Imported or invoked a known-broken or educational primitive from `std.classical.*` or `std.legacy.*` (e.g., `Caesar`, `Vigenere`, `DES`, `MD5`, `SHA1`, `RC4`, `TextbookRSA`, `ECB`) in a production/protocol context | Replace with the recommended `SECURE` or `STANDARDIZED PQC` alternative from the [Stdlib Master Security Matrix](../stdlib/README.md) |
| **`W_LEGACY_PRIMITIVE`** | Warning | Imported or invoked a deprecated/legacy primitive from `std.legacy.*` (e.g., `3DES`, `CBC_PKCS7`, `RSA_PKCS1v15`, `DSA_1024`) | Migrate to `AES-GCM`/`ChaCha20-Poly1305`, `SHA256`/`SHA3_256`/`BLAKE3`, `Ed25519`/`ML-DSA`, or `MLKEM` |
| **`W_ZK_MISSING_RANGE_CHECK`** | Warning | Balance/amount-like private witness participates in field arithmetic without an explicit range bound (`<`, `<=`, `>=`) | Add explicit non-negativity and upper-bound constraints to prevent field wrap-around |
| **`W_ZK_UNBOUND_PUBLIC`** | Warning | Public input parameter in `zk_tx` / `@circuit` is never referenced in any constraint | Bind all public statement inputs (e.g., `recipient`, `root`) inside `require:` |
| **`W_MISSING_ZKP_VFY`** | Warning | Protocol receives a ZKP proof message `pi` without a matching `verify ZKP.verify(...)` statement | Add `verify ZKP.verify("domain", stmt, pi) else abort(...)` before using the message |
| **`W_KEY_OR_AUTH_BROKEN`** | Warning | Unauthenticated ciphertext or weak key-derivation / missing MAC verification detected | Use Encrypt-then-MAC (`HMAC_SHA256`) or an AEAD construction |
| **`W_SYM_WEAK_SBOX`** | Warning | Custom S-box has high differential uniformity or linear bias (weak cryptographic resistance) | Use an APN/AES-grade S-box (`diff <= 4/256`) or verify active S-box bounds via `--certify-lrat` |
| **`W_KEY_RSA_SMALL`** | Warning | Mode B RSA modulus is below policy minimum (`2048` bits by default) | Generate a new RSA keypair with modulus >= policy minimum (3072-bit recommended for long-term 128-bit security) |
| **`W_KEY_RSA_EVEN_E`** | Warning | Mode B RSA public exponent `e` is even; standard RSA requires odd coprime `e` | Use `e = 65537` and verify `gcd(e, lcm(p-1,q-1)) = 1` |
| **`W_KEY_CRT_INCONSISTENT`** | Warning | Mode B RSA private/CRT material fails consistency checks (`p*q`, primality, `e*d`, `dp/dq/qinv`, or CRT round-trip) | Regenerate consistent key material or reject the candidate key |
| **`W_KEY_ROCA_FINGERPRINT`** | Warning | Mode B RSA modulus matches the heuristic ROCA/Infineon RSALib subgroup fingerprint (not a proof of factorization) | Replace the key; Infineon RSALib-generated RSA keys are practically factorable (ROCA, CVE-2017-15361) |
| **`W_BIGO_MISMATCH`** | Warning | Empirical or static recurrence complexity disagrees with declared `@ Cost { ... }` annotation | Fix algorithm complexity or update `@ Cost` bound |
| **`W_GPU_FALLBACK_CPU`** | Warning | `--device gpu` or `@device(gpu)` requested, but no GPU adapter is present or routine is stateful/sequential | Informational; ProofOven transparently runs the bit-exact multi-threaded CPU kernel |
| **`W_ADMIT_HOP`** | Warning | Proof contains an open `by admit(...)` hop (results in `◐ PAR-BAKED` at L2) | Complete the hop proof before targeting `L3` |
| **`W_HCOEFF_VACUOUS_BOUND`** | Warning (`⚠ BURNT (WEAK)`) | An `h_coeff` hop has vacuous total bound `eps1 + eps2 >= 1.0` (clamped to `1.0`) | Tighten the bad-transcript collision bound or increase block/key size so `eps1 + eps2 << 1` |
| **`W_DRAFT_SKETCH`** | Warning | File contains `L0` `sketch` opaque placeholders | Replace `sketch` items with concrete definitions before `L1`–`L3` |
| **`W_UNUSED_ASSUMPTION`** | Warning | Assumption declared in `assuming ...` is never referenced by any proof hop | Remove unused assumption to tighten the theorem statement |
| **`W_AN_ENC_WITHOUT_MAC`** | Warning | Abadi–Needham Principle 5: protocol uses unauthenticated encryption (`AES_CTR`, `AES_CBC`) without a companion MAC or AEAD | Switch to AEAD (`AES_GCM` / `ChaCha20_Poly1305`) or add Encrypt-then-MAC (`HMAC_SHA256`), or opt out with `@allow(abadi_needham)` |
| **`W_AN_MISSING_IDENTITY`** | Warning | Abadi–Needham Principles 1 & 3: encrypted or signed protocol message omits explicit sender/responder principal identities | Include explicit principal identities inside the encrypted/signed payload, or opt out with `@allow(abadi_needham)` |
| **`W_AN_MISSING_FRESHNESS`** | Warning | Abadi–Needham Principle 4: session-key distribution or authentication message lacks a fresh nonce or timestamp | Bind a fresh nonce (`<-$`) or timestamp into the authenticated message, or opt out with `@allow(abadi_needham)` |
| **`W_CBCMAC_VARLEN`** | Warning | Raw CBC-MAC invoked over variable-length inputs (vulnerable to concatenation/length-extension forgery) | Replace with `CMAC_AES`, `HMAC_SHA256`, or prefix-length-encoded fixed-length framing |
| **`W_MOBILE_ON_HEAL_NO_REFRESH`** | Warning | `on_heal(...):` hook in a `threat: Mobile` protocol does not sample fresh randomness (`<-$`) or update/reshare secret state | Refresh secret material inside `on_heal` via `<-$` or proactive resharing so healed parties cannot retain stale state |
| **`W_COHORT_ZERO_THRESHOLD`** | Warning | A `cohort` declaration specifies `threshold: 0` (zero corrupted parties allowed) | Set a positive corruption threshold or remove the threshold clause if corruption is not modeled |

## Further Reading

- [NIST SP 800-131A Rev. 2 — Cryptographic Algorithm Transitions & Deprecations](https://csrc.nist.gov/pubs/sp/800/131/a/r2/final)
- [Benhamouda et al. — On the (In)security of ROS (ePrint 2020/945)](https://eprint.iacr.org/2020/945)
- [Trail of Bits — Frozen Heart (Weak Fiat-Shamir Vulnerabilities)](https://blog.trailofbits.com/2022/04/13/part-1-coordinated-disclosure-of-vulnerabilities-affecting-girault-bulletproofs-and-plonk/)
- [Picus — Under-Constrained ZK Circuit Verification](https://github.com/Veridise/Picus)
