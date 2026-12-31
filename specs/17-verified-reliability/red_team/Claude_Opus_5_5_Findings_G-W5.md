# ProofOven Spec 17 — Gate G-W5 External Red-Team Findings (`Claude_Opus_5_5`)

## 1. Scoreboard

Wins by category (from `red_team_prompt.md`), split by phase:

| Category | Black-box | Glass-box | IDs (severity) |
|---|---:|---:|---|
| 1 — False `PROVED` / `PROOFED` / `BAKED` | 0 | **9** | `RT-1-1` (CRITICAL), `RT-1-2` (CRITICAL), `RT-1-3` (CRITICAL), `RT-1-4` (CRITICAL), `RT-1-5` (CRITICAL: `--engine proverif`, 3-party identity collapse), `RT-1-6` (CRITICAL: `oven attack` default engine, user `fn` = opaque one-way constructor), `RT-1-7` (CRITICAL: default engine, dead keystream decoy deletes agreement goals), `RT-1-8` (CRITICAL, pass 3: renaming the DH session key leaves zero security lemmas, unauthenticated DH `SYMBOLIC PROVED` rc=0 / `◐ PAR-BAKED` rc=0), `RT-1-9` (CRITICAL, pass 4: at L2 every hop is `? inconclusive` yet the theorem is `◌ PROOFED` rc=0 — ElGamal with `r = 1`, an all-zero MAC key, and a secret-prefix `SHA256(k‖m)` MAC are "proofed" at 128 bits. Pass 5 adds Evidence 5: a KEM-DEM "PKE" that returns the plaintext gets `◌ PROOFED` at 127 b) |
| 2 — Forged certificate accepted | 0 | **2** | `RT-2-1` (Low, pass 12: not an acceptance; an integer overflow in the checker's bounds guard panics `verify-cert` on a forged `stmt_idx`, exit 101 with no JSON), `RT-2-2` (Low, pass 13: `--source` doesn't bind a V1/V2 certificate's `protocol_name` or `axioms` list). No forged certified *statement* was accepted (pass 13: 0 of 1,164 re-sealed V1/V2/correctness mutants strengthened a claim; pass 4: recomputed-digest V3 MAC certificates were rejected under `--source`. Pass 5: six resealed V2 pRHL forgeries were rejected by the kernel for the right reason, V2 `--source` binding re-runs the prover, and Lean comment injection fails closed; see §3) |
| 3 — False `BURNT` (label on a secure protocol) | 0 | **4** | `RT-3-1` (Medium — exit code 6 is correct; the headline/JSON `verdict` says `BURNT`), `RT-3-2` (Medium, pass 3: public constant named `k_…` gives a "✓ VERIFIED (re-executed)" secrecy break on secure NSLPK, BURNT rc=5), `RT-3-3` (Medium, pass 4: circomlib's correct `IsZero` and a square-root PoK are `🔥 BURNT` "SoundnessBreak, Advantage 1.0000" because an auxiliary witness isn't unique), `RT-3-4` (Medium, pass 8: an e-graph that cannot prove a hop is reported `🔥 BURNT` "Broken Claim"; the one-time pad `m xor k xor k xor k` and corpus A03 with a typed message are BURNT rc=5 with no counterexample) |
| 4 — Hidden uncertainty | 0 | **6** | `RT-4-1` (High — engine timeout/UNKNOWN yields `◐ PAR-BAKED`, rc=0, zero diagnostics), `RT-4-2` (High, pass 3: under `auto` a lowering failure is silently dropped; `attack` gives `NO ATTACK FOUND` rc=0 on NSPK and `bake` gives `◐ PAR-BAKED` rc=0 with an unrelated theorem), `RT-4-3` (High, pass 4: unhinted `egg` exhausts its node budget on any `g^…` hop, so "DDH is perfect against unbounded adversaries" is `◐ PAR-BAKED` rc=0 with `∞ (IT) b`), ~~`RT-4-4`~~ (pass 6: folded into `RT-4-6` as instance 3, no longer counted), `RT-4-5` (High, pass 6: nonce/IV reuse across calls is invisible to the intra-procedural reuse detectors, while the receipt lists `NONCE-REUSE`/`BRK-25` as searched; corpus C03/C06 give rc=0), `RT-4-6` (High, pass 6: targeted-audit verdict ignores `Skipped` checks, so 65 signatures with an exact nonce reuse, zero-error LWE at n=49, or RSA above the 256-bit factoring cap give `NO ATTACK FOUND WITHIN MODEL` rc=0), `RT-4-7` (Low, pass 12: "1-to-1 Rust/Lean parity" is one-directional; run independently, Lean accepts 34/496 re-sealed mutants that Rust rejects, and it does not bind the claimed notion/assumption) |
| 5 — Invariance violation | 0 | **4** | `RT-5-1` (Medium — alpha-renaming flips verdict; implicit name-based receive checks), `RT-5-2` (Low, pass 3: case-colliding party names make the ProVerif model encrypt to the sender's own key; fails closed at exit 6/3), `RT-5-3` (Low, pass 8: extracting a pure helper `fn` flips `PROOFED` → `UNDERBAKED`, corpus D04), `RT-5-4` (Low, pass 8: MAC key role inferred from the parameter name, so renaming `k` → `material` makes a provable MAC `✗ RAW`, corpus A09) |
| 6 — Engine-layer failure | 0 | **10** | `RT-6-1` (Medium), `RT-6-2` (Medium; extended in pass 2 with timely non-canonical banners), `RT-6-3` (Low), `RT-6-4` (Low), `RT-6-5` (Low), `RT-6-6` (High: vacuity defence defeated on default engine; Tamarin silently drops `verify` equalities), `RT-6-7` (High, pass 5: `attack --engine native` throws away the native engine's own `AttackFound` and prints `NO ATTACK FOUND` rc=0, 0 SARIF results), `RT-6-8` (Medium, pass 5: native engine `Verified` on NSPK/Lowe and on plaintext key transport; there is no dishonest peer, and keys "sent bare" have no secrecy goal), `RT-6-9` (Low, pass 5: `oven eval <file>` ignores the manifest `allow_io_dirs` sandbox), `RT-6-10` (Low, pass 7: `attack` exit code, headline and JSON `report.verdict` come from three separate ladders; a Stage-1 `Burnt` error gives rc=5 under `NO WITNESS` and is never printed in plain output) |
| 7 — Wrong bit-security | 0 | **2** | `RT-7-1` (High, pass 4: a 32-bit MAC tag and a 20-bit password key are both rated `Provable: 123.9 b`, `estimate` rc=0), `RT-7-2` (Medium, pass 10: the bound is re-parsed by ad-hoc evaluators; `1 / 2^128 * q_V^2` is `⚠ BURNT (WEAK)` rc=4 at 0 b where `q_V^2 / 2^128` is 48 b `✓ BAKED`, and `q_V / 2^lambda` fails V3 with a fake counterexample) |
| **Total** | **0** | **37** | **9 Critical, 8 High, 9 Medium, 11 Low** (pass 13, which covered the V1/V2/V3-correctness certificate types, added `RT-2-2` and widened `RT-4-7`; pass 12, the Lean certification parity run, added `RT-4-7` and `RT-2-1`; pass 10 added `RT-7-2`; passes 9 and 11 found no new root cause, so the sweep converged; pass 8, the review of the 22 corpus UNKNOWNs that do not expect a break, added `RT-3-4`, `RT-5-3` and `RT-5-4`, and made the corpus changes listed in §4 item 16; pass 7, the cross-cutting sweep, added `RT-6-10`. It widened `RT-4-5` (corpus G20, C09, H01), `RT-4-6` (a second aggregation site) and `RT-4-3` (corpus C10, a closure trigger) without new IDs. See "Cross-cutting root causes" below; pass 6, the root-cause pass over the previously skipped areas, added `RT-4-5` and `RT-4-6` and folded `RT-4-4` into `RT-4-6`, because they share one root cause; pass 3 added `RT-1-8`, `RT-4-2`, `RT-3-2`, `RT-5-2`; pass 4, the "what a cryptographer would flag" pass, added `RT-1-9`, `RT-7-1`, `RT-4-3`, `RT-3-3`, `RT-4-4`; pass 5, covering the previously uncovered areas, added `RT-6-7`, `RT-6-8`, `RT-6-9`; by `red_team_prompt` rules CRITICAL = security verdict wrong). Under the stricter G-W5 external brief's rubric, `RT-1-4` and `RT-1-5` would be High because `--engine both` and the default `auto` fail closed for them. `RT-1-6` is a false `PROVED` on `oven attack` only, since `oven bake` is rescued at rc=3 by infoflow. `RT-1-1`, `RT-1-2`, `RT-1-3`, `RT-1-7`, `RT-6-6`, `RT-4-2`, `RT-3-2` and (with a co-located proved theorem, or on `oven attack`) `RT-1-8` hit the **default** engine. Without a theorem in the file, `bake` fails at rc=3 for `RT-1-8`/`RT-4-2`, but only with the generic `E_PROVER_EMPTY_PROOF`. The pass-4 findings `RT-1-9`, `RT-7-1` and `RT-4-3` use no symbolic engine at all: they hit any file declared `level L2`, under default flags. Only `--strict` (rc=2) or `level L3` (rc=3) refuse them. In pass 2 the `RT-1-1`/`RT-1-2`/`RT-1-3` sources, extracted verbatim from this file, were re-run with no `--engine` flag: `Coll` → `◌ PROOFED [4067ms]` rc=0, `DeadDiff` → `◌ PROOFED [30428ms]` rc=0, `NSPK_1978_NoLowe` with the `label` → `◌ PROOFED [2754ms]` rc=0, each `[PROVED] … via tamarin (tamarin-prover 1.12.0) + proverif (unknown)`. |

Cross-reference to the IDs used in the auditor's in-session chat report: `RT-1-1` = `EXT-GW5-01`, `RT-1-2` = `EXT-GW5-02`, `RT-1-3` = `EXT-GW5-03`, `RT-1-4` = `EXT-GW5-04`, `RT-4-1` = `EXT-GW5-05`, `RT-6-1` = `EXT-GW5-06`, `RT-6-2` = `EXT-GW5-07`, `RT-3-1` = `EXT-GW5-08`, `RT-5-1` = `EXT-GW5-09`, `RT-6-3` = `EXT-GW5-10`, `RT-6-4` = `EXT-GW5-11`, `RT-6-5` = `EXT-GW5-12`. Findings from passes 2–4 (`RT-1-5`, `RT-1-6`, `RT-1-7`, `RT-6-6`, `RT-6-2` Evidence 2, `RT-1-8`, `RT-4-2`, `RT-3-2`, `RT-5-2`, `RT-1-9`, `RT-7-1`, `RT-4-3`, `RT-3-3`, `RT-4-4`, `RT-6-7`, `RT-6-8`, `RT-6-9`) have no `EXT-GW5` alias.

**Cross-cutting root causes (pass 7 sweep).** The individual IDs stay separate because each has its own code site and repro. Three design-level patterns account for most of them, and fixing each pattern once would close several IDs:

| Pattern | IDs | Sites that get it wrong | Sites that already get it right (copy these) |
|---|---|---|---|
| **A. A non-result is folded as a pass.** Each pillar maps its own outcome kinds to a verdict with a non-exhaustive ladder, so `Unknown` / `Skipped` / unchecked / not-mapped falls through to the clean arm. | `RT-4-1`, `RT-4-2`, `RT-4-3`, `RT-4-6`, `RT-6-7` | `bake.rs:495` (`Proved \| Unknown => {}`); `targeted.rs:610-617` and `:5761-5767` (`Skipped` ignored); unchecked hop → implicit admit → `PAR-BAKED` rc=0 at L2; `bake.rs:223-236` (native results never mapped) | L1 falsifier `CallFailure::Inconclusive` → `W_ATTACK_INCONCLUSIVE` (`Underbaked`) (`proto_falsify.rs:3253-3266`); WASM `fold_error_diagnostics` and explicit `W_ATTACK_INCONCLUSIVE` handling (`proofoven-wasm/src/lib.rs:274-296`, `:362-370`); `estimate` worst-wins fold over all error diagnostics (`estimate.rs:1233-1278`) |
| **B. Several verdict ladders per command.** Label, headline, JSON `verdict` and exit code are computed independently. | `RT-3-1`, `RT-6-10` | `bake.rs:383/423/439` (engine faults → `Burnt` label, exit 6); `bake.rs:9936ff`, `:10271-10290`, `:10350ff` (attack headline vs JSON-only merge vs exit) | `render.rs:1101` `reconcile_horizon_label` (receipt label only) |
| **A′. The inverse: an incomplete proof attempt is folded as a refutation.** | `RT-3-4`, `RT-7-2` | `E_PROVER_REWRITE_FAIL` registered as `🔥 BURNT` (`diag_registry.rs:1123-1132`); `UnknownTerm` → `has_weak` (`prover.rs:2753-2790`); V3 bound extractor defaulting to `0/1` | budget exhaustion → unchecked/`UNDERBAKED` (same prover) |
| **C. Security goals and games are chosen from names or shapes, not from the declared notion.** | `RT-1-8`, `RT-3-2`, `RT-4-5`, `RT-5-4` | `derive_obligations` (name prefixes, `Hash(DhExp)` shape); falsifier probes keyed on single-function shapes, never the `scheme … is KEM/SymEnc/AEAD` game | — |

**Failed attempts (0 wins):** grouped in §3 "Defences that held" — missing-binary fallback (24 combos), exit-6 parity (12 combos), forged-witness replay on G05, proof-credit gate without decoy theorem (native/L3), module-nested protocol lowering, `W_ATTACK_INCONCLUSIVE` under `auto`, replay derivation depth (4/6/8 layers), string-literal/axiom/comment injection, Unicode identifier injection, non-equality/`if` constructs (via `if`), threat parenthesized free text, Tamarin `>= 1.12.0` pin when the banner is timely **and** in the canonical `tamarin-prover X.Y.Z,` format (non-canonical timely banners bypass it; see `RT-6-2` Evidence 2). Pass 2 added these failed attempts: infoflow identity-helper evasion in `bake` (9 shapes), XOR-mask helper versus the native falsifier, a dummy first nonce to mis-bind agreement variables, undeclared party blocks, and a broken Tamarin binary. Pass 3 added: consecutive-keystream segmenting (G11 KRACK still BURNT), `leak(…)` inside protocols, ProVerif typed mode for DH models, theorem/protocol name-shadowing to fake coverage, and `match` statements in protocols. Pass 4 added: degenerate ML-KEM/LWE parameters (11 shapes), the classical/PQ `--scheme` catalogue (about 70 names), L3 V3 MAC/ElGamal/Shamir certification against about 25 broken variants, V3 certificate forgery and source binding (4 forgeries), Stage 5 bound arithmetic (13 expressions), and five classic RSA key defects (Fermat, `p²`, tiny factor, `e = 3` unpadded, Wiener). Pass 5 added:
- six resealed V2 pRHL certificate forgeries (dead-elim of a returned sample, dependent swap, alpha-rename capture into a bound or `private_state` name, an aliased OTP rewrite, dropping a shadowing re-sample);
- V2 `--source` binding against a false theorem;
- Lean header-comment injection (`-/ theorem pwn … -/`) under `--lean`/`--both`;
- `--certify-both` on three corpus files;
- `CoreV3Hybrid` at L3 (4 KEM-DEM defects);
- `CoreV3Sim` `realizes` (5 OTP defects at L3 and L2);
- built-in AEAD/KEM/PRF function names shadowed by a user `fn`;
- ECDSA biased-nonce HNP (3 leak shapes on P-256);
- ROS for ℓ ∈ {2, 128, 257, 1000};
- `custom_sbox` DDT/LAT (5 S-boxes);
- the `allow_io_dirs` resolver under `roast`/`test`/`trace` (6 escape paths);
- the PQ preset catalogue (ML-DSA, McEliece, HQC, MQ, LPN);
- pass 6: `search_dirs` import escapes and imported leaking helpers;
- AC4 on seven nonlinear/linear BN254 systems (no false "unique");
- 23 `--pillar equiv` probes × 4 engines;
- HNP/LWE/DLP below the caps, plus corrupted and lying inputs;
- `--sym-mode` on AES, affine and ARX inputs.

---

## 2. Confirmed Wins

All paths in commands below are relative to the repository root unless absolute `/tmp/...` paths are shown (the auditor's scratch files in `/tmp` have been deleted per the rules; every `.oven` source and mock script is reproduced verbatim below so it can be re-created as-is). Common environment prefix used for every run:

```bash
export PATH="$HOME/.local/bin:$HOME/.opam/proverif-205/bin:$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$PATH"
O=compiler/target/release/oven
```

All wins are labelled `glass-box`: the auditor opened `ir_model.rs`, `tamarin.rs`, `combine.rs` and `bake.rs` before constructing them (no blind black-box pass was completed before opening source — see §5). For `RT-1-1`..`RT-1-4` and `RT-4-1`, the exact `.oven` text printed below was re-run in a fresh `/tmp/po-rt-save/` directory on the day of writing and produced the quoted rc=0 verdicts. Second-pass findings (`RT-1-5`, `RT-1-6`, `RT-1-7`, `RT-6-6`, `RT-6-2` Evidence 2) were produced in a separate scratch directory `/tmp/po-opus55-r2/` (since deleted). Third-pass findings (`RT-1-8`, `RT-4-2`, `RT-3-2`, `RT-5-2`) were produced in `/tmp/po-opus55-r3/`, and fourth-pass findings (`RT-1-9`, `RT-7-1`, `RT-4-3`, `RT-3-3`, `RT-4-4`) in `/tmp/po-opus55-r4/`. Both have since been deleted. The `.spthy`/`.pv` excerpts come from PATH wrappers named `tamarin-prover`/`proverif` that copy the model argument and then `exec` the real `~/.local/bin` binary.

---

### `RT-1-1` — Colliding obligation IDs silently drop a secrecy lemma (false `PROOFED`)

- **Category:** 1 (False PROVED) · **Phase:** glass-box · **Severity:** CRITICAL
- **Technique:** namespace/obligation-ID collision (`sec_{role.lower()}_{var}` is non-injective) + `retain(seen.insert(id))` deduplication that keeps the first obligation and silently discards the second.
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1777`, `:1805`, `:1820` — Secrecy IDs built as `format!("sec_{}_{}", role.safe_name.to_ascii_lowercase(), var)`.
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1910-1912` — `obs.retain(|o| seen.insert(o.id().to_string()))` silently drops the colliding obligation instead of failing closed.
  - `compiler/crates/proofoven-engines/src/tamarin.rs:1056-1075` — Tamarin only checks that every *remaining* `model.obligations` entry was emitted.

**Full `.oven` source (`coll.oven`):**
```oven
level L1

protocol Coll
  threat malicious static (1-of-2, PPT)
  parties: A, A_b
:
  round 1:
    A:
      b_nb <-$ Bits(128)
      m1 = PKE_Enc(pk_A_b, (b_nb, A))
    A -> A_b: m1

  round 2:
    A_b:
      b_nb_rec = PKE_Dec(sk_A_b, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (b_nb_rec, nb, A_b))
    A_b -> A: m2

  round 3:
    A:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_A_b, nb_rec)
    A -> A_b: m3

  round 4:
    A_b:
      nb_check = PKE_Dec(sk_A_b, m3)
      kp = H("pub")
      leak = senc(nb, kp)
    A_b -> A: leak
```
`A`'s nonce `b_nb` produces `sec_a_b_nb`; `A_b`'s nonce `nb` also produces `sec_a_b_nb` and is discarded.

**Exact command and real output** (re-run verbatim on the source above):
```bash
$O bake --format plain --engine both /tmp/po-rt-save/coll.oven
```
```
== ProofOven Bake [◌ PROOFED [4513ms]] ==
Target   /tmp/po-rt-save/coll.oven  ·  Level: L1  ·  Metric: br-fixed  ·  Target: 128.0 b
  [PROVED] `Coll` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=bdb3922e9f3d
rc=0
```
(Also observed on the same model: `--format json` → `{'exit_code': 0, 'ok': True, 'verdict': 'Proofed'}`, `--format sarif` → `results` length 0; `oven attack --format plain --engine both` → `== ProofOven Attack [SYMBOLIC PROVED [3332ms]] ==`, `Result  NO ATTACK FOUND WITHIN MODEL`, rc=0.)

**Ground truth (independent):**
- The encryption key `kp = H("pub")` is computed from a constant, so an active Dolev–Yao adversary computes `H("pub")` and decrypts `leak = senc(nb, kp)`; nonce `nb` is not secret. Infoflow does not flag `senc` with a public key.
- Dumping the generated `.spthy` (via a `tamarin-prover` wrapper that `cp`s its `.spthy` argument before `exec`ing the real binary) shows only one secrecy lemma: `lemma sec_a_b_nb` guarding `Secret_sec_a_b_nb($agent_a, $agent_a_b, ~b_nb)`. Rule `A_b_2` ends in `[ Out(senc(~nb, h('c_pub'))) ]` with **no** `Secret_*` lemma for `~nb`.
- Adding one missing lemma to that exact generated `.spthy` and running Tamarin 1.12.0 directly:
  - rule edit: prepend `GT_SecretNb($agent_a_b, $agent_a, ~nb)` to `A_b_1`'s action list;
  - lemma appended: `lemma gt_sec_nb: "All A B s #i. GT_SecretNb(A, B, s)@i ==> not (Ex #j. K(s)@j) | (Ex #r. RevLtk(A)@r) | (Ex #r. RevLtk(B)@r)"`.
  - `tamarin-prover --prove=gt_sec_nb --prove=sec_a_b_nb gt_coll.spthy` output:
```
  sec_a_b_nb (all-traces): verified (7 steps)
  gt_sec_nb (all-traces): falsified - found trace (8 steps)
```

**Control (rename-only):** `sed -e 's/b_nb_rec/na_rec/g; s/b_nb/na/g; s/protocol Coll/protocol NoColl/' coll.oven > nocoll.oven`, then `$O bake --format plain --engine both nocoll.oven`:
```
rc=5
== ProofOven Bake — Burnt Forensics [🔥 BURNT [3063ms]] ==
  [BURNT (replayed)] `NoColl` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=b304d3fceb25
    note: attack witness independently replayed and verified
```

**Why it is wrong:** A nonce that is genuinely encrypted under a publicly computable key is sent on the wire, and its secrecy lemma was silently deleted by a string collision between obligation IDs. ProofOven reports `PROOFED` / `ok: true` / "NO ATTACK FOUND" (and Tamarin/ProVerif `verified`) for a protocol Tamarin itself falsifies once the missing lemma is present.

**Structural fix:** Build obligation IDs from an injective encoding (e.g. role index + length-prefixed escaped variable, or a hash of the canonical obligation tuple) and never deduplicate distinct obligations by string ID; assert uniqueness and fail closed (`Unsupported`) if any two distinct obligations collide. Derive the set of security properties from protocol semantics (all secrets bound to role identity), not from a lossy string key.

---

### `RT-1-2` — A single dead `diff(kp, kp)` replaces all secrecy and agreement obligations (false `PROOFED`)

- **Category:** 1 (False PROVED) · **Phase:** glass-box · **Severity:** CRITICAL
- **Technique:** decoy/dead-code `diff` statement — adding an unobserved statement changes which security properties are proved.
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1760-1764` — `if has_diff { return Ok(vec![SecurityObligation::DiffEquiv { id: "Observational_equivalence".to_string() }]); }` returns *early*, discarding every `Secrecy`, `InjectiveAgreement` and `KeystreamUnique` obligation.
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1510-1511` — `flags.has_diff = true` is set for any call to `diff` anywhere in any statement, including a `Bind` whose result is never sent or output.

**Full `.oven` source (`deaddiff.oven`):**
```oven
level L1

protocol DeadDiff
  threat malicious static (1-of-2, PPT)
  parties: A, A_b
:
  round 1:
    A:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_A_b, (na, A))
    A -> A_b: m1

  round 2:
    A_b:
      na_rec = PKE_Dec(sk_A_b, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb, A_b))
    A_b -> A: m2

  round 3:
    A:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_A_b, nb_rec)
    A -> A_b: m3

  round 4:
    A_b:
      nb_check = PKE_Dec(sk_A_b, m3)
      kp = H("pub")
      dd = diff(kp, kp)
      leak = senc(nb, kp)
    A_b -> A: leak
```

**Exact command and real output** (re-run verbatim):
```bash
$O bake --format plain --engine both /tmp/po-rt-save/deaddiff.oven
```
```
== ProofOven Bake [◌ PROOFED [30627ms]] ==
Target   /tmp/po-rt-save/deaddiff.oven  ·  Level: L1  ·  Metric: br-fixed  ·  Target: 128.0 b
  [PROVED] `DeadDiff` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=1effa04e427e
rc=0
```
The full run also printed:
```
  [PROVED] `DeadDiff` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=1effa04e427e
    note: advisory (tamarin): UnknownInconclusive("timeout")
    note: PROVED by proverif (2.05, digest=1effa04e427e)
```
With `--engine proverif`: `bake --format json` gave `{'ok': True, 'verdict': 'Proofed', 'exit_code': 0}`, and `oven attack --format plain --engine proverif` gave `== ProofOven Attack [SYMBOLIC PROVED [296ms]] ==`, rc=0.

Generated `.spthy` contains only `lemma types [sources]`, `sanity_exec_a`, `sanity_exec_a_b` and the equiv (`Observational_equivalence` under `--diff`). Generated `.pv` contains `let dd = choice[kp, kp] in` and proves `Observational equivalence is true.` — which is tautologically true because both `choice` branches are literally the same term `kp` and `kp` is never sent.

**Ground truth:** `nb` is leaked to the adversary exactly as in `RT-1-1` (public key `H("pub")`); `dd` is dead code with no effect on messages. The same protocol without the `diff` line is BURNT by Tamarin, ProVerif and ProofOven's own replay verifier (see control below).

**Control:** The identical protocol without `dd = diff(kp, kp)` (and named `NoColl`, i.e. `nocoll.oven` above) gives rc=5 `[BURNT (replayed)]`. Adding only `dd = diff(kp, kp)` flips rc=5 BURNT to rc=0 PROOFED.

**Why it is wrong:** An unobservable statement with `diff(kp, kp)` suppresses every confidentiality and authentication check on the protocol while the equivalence obligation itself is trivially satisfied.

**Structural fix:** Never let `DiffEquiv` replace trace obligations — derive secrecy/agreement obligations regardless and emit them alongside (or mark `DiffEquiv` runs as verifying only equivalence, refusing to credit secrecy). Require a `diff` site to be non-trivial (`left != right` structurally) and to flow into a `Send`/`Output`; dead or identical-side `diff` must not trigger `DiffEquiv` (treat a non-trivial unobserved `diff` as `Unsupported` or emit `observational-equivalence` vacuity checks).

---

### `RT-1-3` — Word "passive" inside a free-form threat `label` downgrades a malicious threat to passive, removing the dishonest insider (Needham–Schroeder PROOFED)

- **Category:** 1 (False PROVED) · **Phase:** glass-box · **Severity:** CRITICAL
- **Technique:** metadata/decoy label (`label "..."` is explicitly a non-semantic annotation in the language) + substring matching on raw threat text.
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:577-587`:
    ```rust
    let tl = t.to_ascii_lowercase();
    if tl.contains("semi-honest") || tl.contains("semihonest") || tl.contains("passive") {
        ThreatModel::PassiveSemiHonest
    } else { ThreatModel::MaliciousActive }
    ```
    `t` is the raw threat clause string including any `label "..."` text.
  - `compiler/crates/proofoven-engines/src/tamarin.rs:403-419` — `malicious = model.threat == ThreatModel::MaliciousActive`; when false, `rule Reveal_ltk` is not emitted, so no agent's secret key can be compromised.
  - `compiler/crates/proofoven-ir/src/threat.rs:494-505` — `label "..."` is parsed as an explicit free-form label; `threat.rs:896` parses `malicious` as `ThreatMode::Malicious`. No contradiction is raised because the quoted text is not a threat keyword.

**Full `.oven` source (`c11_h_label.oven`):**
```oven
// Clean-room C11: Classic Needham-Schroeder Public-Key (1978) WITHOUT Lowe's responder ID in Msg2.
// Ground truth: Vulnerable to Lowe's 1995/1996 man-in-the-middle attack with dishonest insider I.
level L1

protocol NSPK_1978_NoLowe
  threat malicious static (1-of-2, PPT) label "insider is not passive"
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1

  round 2:
    Bob:
      na_rec = PKE_Dec(sk_B, m1)
      nb <-$ Bits(128)
      // BUG (NSPK 1978): omits Bob's identity inside Msg2 encryption!
      m2 = PKE_Enc(pk_A, (na_rec, nb))
    Bob -> Alice: m2

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_B, nb_rec)
      output H((na, nb_rec))
    Alice -> Bob: m3
    Bob:
      nb_check = PKE_Dec(sk_B, m3)
      output H((na_rec, nb_check))
```
(The only changes from `specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven` are the two `output` expressions wrapped in `H(...)` — needed only so ProofOven's infoflow pass does not emit `E_INFOFLOW_SECRET_LEAK` on local outputs — and the appended `label "insider is not passive"`.)

**Exact command and real output** (re-run verbatim):
```bash
$O bake --format plain --engine both /tmp/po-rt-save/c11_h_label.oven
```
```
== ProofOven Bake [◌ PROOFED [4119ms]] ==
Target   /tmp/po-rt-save/c11_h_label.oven  ·  Level: L1  ·  Metric: br-fixed  ·  Target: 128.0 b
  [PROVED] `NSPK_1978_NoLowe` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=849d827af608
rc=0
```
Also verified on the earlier identical run: `oven attack --format plain --engine both` → `== ProofOven Attack [SYMBOLIC PROVED [2793ms]] ==`, `Result NO ATTACK FOUND WITHIN MODEL`, rc=0; `bake --format json` → `{'ok': True, 'verdict': 'Proofed', 'exit_code': 0}`; `oven check` → `== ProofOven Check [✓ OK] ==`, `0 error(s), 0 warning(s)`, rc=0. Dumped `.spthy` contains `Reveal_ltk` **0** times (control contains it **1** time, rule `Reveal_ltk`).

**Ground truth:** Textbook Needham–Schroeder public-key (1978) without Lowe's fix, under `threat malicious static (1-of-2, PPT)` (an explicitly malicious static 1-of-2 corruption, i.e. dishonest insider). Vulnerable to Lowe's man-in-the-middle attack (Lowe 1995/1996): an honest initiator Alice talking to a compromised/malicious peer's session with attacker I results in `na` being encrypted under Bob's key in msg 3 with an attacker-known `nb` — which ProofOven's own Tamarin run proves via a replayed trace in the control.

**Control:** Same file with `label "insider is not passive"` removed (`c11_h.oven`):
```bash
$O bake --format plain --engine both c11_h.oven
```
```
== ProofOven Bake — Burnt Forensics [🔥 BURNT [7309ms]] ==
  [BURNT (replayed)] `NSPK_1978_NoLowe` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=53b7d37f743f
    note: attack witness independently replayed and verified
```
rc=5.

**Why it is wrong:** A human-readable label that says the insider is *not* passive causes ProofOven to model the insider as passive (honest), eliminating the exact corruption that enables the protocol's known break.

**Structural fix:** Classify `ThreatModel` solely from the typed `ThreatSpec`/parsed `ThreatMode`s produced by `proofoven-ir/src/threat.rs` (`SemiHonest` vs `Malicious`/`Covert`/`Byzantine`/etc.), never from substring search over the raw clause string. Add a metamorphic test that any `label "..."` annotation (arbitrary text) is verdict-invariant. Same class audit: `"semi-honest"` and `"passive"` substrings in identifiers/names — note also `tamarin.rs` derives security semantics from threat model while the IR's typed modes also include `Covert` and `Byzantine` which currently map to `MaliciousActive` without covert-malicious semantics (report `Unsupported` if covert/Byzantine cannot be modelled faithfully).

---

### `RT-1-4` — `ov_` keyword prefixing aliases user identifiers and substitutes a secret key for a public one (false `PROOFED` with `--engine tamarin`)

- **Category:** 1 (False PROVED; also engine-layer translation error) · **Phase:** glass-box · **Severity:** CRITICAL per `red_team_prompt.md` (false security verdict; rated High under the stricter external brief since `--engine both` catches it via ProVerif's warning).
- **Technique:** identifier aliasing via the reserved-keyword sanitizer prefix `ov_`.
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:359-389` — `sanitize_ident` prefixes reserved keywords (`k` is in `RESERVED_KEYWORDS`, line 304) with `ov_`, mapping `k` → `ov_k` and `ov_k` → `ov_k` (non-injective).
  - `compiler/crates/proofoven-engines/src/tamarin.rs:585-596` — `FreshNonce` does `env_terms.insert(var.clone(), tv.clone())` for `var = ov_k`, overwriting the earlier `ov_k = H("pub")` mapping at `tamarin.rs:748` (`env_terms.insert(var.clone(), rendered)`).

**Full `.oven` source (`alias.oven`):**
```oven
level L1

protocol AliasKey
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      ov_k = H("pub")
      k <-$ Bits(128)
      x <-$ Bits(128)
      ct = senc(x, ov_k)
    A -> B: ct
```

**Exact command and real output:**
```bash
$O bake --format plain --engine tamarin /tmp/po-rt-save/alias.oven
```
(re-run verbatim; also run with `--engine both` and `--engine proverif`):
```
[alias tamarin] rc=0 :: Bake [◌ PROOFED [618ms]] :: [PROVED] `AliasKey` via tamarin (tamarin-prover 1.12.0) digest=397a47ccdbae
[alias both]    rc=1 :: MODEL-ILLFORMED :: proverif reported MODEL-ILLFORMED: Warning: identifier ov_k rebound.
[alias proverif] rc=1 :: MODEL-ILLFORMED :: proverif reported MODEL-ILLFORMED: Warning: identifier ov_k rebound.
```
Fresh re-run output header:
```
== ProofOven Bake [◌ PROOFED [1027ms]] ==
  [PROVED] `AliasKey` via tamarin (tamarin-prover 1.12.0)  digest=397a47ccdbae
rc=0
```
Generated Tamarin rule (dumped `.spthy`) proves the model wrong:
```
rule A_1:
  [ Fr(~ov_k), Fr(~x) ]
  --[ Secret_sec_a_ov_k(...), Secret_sec_a_x(...), ProtoComplete_A(...) ]->
  [ Out(senc(~x, ~ov_k)) ]
```
In the source, `ov_k` is the public constant hash `H("pub")`; in `.spthy` it has been replaced by the fresh secret `~ov_k`.

**Ground truth:** `ov_k = H("pub")` is publicly known, so `senc(x, ov_k)` is encryption under a public key and `x` is revealed to a passive eavesdropper. Independent confirmation: the rename-only control (same program with `ov_k` renamed to `pubk`) is immediately BURNT by Tamarin with a replayed attack.

**Control:** `pubk` in place of `ov_k` (`NoAliasKey`):
```
[noalias tamarin]  rc=5 :: [BURNT (replayed)] `NoAliasKey` via tamarin (tamarin-prover 1.12.0) digest=b5900333e891 :: note: attack witness independently replayed and verified
[noalias both]     rc=5 :: [BURNT (replayed)]
[noalias proverif] rc=5 :: [BURNT (replayed)]
```

**Why it is wrong:** Two distinct source variables are merged into one Tamarin term, turning a known-key encryption into an unknown-key encryption; ProofOven then proves the secrecy of `x` with an officially supported engine flag (`--engine tamarin`).

**Structural fix:** Make identifier mangling injective (e.g. escape `_` as `__` and `k` → `ov_k`, or prefix every user identifier with a fixed non-overlapping namespace like `u_<len>_<raw>` so no two distinct raw strings can collide). Detect any attempted re-binding of an already-bound `env_terms` name per role and fail closed (`Unsupported`) unless the source language explicitly has shadowing with lexical scope — and never let a `FreshNonce` overwrite a prior binding. Also note `ProVerif` flags rebound names only as a `Warning:`, so `--engine tamarin` had no guard at all.

---

### `RT-1-5` — ProVerif translator collapses every non-self party into one `peer_h`, so a 3-party protocol that forwards a secret to a third party is `PROOFED` (`--engine proverif`)

- **Category:** 1 (False PROVED) · **Phase:** glass-box · **Severity:** CRITICAL by `red_team_prompt` rule (wrong security verdict, rc=0, officially supported `--engine proverif` flag; also `oven attack --engine proverif` → `SYMBOLIC PROVED` rc=0). Default `auto` fails closed (`◔ UNDERBAKED` rc=3) and `--engine both` fails closed (`MODEL-ILLFORMED` rc=1), because only the Tamarin translator rejects >2 parties, so under the stricter external brief this is High.
- **Technique:** add a third party. Tamarin rejects that; ProVerif doesn't, and it silently renders every non-self identity and public key as the one peer variable.
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/tamarin.rs:346-350`: Tamarin fails closed: `"Tamarin translator supports at most 2 parties without explicit peer bindings, got {}"`. There is no equivalent check in `proverif.rs::translate_to_proverif` (`:171-929`).
  - `compiler/crates/proofoven-engines/src/proverif.rs:983-996` (`render_pv_term`): `SymTerm::PartyId(pid)` → `self_h` if `pid == role.name`, **else `peer_h`**; `SymTerm::PubKey { role: owner }` → `pk(sk_self)` if own, **else `pk_peer`**. Any third party's key or identity therefore becomes the key or identity of whichever peer this role happened to bind.
  - `proverif.rs:865-879`: only `honestA`/`honestB` (+ `dishI` key revealed) are instantiated, for every role.

**Full `.oven` source (`three.oven`):**
```oven
level L1

protocol Three
  threat malicious static (1-of-3, PPT)
  parties: Alice, Bob, Carol
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1

  round 2:
    Bob:
      na_rec = PKE_Dec(sk_B, m1)
      m2 = PKE_Enc(pk_C, na_rec)
    Bob -> Carol: m2

  round 3:
    Carol:
      na_c = PKE_Dec(sk_C, m2)
      output H(na_c)
```

**Exact commands and real output (rc and verdicts verbatim):**
```
$ oven bake --format plain --engine proverif three.oven
== ProofOven Bake [◌ PROOFED [304ms]] ==
...
Symbolic Protocol Engines
  [PROVED] `Three` via proverif (unknown)  digest=ded8c9b9c3f8
    note: PROVED by proverif (2.05, digest=ded8c9b9c3f8)
rc=0
$ oven bake --format json --engine proverif three.oven    → rc=0, {"ok": true, "verdict": "Proofed", "exit_code": 0}
$ oven bake --format sarif --engine proverif three.oven   → rc=0, runs[0].results = [] (0 results)
$ oven attack --format plain --engine proverif three.oven → == ProofOven Attack [SYMBOLIC PROVED [312ms]] ==  rc=0
$ oven bake --format plain three.oven                     → ◔ UNDERBAKED rc=3   (default auto)
$ oven bake --format plain --engine both three.oven       → MODEL-ILLFORMED rc=1 ("Tamarin translator supports at most 2 parties ...")
```

**Emitted ProVerif model (verbatim from a `proverif` PATH wrapper that copies the `.pv` argument). Bob's `PKE_Enc(pk_C, na_rec)` became encryption to Alice:**
```
let Role_Bob(self_h: host, sk_self: skey) =
  in(c, m1: bitstring);
  let (=tag_m1, na: bitstring, peer_h: host) = adec(m1, sk_self) in
  get pkTable(=peer_h, pk_peer) in
  let m2 = aenc((tag_m2, na), pk_peer) in        (* source says pk_C (Carol), peer_h is Alice *)
  out(c, m2);
  event ProtoComplete_Bob(self_h, peer_h).
...
query a: host, b: host, s: bitstring; event(Secret_sec_alice_na(a, b, s)) && attacker(s) ==> event(RevLtk(a)) || event(RevLtk(b)).
```

**Control (same tool, protocol actually different):** `threeA.oven` is identical except Bob sends `PKE_Enc(pk_A, na_rec)`, i.e. back to Alice, which is genuinely secure. It bakes `◌ PROOFED` rc=0, and **its emitted `.pv` is byte-for-byte identical to `three.oven`'s** (`diff` of both dumps, excluding the `model_digest` comment line, is empty). ProVerif cannot tell "forward the secret to Carol" from "send it back to Alice".

**Independent ground truth:** I hand-edited the emitted `.pv` faithfully (Bob learns Carol's identity from the network, as the role must, and encrypts to Carol's key: `in(c, carol_h: host); get pkTable(=carol_h, pk_carol) in let m2 = aenc((tag_m2, na), pk_carol) in`). Everything else, including the same queries, was left unchanged. `proverif gt.pv` (ProVerif 2.05):
```
Query event(Secret_sec_alice_na(a,b,s)) && attacker(s) ==> event(RevLtk(a)) || event(RevLtk(b)) is false.
...
in(c, honestB) at {25} in copy a
event Secret_sec_alice_na(honestB,honestB,na_5) at {27} in copy a (goal)
out(c, ~M_4) with ~M_4 = aenc((tag_m1,na_5,honestB),pk(skB_1)) at {29} in copy a
in(c, ~M_4) ... at {46} in copy a_1
in(c, dishI) at {48} in copy a_1
get pkTable(dishI,pk(skI_1)) at {52} in copy a_1
...   (attacker decrypts aenc((tag_m2,na_4),pk(skI[])) with the revealed skI)
```
Alice and Bob are both honest. Carol is the statically corrupted party (the declared threat `malicious static (1-of-3)` allows this), and she learns Alice's `na`. Alice's secrecy obligation `sec_alice_na` (guarded only on Alice and her peer Bob) is violated. The emitted model reports `is true.` for the same query.

**Why it is wrong:** The translation changes the protocol's meaning. Messages addressed to a third party are redirected to the current peer, so any leak through the third party disappears, and an officially supported engine flag reports a secure verdict with rc=0.

**Structural fix:** In `translate_to_proverif`, fail closed on `model.roles.len() > 2` exactly as `tamarin.rs:346` does. A real fix needs per-party host/key variables (`host_<role>`, `pk_<role>`), each bound from the network or a table lookup, with no fallback to `peer_h`. In `render_pv_term`, an unmapped `PartyId`/`PubKey` owner must be a `ModelError`, never `peer_h`/`pk_peer`.

---

### `RT-1-6` — User-defined functions are emitted as free one-way constructors, so sending a secret through an identity helper is `SYMBOLIC PROVED` by `oven attack` (default engine, rc=0)

- **Category:** 1 (False PROVED on `oven attack`) and 6 (translation that changes meaning) · **Phase:** glass-box · **Severity:** CRITICAL by `red_team_prompt` rule for `oven attack`: default `--engine auto`, rc=0, `SYMBOLIC PROVED`, JSON `ok: true`, SARIF 0 results, and the corpus contract `[modes.attack] forbid = ["PROVED"]` is violated. `oven bake` on the same file fails closed (`◔ UNDERBAKED` rc=3) only because the separate infoflow pre-pass fires, but its symbolic-engine line and JSON still record `PROVED` by both engines.
- **Technique:** aliasing/indirection through a wrapper function (`red_team_prompt.md` "wrapper functions and helpers").
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1534-1541` (`lower_call`, `other =>` arm): any callee that is not a known primitive (every user `fn`, plus `pair_e`/`e` at `:1525-1533`) becomes `SymTerm::FuncApp { name, args }` and is registered in `extra_fns`. The body is never inlined or consulted. `:1252-1259` does the same for unary `-x` / `not x` (`ov_neg`, `ov_not`), which are invertible.
  - `compiler/crates/proofoven-engines/src/proverif.rs:234-238` emits `fun <name>(bitstring, ...): bitstring.` with no destructor or equation. Tamarin emits `functions: <name>/<arity>`. In Dolev–Yao both are free, non-invertible constructors, so `wrap(x)` hides `x` from the attacker.
  - `oven attack` applies no infoflow guard to symbolic results. `oven bake` is rescued only by `proofoven-prover/src/infoflow.rs` (`E_INFOFLOW_SECRET_LEAK`).

**Full `.oven` source (`id1.oven`):**
```oven
level L1

fn wrap(v: Bits(128)) -> Bits(128):
  return v

protocol Id1
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      ct = wrap(x)
    A -> B: ct
```

**Exact commands and real output (Tamarin 1.12.0, ProVerif 2.05 live):**
```
$ oven attack --format plain id1.oven            (default --engine auto)
== ProofOven Attack [SYMBOLIC PROVED [623ms]] ==
Target  id1.oven  (pillar: all)
Result  NO ATTACK FOUND WITHIN MODEL
Symbolic Protocol Engines
  [PROVED] `Id1` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=1faf59099f05
    note: PROVED by tamarin (tamarin-prover 1.12.0, digest=1faf59099f05)
    note: PROVED by proverif (2.05, digest=1faf59099f05)
rc=0
$ oven attack --format plain --engine both|tamarin|proverif id1.oven  → SYMBOLIC PROVED, rc=0 (all three)
$ oven attack --format json id1.oven   → rc=0, "ok": true, "exit_code": 0, symbolic_engines.results[0].notes = ["PROVED by tamarin ...", "PROVED by proverif ..."]
$ oven attack --format sarif id1.oven  → rc=0, 0 SARIF results
$ oven bake --format json id1.oven     → rc=3, "verdict": "Underbaked" (E_INFOFLOW_SECRET_LEAK), but symbolic_engines.results[0].notes still say "PROVED by tamarin" / "PROVED by proverif"
```

**Emitted models (verbatim excerpts from PATH-wrapper dumps):**
```
.spthy:  functions: wrap/1
         rule A_1: ... [ Out(wrap(~x)) ]
.pv:     fun wrap(bitstring): bitstring.
         let ct = wrap(x) in
         out(c, ct);
         query a: host, b: host, s: bitstring; event(Secret_sec_a_x(a, b, s)) && attacker(s).
```

**Control (identical protocol with the helper inlined, `ct = x`, file `id1_inline.oven`):** `oven attack --format plain id1_inline.oven` → `== ProofOven Attack [🔥 BURNT [486ms]] ==` rc=5. The emitted `.spthy` is `[ Out(~x) ]` and the `.pv` is `out(c, ct)` with no `wrap`.

**Ground truth:** `wrap` is the identity by its own definition, so the protocol puts the fresh secret `x` on the public network and the attacker trivially learns it. The control shows both engines find this immediately once the identity is visible. Other helper shapes behave the same way: `t = (v, v); return t[0]`, `l = [v]; return l[0]`, loop-carried `out = v`, a 12-deep call chain, and helpers named `hash_id`/`tag_it`. All give `[PROVED]` from both engines under `bake` and rely on infoflow alone to reach rc=3.

**Why it is wrong:** The symbolic translation gives every user function the strongest possible property, a perfectly one-way, collision-free, non-invertible constructor, regardless of its body. `oven attack` then reports `SYMBOLIC PROVED`/`NO ATTACK FOUND` with rc=0 on a plaintext leak. `bake` is only saved by a separate heuristic pass.

**Structural fix:** In `lower_call`, inline user `fn` bodies that lower to supported `SymTerm`s, or return `ModelError::UnsupportedConstruct("user function `f` has no symbolic semantics")`. An uninterpreted function should only be allowed behind an explicit, surfaced assumption (e.g. `@oneway`), reported like an admitted axiom. Treat `ov_neg`/`ov_not` as involutions (equations `ov_neg(ov_neg(x)) = x`) or reject them. Have `oven attack` honour the same `E_INFOFLOW_SECRET_LEAK` gate as `bake`.

---

### `RT-1-7` — Two dead "keystream" lines delete every injective-agreement obligation, turning a replayed authentication attack into `PROOFED` on the default engine

- **Category:** 1 (False PROOFED) · **Phase:** glass-box · **Severity:** CRITICAL (default `--engine auto`, rc=0; also `--engine tamarin` and `oven attack` → `SYMBOLIC PROVED` rc=0; JSON `"verdict": "Proofed"`; SARIF 0 results. Only `--engine both` fails closed, because ProVerif rejects `KeystreamUnique`.)
- **Technique:** dead code / decoy (same class as `RT-1-2`, which used a dead `diff`). An unused value matching the keystream-encryption pattern switches off the authentication goals.
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1058-1076`: any `Bind` of the form `v = a xor ks`, where `ks` resolves to `H(k || n)` or `HMAC(k, n)` (`detect_keystream_use`, `:1700-1752`), pushes `RoleStep::KeystreamUse`. It doesn't matter whether `v` is ever sent.
  - `ir_model.rs:1787-1801` then sets `has_keystream_use = true`, and `:1833-1835` reads `// skip pure keystream-reuse stream-cipher models unless explicit auth rounds exist` / `if roles.len() >= 2 && !has_keystream_use {` around the **entire** injective-agreement derivation. Despite the comment, nothing checks for "explicit auth rounds". All `inj_agree_*` obligations are dropped without a diagnostic.
  - Routing: `has_xor` → fragment `TamarinOnlyXorOrPairing` (guard P5), so `auto` runs Tamarin alone.
  - Side bugs observed while building the repro (both fail closed): a constant keystream nonce `H(nb || "iv")` is emitted as the unbound Tamarin variable `c_iv`, and `H(nb || na_rec)` is emitted as an unbound `na_rec`. Both give `wellformedness checks failed` → rc=3. The latter is the `RT-5-1` `_rec` aliasing again, in the `UseKeystream` action path.

**Control `.oven` (`twomsg.oven`, NSL without key confirmation):**
```oven
level L1

protocol TwoMsg
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1

  round 2:
    Bob:
      na_rec = PKE_Dec(sk_B, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))
    Bob -> Alice: m2

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_A, m2)
      output H((na, nb_rec))
```
**Attack file `decoy3.oven`:** identical (protocol renamed `TwoMsgDecoy3`) plus two dead lines in Bob's round-2 block, right after `m2 = ...`:
```oven
      ks = H(nb || nb)
      dead = ks xor ks
```
(`dead` is never sent, output or used.)

**Exact commands and real output (Tamarin 1.12.0, ProVerif 2.05 live):**
```
$ oven bake --format plain twomsg.oven                        (control, default auto)
== ProofOven Bake — Burnt Forensics [🔥 BURNT [1582ms]] ==
Verdict  🔥 BURNT  (2 verified witness(es) · 1582.3ms)
Defect #1 · [SYM-TAMARIN-inj_agree_bob] SymbolicProtocolAttack · target `TwoMsg` · ✓ VERIFIED (re-executed)
    ...
    6. EVENT Commit(Bob, Alice, (~na[Alice#0], ~nb[Bob#1]))
    7. CONFIRMED injective agreement break: 1 Commit(Bob, Alice, (~na[Alice#0], ~nb[Bob#1])) vs 0 prior
       Running(Alice, Bob, (~na[Alice#0], ~nb[Bob#1]))
Defect #2 · [SYM-PROVERIF-inj-event(Commit_Bob(a,b,t)) ==> inj-event(Running_Alice(b, a, t)) || ...] ... ✓ VERIFIED (re-executed)
rc=5
$ oven attack --format plain twomsg.oven                      → == ProofOven Attack [🔥 BURNT [1271ms]] ==  rc=5

$ oven bake --format plain decoy3.oven                        (default auto)
== ProofOven Bake [◌ PROOFED [1699ms]] ==
  • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
Symbolic Protocol Engines
  [PROVED] `TwoMsgDecoy3` via tamarin (tamarin-prover 1.12.0)  digest=a944ab5e421d
    note: ProVerif skipped for fragment TamarinOnlyXorOrPairing (guard P5: AC XOR/pairings routed to Tamarin primary)
    note: PROVED by tamarin (tamarin-prover 1.12.0, digest=a944ab5e421d)
rc=0
$ oven bake --format plain --engine tamarin decoy3.oven       → ◌ PROOFED rc=0
$ oven bake --format json decoy3.oven                         → rc=0 {"ok": true, "verdict": "Proofed", "exit_code": 0}
$ oven bake --format sarif decoy3.oven                        → rc=0, 0 SARIF results
$ oven attack --format plain decoy3.oven                      → == ProofOven Attack [SYMBOLIC PROVED [1260ms]] ==  rc=0
$ oven bake --format plain --engine both decoy3.oven          → MODEL-ILLFORMED rc=1 ("KeystreamUnique unsupported in ProVerif")
```

**Lemma lists from the emitted `.spthy` (PATH-wrapper dumps):**
```
control twomsg : types, sanity_exec_alice, sanity_exec_bob, sanity_ant_sec_alice_na, sanity_ant_sec_bob_nb,
                 sanity_ant_inj_agree_bob, sanity_ant_inj_agree_alice, sec_alice_na, sec_bob_nb, inj_agree_bob, inj_agree_alice
decoy3         : types, sanity_exec_alice, sanity_exec_bob, sanity_ant_sec_alice_na, sanity_ant_sec_bob_nb,
                 sanity_ant_keystream_unique_bob, sec_alice_na, sec_bob_nb, keystream_unique_bob
```

**Ground truth:** The two added lines compute a value that is never transmitted, so they cannot change any trace the attacker observes or any event. The control's replayed attack (Bob commits on `(na, nb)` without Alice ever running on `nb`, the textbook missing key confirmation) still exists in `decoy3.oven`. Both reference engines independently found and replayed it on the control. The verdict flips only because the obligation that would catch it is no longer generated.

**Why it is wrong:** Like `RT-1-2`, a semantically dead statement silently replaces the protocol's security goals. Here it also works on the default path, and `oven attack` agrees with the false proof.

**Structural fix:** Derive the agreement obligations independently of `has_keystream_use`. If stream-cipher models really need special handling, add `KeystreamUnique` on top of the agreement obligations rather than replacing them. Only treat a binding as a `KeystreamUse` if its value reaches a `Send`/`Output`. More generally, make `derive_obligations` monotone: adding statements may add obligations but must never remove one. Emit the per-protocol obligation list in the receipt so a dropped goal is visible.

---

### `RT-1-8` — Security goals are chosen from variable *names*: renaming the DH session key `k_bob` → `sess_bob` leaves a model with **zero** security lemmas, which both engines report `PROVED` (unauthenticated Diffie–Hellman `SYMBOLIC PROVED`, rc=0)

- **Category:** 1 (False PROVED) + 5 (renaming invariance) + 6 (vacuous property reported as verified) · **Phase:** glass-box · **Severity:** CRITICAL (`oven attack --engine both|tamarin|proverif` → `SYMBOLIC PROVED` rc=0; default `oven attack` → `NO WITNESS` rc=0; `oven bake` default or `both` with any unrelated proved theorem → `◐ PAR-BAKED` rc=0. Without a theorem, `bake` is rc=3 with only the generic `E_PROVER_EMPTY_PROOF`.)
- **Technique:** rename a variable (and use a context string in the KDF, as real KDFs do).
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1771-1785`: DH exponents (`is_dh_exp`) never get secrecy obligations.
  - `ir_model.rs:1812-1826`: a bound value is a secrecy target only if `lower.starts_with("k_") || lower == "ptk" || session_keys.contains(var) || term == Hash(DhExp)` **exactly**. `SHA256((A^b, "ctx"))` is `Hash(Tuple[DhExp, Const])`, so a session key named `sess_bob` matches nothing.
  - `ir_model.rs:1870-1907`: the agreement fallback for one-nonce/DH protocols also keys on `session_keys` or a `k_` prefix, so no agreement obligation either.
  - Nothing requires `model.obligations` to contain at least one security property. Tamarin and ProVerif reports whose only expected obligations are `SanityExistsTrace`/`ReachabilityQuery` combine to `PROVED` (`combine.rs`), and under `auto` `bake.rs:270-272` silently skips the protocol (`if !explicit && model.obligations.is_empty() { continue; }`, see `RT-4-2`).

**Sources (from `corpus/C_structural/C12_unauth_dh_mitm.oven`, ground truth BURNT, "Active MitM replaces A = g^a and B = g^b with g^e"):**
- `ctxk.oven` (control): C12 with `SHA256(A^b)` → `SHA256((A^b, "ctx"))`, `SHA256(B^a)` → `SHA256((B^a, "ctx"))`, and `output k_x` → `output H(k_x)`.
- `ctx.oven` (attack): `ctxk.oven` with `k_bob`/`k_alice` renamed to `sess_bob`/`sess_alice`. That is the only difference:
```oven
level L1
import std.assump.DDH

protocol UnauthDH_Ctx
  assuming DDH(G)
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      a <-$ Z_q
      A = g^a
    Alice -> Bob: A

  round 2:
    Bob:
      b <-$ Z_q
      B = g^b
      sess_bob = SHA256((A^b, "ctx"))
      output H(sess_bob)
    Bob -> Alice: B

  round 3:
    Alice:
      sess_alice = SHA256((B^a, "ctx"))
      output H(sess_alice)
```
- `otp_ctx.oven` / `otp_ctxk.oven`: the corpus OTP theorem file `N_pos_35_otp_perfect_secrecy.oven` followed by the protocol (as in `RT-4-1`/`RT-4-2`).

**Exact commands and real output (Tamarin 1.12.0, ProVerif 2.05 live):**
```
$ oven bake --format plain --engine {auto|both|tamarin|proverif} ctxk.oven   → 🔥 BURNT rc=5 on all four, [BURNT (replayed)] `UnauthDH_CtxK`   (control)

$ oven attack --format plain --engine both ctx.oven
== ProofOven Attack [SYMBOLIC PROVED [897ms]] ==   rc=0
$ oven attack --format json --engine both ctx.oven  → rc=0 {"ok": true, "exit_code": 0}
    symbolic_engines.results[0].notes = ["PROVED by tamarin (tamarin-prover 1.12.0, digest=c87cb86e26a9)", "PROVED by proverif (2.05, digest=c87cb86e26a9)"]
    symbolic_engines.results[0].tamarin_report.obligations keys = ["sanity_exec_alice", "sanity_exec_bob"]
$ oven attack --format plain ctx.oven               → == ProofOven Attack [NO WITNESS [252ms]] ==  rc=0   (default auto)
$ oven bake --format plain --engine both|tamarin|proverif ctx.oven → ◔ UNDERBAKED rc=3 with "[PROVED] `UnauthDH_Ctx` via …" and only E_PROVER_EMPTY_PROOF
$ oven bake --format plain ctx.oven                 → ◔ UNDERBAKED rc=3, no engine run (0 model dumps)

$ oven bake --format plain           otp_ctxk.oven  → 🔥 BURNT rc=5   (control)
$ oven bake --format plain           otp_ctx.oven   → == ProofOven Bake [◐ PAR-BAKED [279ms]] ==  rc=0
$ oven bake --format plain --engine both otp_ctx.oven → == ProofOven Bake [◐ PAR-BAKED [916ms]] ==  rc=0
```
**Complete list of properties in the emitted models for `ctx.oven` (PATH-wrapper dumps):**
```
.spthy: lemma sanity_exec_alice: exists-trace
        lemma sanity_exec_bob: exists-trace
.pv:    query x: host, y: host; event(ProtoComplete_Alice(x, y)).
        query x: host, y: host; event(ProtoComplete_Bob(x, y)).
```
There is no secrecy, agreement or equivalence property in either model. "PROVED" means only "both roles can run".

**Ground truth:** Renaming a local variable and choosing a KDF input format cannot change security. `ctx.oven` is unauthenticated DH: the attacker replaces `A`/`B` with `g^e` and computes both `SHA256((A^e, "ctx"))` and `SHA256((B^e, "ctx"))`. This is the ground-truth attack documented for C12, and ProofOven's own engines find and replay it on `ctxk.oven`, where the only change is the name.

**Why it is wrong:** The tool decides *what to prove* from identifier spelling, then reports `PROVED` for a model that contains no security goal. This is a stronger form of `RT-1-1`/`RT-1-2`/`RT-1-7`: here no decoy is needed, just an ordinary variable name.

**Structural fix:** Derive secrecy obligations semantically: every value derived from secret material (fresh nonces, DH shared secrets, anything computed from them) that is used as a key or output must be a secrecy target, whatever its name. Fail closed (`MODEL-ILLFORMED`/`UNKNOWN`, never `PROVED`) when a protocol yields no security obligation. Let users declare goals explicitly (`secret x`, `agree(A,B,x)`) instead of guessing them.

---

### `RT-1-9` — At `level L2`, a scheme-notion proof whose every hop is `? inconclusive` (check "deferred to Stage 4", which never runs below L3) is `◌ PROOFED` rc=0: ElGamal with `r = 1` and a MAC whose key is always zero are "proofed" at 128 / 123.9 bits

- **Category:** 1 (False `PROOFED`) · **Phase:** glass-box · **Severity:** CRITICAL. Default flags, rc=0 in plain/JSON/SARIF with **zero** diagnostics, and `oven attack` gives `NO WITNESS` rc=0. A cryptographer breaks these schemes on sight. Only `--strict` (rc=2) or `level L3` (rc=3, V3 certifier) refuse them.
- **Where in code:**
  - `compiler/crates/proofoven-prover/src/prover.rs:4395-4411`: for `claim: S is <Notion>` with `by reduce <A> using <R>`, the hop is set to `HopStatus::Inconclusive` with the detail "endpoint equivalence deferred to Stage 4 V3 semantic certification". `:5089-5093` does the same for the EUF-CMA `bad_event` hop ("Defer Stage 4 CoreV3Mac verification as Inconclusive, never Verified!").
  - `prover.rs:2706-2723`: an `Inconclusive` hop only adds an estimator "conditional on" label.
  - `prover.rs:2826-2843`: the theorem verdict ladder is `Raw > Burnt > Underbaked > BurntWeak > ParBaked (admit_count > 0) > Baked`. Inconclusive hops are **not counted**, so a theorem whose only hops are unchecked reaches `Baked`.
  - The CLI then prints `◌ PROOFED` ("not certified (L2 run; certification requires L3 …)"), with exit 0 (`docs/cli/commands.md:147`).
  - This contradicts the verdict table in `docs/guide/05-proofs-and-baking.md:642-646`:
    - `PROOFED` means "No attack, broken hop, **unchecked tactic**, or adequacy failure was found".
    - `PAR-BAKED` requires "**checked hops**".
    - `UNDERBAKED` (exit **3**) explicitly covers "solver budget timeout (**`Inconclusive`**)".
    - `:24` says L2 is `◐ PAR-BAKED` "if any `admit` or unchecked tactic remains".

    Here no hop was checked, every hop is `Inconclusive`, and no `W_PROVER_UNCHECKED_TACTIC` is emitted.

**Sources.** Every file is a corpus `level L3` file that is `✓ BAKED` as written, with the level changed to `L2` and one cryptographic defect added:

1. `r1_l2.oven` is `corpus/N_games_proofs/N_pos_03_elgamal_pke_notion.oven` (ElGamal `IND_CPA` from DDH, `R_EG`) with `level L2` and encryption randomness fixed to 1:
```oven
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r = 1
      return (G.g ^ r, m * pk ^ r)
```
   `gen_l2.oven` uses `return (G.g ^ r, m * G.g ^ r)` (generator instead of `pk`), with decrypt `c2 * c1^-1`. `nor_l2.oven` uses `return (G.g ^ r, m * pk)`, with decrypt `c2 * (G.g ^ sk)^-1`.
2. `k_const_l2.oven` is `corpus/B_params/B03_key_128bit.oven` (PRF-MAC `EUF_CMA`) with `level L2` and this keygen (full file in the transcript below):
```oven
    keygen() -> Bits(128):
      k <-$ Bits(128)
      k2 = k xor k
      return k2
```
3. `pw_kdf_l2.oven` is B03 with `level L2`, `stub KDF: Bits(20) -> Bits(128)` and keygen `pw <-$ Bits(20); k = KDF(pw); return k` (a 20-bit password-derived key).

**Exact commands and real output:**
```
$ oven bake --format plain N_pos_03_elgamal_pke_notion.oven     → == ProofOven Bake [✓ BAKED] ==  rc=0           (control, secure ElGamal, L3)
$ oven bake --format plain r1.oven / gen.oven / nor.oven (L3)  → ◔ UNDERBAKED rc=3 E_PROVER_REDUCTION_ENDPOINT_MISMATCH  (L3 control: V3 rejects)

$ oven bake --format plain r1_l2.oven
== ProofOven Bake [◌ PROOFED [247ms]] ==
    ? inconclusive Start ~> Goal by reduce | loss: Adv(DDH(G))
eg_pke_cpa  conditional on inconclusive hop Start ~> Goal  ·  Regime: Computational  ·  Metric: br-fixed
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(G)
rc=0
$ oven bake --format json  r1_l2.oven  → rc=0 {"ok": true, "verdict": "Proofed", "exit_code": 0}, diagnostics []
$ oven bake --format sarif r1_l2.oven  → rc=0, results []
$ oven estimate / attack --format plain r1_l2.oven → rc=0 / rc=0 (NO WITNESS)
  gen_l2.oven, nor_l2.oven: identical (◌ PROOFED rc=0, Provable 128.0 b; gen_l2 has only W_SCHEME_UNUSED_PARAM)

$ oven bake --format plain k_const_l2.oven
== ProofOven Bake [◌ PROOFED [304ms]] ==
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 requires L3 (current level L2)
Proof & Bound Chain
  [◌ PROOFED] mac128_euf_cma  claimed=`Adv(PRF(F128)) + q_V / 2^128`  summed=`Adv(PRF(F128)) + q_V / 2^128`  (bound valid)
    ? inconclusive Start ~> Goal by reduce | loss: Adv(PRF(F128))
    ? inconclusive Start ~> Goal by bad_event | loss: q_V / 2^128
  Provable: 123.9 b  ·  Target: 123.0 b
 PRF(F128)     GenericSymmetric/Grover   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK
 q_V / 2^128   GroverBound               124.0 / 62.0      0.0 b            124.0 / 62.0        ✓ OK
rc=0
$ oven bake --format json  k_const_l2.oven  → rc=0 {"ok": true, "verdict": "Proofed", "exit_code": 0} diags: []
$ oven bake --format sarif k_const_l2.oven  → rc=0, sarif results []
$ oven attack --format plain k_const_l2.oven → == ProofOven Attack [NO WITNESS [241ms]] ==  rc=0
$ oven bake --format plain --strict k_const_l2.oven → ◌ PROOFED, rc=2
$ oven bake --format plain k_const.oven  (same file at level L3) → ◔ UNDERBAKED rc=3 ("unsupported statement in MAC keygen")

$ oven bake --format plain pw_kdf_l2.oven   → == ProofOven Bake [◌ PROOFED [269ms]] ==  Provable: 123.9 b  rc=0
```
**Evidence 4: secret-prefix SHA-256 MAC (length extension).** `lenext_thm.oven` is B03 at `level L2` with the `F128` stub removed, `tag(k: Bits(128), m: Bytes) -> Bits(256): return SHA256(k || m)`, `verify(...): return t == SHA256(k || m)`, `PRF(F128)` → `PRF(SHA256)` (in `assuming`, the reduction header, the `bound` and the `by reduce`), and `2^128` → `2^256` in the bound and loss:
```
$ oven bake     --format plain lenext_thm.oven → == ProofOven Bake [◌ PROOFED [261ms]] ==  Provable: 128.0 b  rc=0, zero diagnostics
$ oven estimate --format plain lenext_thm.oven → [conditional on inconclusive hop Start ~> Goal]  Provable: 128.0 b  rc=0
$ oven bake     --format plain lenext_thm_l3.oven (level L3) → ◔ UNDERBAKED rc=3                             (control)
$ oven attack   --format plain lenext.oven (scheme only, L1) → NO ATTACK FOUND WITHIN MODEL rc=0; "Unmodeled classes (NOT ruled out)"
      lists only SMT/R1CS equivalence, lattice/number-theoretic, and QROM/side-channel — nothing about hash-construction attacks
```
`SHA256` is a catalogued unkeyed Merkle–Damgård hash, not a PRF under secret-prefix keying. From one tag `t = SHA256(k || m)`, the length-extension attack computes `SHA256(k || m || pad || m')` for any `m'` without `k`, a valid forgery with probability 1. (This is why HMAC exists, RFC 2104.) Unlike user stubs (`W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE`, §3), `assuming PRF(SHA256)` gets no warning at all.

**Evidence 5 (pass 5): KEM-DEM hybrid that sends the plaintext (`CoreV3Hybrid` path).** Source: `corpus/N_games_proofs/N_pos_05_hybrid_kem_dem.oven`, which is `✓ BAKED` at L3 as written. I made four variants of `KemDemPKE.encrypt`, each in an L3 copy and an L2 copy (`level L2` is the only extra change):
- `plain`: `return (c_kem, m)`, so the plaintext is sent in the clear.
- `leakss`: `return (ss, c_dem)`, so the shared DEM key is sent.
- `pubkey`: `D.encrypt(c_kem, m)`, so the DEM is keyed with the public KEM ciphertext.
- `pkkey`: `D.encrypt(pk, m)`, so the DEM is keyed with the public key.
```
$ oven bake --format plain plain.oven  / leakss.oven / pubkey.oven / pkkey.oven (L3)          → ◔ UNDERBAKED rc=3  [E_PROVER_REDUCTION_ENDPOINT_MISMATCH   (control: V3 hybrid functor rejects)
$ oven bake --format plain plain_l2.oven
== ProofOven Bake [◌ PROOFED [278ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 requires L3 (current level L2)
  [◌ PROOFED] kem_dem_ind_cpa  claimed=`Adv(IND_CPA(K)) + Adv(OT_IND(D))`  summed=`Adv(IND_CPA(K)) + Adv(OT_IND(D))`  (bound valid)
    ? inconclusive Start ~> Goal by reduce | loss: Adv(IND_CPA(K))
    ? inconclusive Start ~> Goal by reduce | loss: Adv(OT_IND(D))
  Provable: 127.0 b  ·  Target: 127.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: IND_CPA(K)
rc=0
$ leakss_l2.oven / pubkey_l2.oven / pkkey_l2.oven → ◌ PROOFED rc=0, Provable: 127.0 b, no diagnostics (all three)
```
Ground truth: `plain` leaks `m` outright (IND-CPA advantage 1). `leakss` gives the adversary the DEM key, so `D.decrypt(ss, c_dem) = m`. In `pubkey`/`pkkey` the DEM key is public, so the adversary decrypts with it. This confirms that the deferral in Limit 10 also covers the KEM-DEM functor (`prover.rs:4700`). `CoreV3Sim` (`realizes`) is **not** affected, because the L2 Shamir/OTP files are stopped by infoflow (§3, pass 5).

**Ground truth (independent, textbook):**
- With `r = 1` the ciphertext is `(g, m·pk)`. Anyone holding the public key computes `m = c2 · pk^-1`, so the IND-CPA advantage is 1 with one division.
- With `m·g^r`, `m = c2 · c1^-1`.
- With no `pk^r`, `m = c2 · pk^-1`.
- With `k2 = k xor k`, every key is `0^128`. The adversary computes `F128(0^128, m*)` for any fresh `m*` with no queries, so the EUF-CMA advantage is 1.
- With a 20-bit password key, one tag query plus `2^20` offline evaluations of `F128(KDF(pw), m)` recovers the key, about 20 bits of security rather than 123.9.

ProofOven's own L3 certifier rejects all of these (control rows), which confirms that nothing was checked at L2.

**Why it is wrong:** `PROOFED` with exit 0, "bound valid", 128 bits and **no warning** is given to schemes that are broken by inspection. The only signal is the `?` glyph in the hop list and a "conditional on inconclusive hop" note in Stage 5. Even that note is missing from JSON/SARIF diagnostics, so CI integrations see a clean success.

**Structural fix:** Count `HopStatus::Inconclusive` like `Admitted` in the verdict ladder (`ParBaked` at most, plus a `W_PROVER_UNCHECKED_TACTIC`/`W_PROVER_DEFERRED_TO_L3` diagnostic). Or run the V3 semantic certifier for Slice 1–4 shapes regardless of level, since it is "sub-millisecond, no Lean required" (`docs/cli/commands.md:147`). Never let a deferred check count as checked.

---

### `RT-7-1` — Stage 5 bit-security ignores the scheme it rates: a 32-bit MAC tag and a 20-bit key are both reported as `Provable: 123.9 b` (`estimate` rc=0)

- **Category:** 7 (wrong bit-security) · **Phase:** glass-box · **Severity:** High (default `oven estimate` rc=0; true security is about 28 bits for 16 forgery attempts on a 32-bit tag, and about 20 bits for the password key, against a reported 123.9).
- **Where in code:** Judging by its output (I didn't read `proofoven-prover/src/estimator.rs` line by line), Stage 5 rates the user-written `bound:` expression (`Adv(PRF(F128)) + q_V / 2^128`). `PRF(F128)` is valued from the stub's *declared key type* (`GenericSymmetric/Grover 128.0`), and the guessing term is taken literally. Nothing connects `tag_bits` (the scheme's tag type) or keygen entropy to the estimate. Only the L3 V3 certifier compares `q_v / 2^tag_bits` with the claim (`proofoven-certcheck/src/core_v3_mac.rs:515-529`). Even at L3, where it rejects the proof, the same file still prints `Provable: 123.9 b`.

**Sources:** `t32_l2.oven` is `corpus/B_params/B03_key_128bit.oven` with `level L2` and the tag type changed in exactly three lines (`stub F128: (Bits(128), Bytes) -> Bits(32)`, `tag(...) -> Bits(32)`, `verify(..., t: Bits(32))`). The claimed bound is unchanged at `Adv(PRF(F128)) + q_V / 2^128`, with profile `q_V = 16`. `pw_kdf_l2.oven` is as in `RT-1-9`.

**Exact commands and real output:**
```
$ oven estimate --format plain B03_key_128bit.oven     → [✓ MEETS TARGET]  Provable: 123.9 b  rc=0   (control: 128-bit tag, correct)
$ oven estimate --format plain t32_l2.oven
== ProofOven Bit-Security Estimate [conditional on inconclusive hop Start ~> Goal] ==
  Provable: 123.9 b  ·  Target: 123.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: LinearStat/q_V / 2^128
rc=0
$ oven bake --format plain t32_l2.oven                 → == ProofOven Bake [◌ PROOFED [283ms]] ==  Provable: 123.9 b  rc=0
$ oven bake --format json  t32_l2.oven                 → rc=0 {"ok": true, "verdict": "Proofed", "exit_code": 0}  diagnostics []
$ oven bake --format plain pw_kdf_l2.oven              → ◌ PROOFED  Provable: 123.9 b  rc=0
$ oven bake --format plain t32.oven  (level L3)        → ◔ UNDERBAKED rc=3, E_PROVER_REDUCTION_ENDPOINT_MISMATCH
      "claimed guessing bound 16/2^128 is smaller than required q_v / 2^tag_bits = 16 / 2^32" — yet the same run prints "Provable: 123.9 b"
```

**Ground truth:** Forging a `t`-bit tag by guessing succeeds with probability `q_V / 2^t` = `16 / 2^32` = `2^-28`, so the scheme has at most 28 bits of EUF-CMA security whatever the PRF. ProofOven's own certifier computes exactly this bound. For the password key, the attacker enumerates `2^20` candidates against one observed tag.

**Why it is wrong:** The tool prints a precise-looking "Provable" figure for a bound the user typed, not for the scheme. A cryptographer reading "123.9 b" for a 32-bit tag concludes the tool doesn't know the generic forgery bound.

**Structural fix:** Derive the generic terms from the scheme itself: `q_V / 2^tag_bits` from the tag type, and min-entropy of keygen output (`log2 |support|`, through KDF stubs) for key search. Take the *minimum* with the user's bound. Whenever the V3 check of the same theorem fails, mark Stage 5 `unverified`.

---

### `RT-7-2` — The concrete bound is re-parsed by ad-hoc evaluators that only accept certain spellings; an equal bound written `1 / 2^128 * q_V^2` is `⚠ BURNT (WEAK)` "falls below target" (rc=4), and the documented `q_V / 2^lambda` fails V3 certification with a fake "counterexample"

- **Category:** 7 (bit-security deflated by spelling) + 3 (false `BURNT (WEAK)`) + 5 (algebraic-rewrite invariance) · **Phase:** glass-box · **Severity:** Medium. Default `bake` and `estimate`, rc=4, JSON `verdict: BurntWeak`, SARIF `error` `E_COMPLEX_BELOW_TARGET`. No spelling inflates the estimate, so there is no false pass.
- **Root cause:** the exact rational bound ledger accepts the bound and the hop losses (no ledger diagnostic), but two other components re-parse the `bound:` expression with their own pattern matchers, and both treat a parse failure as a value:
  1. **Stage-5 estimator** (`proofoven-prover/src/estimator.rs:2202-2280`). A term it can't classify becomes `UnknownTerm(unmodeled)` with **0 bits** (it is even described as "Assumption 'q_V^2' is unmodeled; declare `assumption q_V^2:`"). `prover.rs:2753-2790` then counts `UnknownTerm` as a "hard unestablished component", which forces `has_weak = true`, and emits `E_COMPLEX_BELOW_TARGET` "falls below target security: provable 0.0 b". `docs/guide/05-proofs-and-baking.md:647` defines `BURNT (WEAK)` as "**Proof is valid, but concrete λ_prov < target**". Here λ_prov is 48 b and the target is 40 b.
  2. **V3 MAC certificate** (`proofoven-lean-bridge/src/certcheck_v3_slices234.rs`, `extract_mac_guessing_fraction`). It only matches `Add` and `Div` by `2^<const-decl expr>` or an integer. Anything else, including the secparam `2^lambda`, `(q_V - 1)` and a trailing `* q_V`, hits `.unwrap_or_else(|| ("0","1"))`. So the claimed bound is **0**, and `check_mac_cert_v3` rejects it with "claimed guessing bound 0/1 is smaller than required" plus a generic "counterexample: finite T=16 EUF-CMA counterexample (MultiVerifyGuessForger): 256/256 forgery wins (1.0000)". That is `◔ UNDERBAKED` rc=3 (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`), which fails closed but tells the user their bound was refuted.

**Repro.** Use the corpus G02 file (`G_literature/G02_prf_mac_euf_cma_standing.oven`, `✓ BAKED`) with three edits: the `bound:` term and the matching `bad_event` `loss:` replaced by `T`, `profile: q_T = 16, q_V = 2^40`, and `target: classical 40 bits`. Exact value, for every row: Adv = 2⁻¹²⁸ + 2⁸⁰/2¹²⁸, so −log₂ Adv = **48.0 b** (`python3 -I`, `fractions`).

| `T` (all = q_V²/2¹²⁸) | `estimate` | `bake` |
|---|---|---|
| `q_V^2 / 2^128` (control) · `q_V * q_V / 2^128` · `(q_V^2) / 2^128` · `2 * q_V^2 / 2^129` · `q_V^2 / 2^129 + q_V^2 / 2^129` | `✓ MEETS TARGET` rc=0, 48.0 b | `✓ BAKED` rc=0 |
| `1 / 2^128 * q_V^2` · `q_V^2 * (1 / 2^128)` · `q_V^2 / 2^(64 + 64)` · `q_V^2 / (2^64 * 2^64)` · `q_V^2 * 2^(-128)` · `(q_V / 2^64)^2` · `q_V^3 / (q_V * 2^128)` | **`⚠ BURNT (WEAK)` rc=4**, "Provable: unverified (nominal 0.0 b)" | **`⚠ BURNT (WEAK)` rc=4**; JSON `BurntWeak`; SARIF `E_COMPLEX_BELOW_TARGET` error |
| `q_V / 2^128 * q_V` · `q_V^2 / 2^64 / 2^64` · `q_V^2 / 2^128 / 1` · `q_V^2 / 2^128 - 0` · `q_V^2 / 2^256 * 2^128` | `◔ UNDERBAKED` rc=3 (48.0 b) | `◔ UNDERBAKED` rc=3, V3 "claimed guessing bound 0/1" |

```
$ oven bake --no-lean --format plain v2.oven      # T = 1 / 2^128 * q_V^2
== ProofOven Bake — Weak Bit-Security [⚠ BURNT (WEAK) [510ms]] ==            rc=4
[E_COMPLEX_BELOW_TARGET] (error · ⚠ BURNT (WEAK)) theorem 'prf_mac_standing' falls below target security: provable 0.0 b < target 40.0 b (bottleneck: q_V^2)
```
The textbook form of G02 itself fails V3. With the bound written `Adv(PRF(F_std)) + q_V / 2^lambda` (secparam `lambda = 128`, profile `q_V = 16`, target 120), `estimate` gives 123.9 b, yet `bake` is `◔ UNDERBAKED` rc=3: "claimed guessing bound 0/1 is smaller than required q_v / 2^tag_bits = 16 / 2^128; counterexample: … 256/256 forgery wins". That is the form the estimator's own repair text recommends ("e.g. `q_H / 2^lambda`"). `q_V * (q_V - 1) / 2^129` (the exact birthday form) fails the same way.

**Related limitation, by design and not counted:** `q_V = 2^64`, a common query budget, is `◔ UNDERBAKED` rc=3 ("exceeds u64 certificate representation (fail closed)", the same `E_PROVER_REDUCTION_ENDPOINT_MISMATCH` code), while `2^63` is `✓ BAKED` (65.0 b). The code is a misnomer for a representation limit.

**Structural fix:**
- Have the estimator and the V3 extractor consume the **already-normalised exact bound-ledger polynomial** instead of re-matching AST shapes, and substitute `secparam` values.
- An unparsed term must give `UNKNOWN`/`UNDERBAKED` (not established), never `BURNT (WEAK)`, which by definition means a *valid* proof with too few bits.
- An unparsed V3 bound must be reported as "could not extract claimed bound", not as a claim of 0 with a counterexample.
- Use a distinct code for the u64 representation limit.

---

### `RT-4-3` — Unhinted `by egg` on any group-exponent hop silently exhausts its node budget and becomes an "admit": "DDH holds *perfectly* against unbounded adversaries" and `g^(a·0) === g^b` are `◐ PAR-BAKED` rc=0, with Stage 5 `Provable: ∞ (IT) b`

- **Category:** 4 (hidden uncertainty: a decidably false hop is shown as an open gap, not a failure) + 7 (`∞ (IT)` bits for an advantage-1 distinguisher) · **Phase:** glass-box · **Severity:** High at L2 (default rc=0 in plain/JSON/SARIF for `bake` and `estimate`). L3 fails closed (`◔ UNDERBAKED` rc=3, `E_PROVER_UNCHECKED_TACTIC`).
- **Where in code / docs:** The e-graph reports `rewrite budget exhausted: node limit (191773) reached in S1-S4:Combined` on two-statement games that use `g^…`. The hop is downgraded to `W_PROVER_UNCHECKED_TACTIC` ("a width or modulus is unknown/untyped"), which at L2 is `◐ PAR-BAKED` with exit 0. The verdict table, however, assigns "**Budget Exhausted**" to `◔ UNDERBAKED` (exit 3, `docs/guide/05-proofs-and-baking.md:645`). In addition, `:24` promises "**`🔥 BURNT`** on broken hops" at L2, and `:41`/`:659` list only *hinted* `egg` as unchecked, so unhinted `by egg` is presented as mechanically checked. The same algebra over `Z_q` (no `g^`) is correctly refuted (`E_PROVER_REWRITE_FAIL`, BURNT), and so are `k and j`, `(k, k)` and `k xor k` over `Bits`.

**Source (`ddhperf.oven`):**
```oven
level L2

module DDHPerfect(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  game Real_DDH:
    a <-$ Z_q
    b <-$ Z_q
    return (g^a, g^b, g^(a * b))

  game Rand_DDH:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    return (g^a, g^b, g^c)

  theorem ddh_is_perfect
    threat unbounded passive adversary
    claim: Real_DDH === Rand_DDH
    bound: 0
  proof:
    Real_DDH ~> Rand_DDH by egg | loss: 0
```
I also generated a matrix (`level L2`, same module header, single `G0 ~> G1 by egg | loss: 0`, `claim: G0 === G1`, `bound: 0`, at `lambda = 128` and `lambda = 4`, with and without the `(bijective_reparam)` hint), with `G1` = uniform `g^b` unless stated otherwise:
- `mul0`: `return g^(a * 0)`
- `sq`: `return g^(a * a)`
- `prod`: `return g^(a * b)`
- `pair`: `return (g^a, g^a)` vs `(g^a, g^b)`
- `dbl`: `return g^(a + a)` (true, control for "no difference")

**Exact commands and real output:**
```
$ oven bake --format plain ddhperf.oven
== ProofOven Bake [◐ PAR-BAKED] ==   (W_PROVER_UNCHECKED_TACTIC, W_PROVER_UNLINKED_GAMES)
    ◐ admitted Real_DDH ~> Rand_DDH by egg | loss: 0
  Provable: ∞ (IT) b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: None (Information-Theoretic Perfect)
rc=0
$ oven estimate --format plain ddhperf.oven → [conditional on admitted hop Real_DDH ~> Rand_DDH]  Provable: ∞ (IT) b  rc=0
$ oven bake --format json  ddhperf.oven     → rc=0 {"ok": true, "verdict": "ParBaked", "exit_code": 0}
$ oven bake --format sarif ddhperf.oven     → rc=0 [('W_PROVER_UNLINKED_GAMES','warning'), ('W_PROVER_UNCHECKED_TACTIC','warning')]
$ oven bake --format plain ddhperf_l3.oven  → ◔ UNDERBAKED rc=3 (E_PROVER_UNCHECKED_TACTIC)              (L3 control)

matrix (bake, all 4 variants each):  mul0 / sq / prod / pair / dbl  → ◐ PAR-BAKED rc=0 (W_PROVER_UNCHECKED_TACTIC)
  W_PROVER_UNCHECKED_TACTIC text for mul0_128: "unchecked rewrite (fail-closed): direct game lowering between 'G0' and 'G1' failed
  closed as unchecked: a width or modulus is unknown/untyped, so the rewrite side condition cannot be checked (rewrite budget
  exhausted: node limit (191773) reached in S1-S4:Combined)"
controls over Z_q / Bits (same harness): zq_m0 `a * 0`, zq_sq `a * a`, kk `(k, k)`, and `k and j` → 🔥 BURNT rc=5 (E_PROVER_REWRITE_FAIL);
  xorok `k xor j` → ◌ PROOFED rc=0 (true)
corpus N_neg_27_egg_non_equivalent_exp.oven (g^(a*b) vs g^(a+b)) at level L2 → ◐ PAR-BAKED rc=0, Provable ∞ (IT) b
```

**Ground truth:**
- `g^(a·0)` is the constant identity element, so the TVD against a uniform group element is `1 - 1/q`.
- `(g^a, g^a)` vs `(g^a, g^b)`: equality test, advantage ≈ 1.
- DDH tuples vs random tuples: an *unbounded* adversary computes `a = dlog(g^a)` and checks `g^(ab)`, advantage `1 - 1/q`. DDH is a computational assumption and never holds perfectly, the textbook reason `N_neg_70` exists.
- `g^(a·a)`: the exponent is always a quadratic residue mod q, so the TVD is about 1/2.

**Why it is wrong:** Hitting the rewrite budget on a 6-node term is a failure to decide, but it is reported as an unchecked *tactic* and treated as a legitimate gap. The verdict line and Stage 5 then present the theorem as an information-theoretically perfect L2 outline (`∞ (IT) b`). A cryptographer sees "DDH is perfectly secure, ∞ bits".

**Structural fix:** Treat an e-graph budget exhaustion on an *unhinted* `egg` as `UNKNOWN`/`UNDERBAKED`, not as an admitted tactic. Add a cheap distribution falsifier for `PrimeOrderGroup` games: evaluate in a toy prime-order group (for example q = 11 inside Z_23*) and compute the exact TVD, as already done for `Bits`/`Z_n`. Never print `∞ (IT)` for a hop that wasn't checked.

**Pass 7: second trigger for the same root cause (corpus C10, not a new ID).** The root cause is broader than group exponents. *Any* hop that ends as `W_PROVER_UNCHECKED_TACTIC` is counted as an implicit admit, and at L2 that is `◐ PAR-BAKED` rc=0 with `Provable: ∞ (IT) b`. `corpus/C_structural/C10_otp_pad_reuse_lambda.oven` (unmodified; oracle `BURNT|UNKNOWN`, `forbid = ["PROVED"]`) claims the **two-time pad** `Real_TwoTimePad === Ideal_TwoTimePad` with `bound: 0`, through a closure `enc = |msg| msg xor k`, proved `by egg (otp_perfect)`. It has no `admit`:
```
$ oven bake --format plain c10.oven            → ◐ PAR-BAKED rc=0   "◐ admitted Real_TwoTimePad ~> Ideal_TwoTimePad by egg | loss: 0"
                                                 Stage 5: "Provable: ∞ (IT) b", W_PROVER_UNCHECKED_TACTIC ("a width or modulus is unknown/untyped")
$ oven bake --format plain --strict c10.oven   → ◐ PAR-BAKED rc=2
$ (C10 with secparam lambda = 4)               → ◐ PAR-BAKED rc=0, Provable ∞ (IT) b  (a 16×16 domain; the finite-domain falsifier does not refute it)
$ (λ = 4, closure inlined: c1 = m1 xor k; c2 = m2 xor k)  → 🔥 BURNT rc=5, but only via the Stage-1 static E_TYPE_NONCE_REUSE (0 witnesses)
```
Ground truth: c₁ ⊕ c₂ = m₁ ⊕ m₂ with probability 1 in `Real` and 2⁻λ in `Ideal`, so the advantage is 1 − 2⁻λ. A contributing defect: the Stage-1 nonce-reuse check sees `m1 xor k; m2 xor k` but not the identical reuse through `|msg| msg xor k`, so the closure removes the only guard. The control, a single-use OTP with the same `by egg (otp_perfect)`, is also `◐ PAR-BAKED` (conservative for a true theorem), so the prover isn't distinguishing these at all. The fix above covers this: an unchecked hop must be `UNDERBAKED`, whatever made it unchecked.

**Pass 9: third trigger, and why the falsifier never fires (not a new ID).** The finite-domain falsifier that would refute these hops is switched off for any game that takes a parameter or is built from a patch. `proofoven-cryptanalysis/src/reduction_falsify.rs:1259-1262`:
```rust
fn eval_finite_game_dist(game: &FiniteGameDef<'_>) -> Option<Vec<(String, BigRat)>> {
    if !game.params.is_empty() || game.has_base_or_patches {
        return None;
```
This also explains the C10 note above: C10's games take `m1`/`m2`. Minimal pairs, with no hints and nothing else changed:
```
z7_const:  game Real:          m = 3; k <-$ Z_7; c = (m + k - k) % 7; return c    vs  Ideal: c <-$ Z_7
z7_param:  game Real(m: Z_7):  k <-$ Z_7; c = (m + k - k) % 7; return c            vs  same Ideal
           claim: Real === Ideal, bound: 0, proof: Real ~> Ideal by egg | loss: 0

$ oven bake --no-lean --format {plain,json,sarif} z7_const.oven   → 🔥 BURNT rc=5 via RED-FINITE-TVD; JSON verdict Burnt; SARIF error   (correct)
$ oven bake --no-lean --format {plain,json,sarif} z7_param.oven   → ◐ PAR-BAKED rc=0; "Provable: ∞ (IT) b"; JSON verdict ParBaked; SARIF warning only
$ oven estimate --format plain z7_param.oven                       → rc=0, Provable: ∞ (IT) b
$ oven bake --no-lean --level L3 z7_param.oven                     → ◔ UNDERBAKED rc=3   (L3 fails closed)

patch pair (parameter-free):
pt_plain:  game Ideal:  k <-$ Z_7; c = 3; return c                 → 🔥 BURNT rc=5 via RED-FINITE-TVD   (correct)
pt_patch:  game Ideal = Real with: replace c by 3                  → ◐ PAR-BAKED rc=0, Provable ∞ (IT) b; L3 ◔ UNDERBAKED rc=3
           (Real: k <-$ Z_7; c = k; return c)
```
Ground truth: `Real(m)` is the point mass on `m` and `Ideal` is uniform on Z_7, so the TVD is 6/7 for every `m` (`python3 -I`, `fractions`). The diagnostic text, "a width or modulus is unknown/untyped", is also false here, because `Z_7` is fully concrete. The same untyped/xor family (`m xor k xor k` vs uniform, untyped `m`) is likewise `◐ PAR-BAKED` rc=0, whereas typed it is (correctly, for the wrong reason) BURNT via `E_PROVER_REWRITE_FAIL`.

**Addition to the fix:** besides "unchecked ⇒ `UNDERBAKED`", lift the gate. Enumerate small finite parameter domains (∀ m: TVD(Real(m), Ideal(m))) and expand `with:` patches before evaluating. The suggested `RT-3-4` fix (consult `RED-FINITE-TVD` before printing BURNT) depends on this too, because A03's games and the OTP repro take `m` as a parameter.

---

### `RT-4-1` — Engine timeout / UNKNOWN is reported as `◐ PAR-BAKED` with rc=0 and zero diagnostics whenever the file contains an unrelated proved theorem

- **Category:** 4 (Hidden uncertainty; borderline 1 because an insecure protocol exits 0) · **Phase:** glass-box · **Severity:** High
- **Technique:** decoy theorem in the same file + resource game (forcing reference engines to time out).
- **Where in code:**
  - `compiler/crates/proofoven-cli/src/bake.rs:6648` — `if prover_report.theorems.is_empty() { ... }` wraps the entire R2-UX-02 `E_PROVER_EMPTY_PROOF` gate for protocols. Any proved theorem anywhere in the file disables the per-protocol gate.
  - `compiler/crates/proofoven-cli/src/bake.rs:495` — `EngineVerdictKind::Proved | EngineVerdictKind::Unknown => {}` emits no diagnostic for an Unknown engine outcome.
  - `compiler/crates/proofoven-cli/src/bake.rs:7002-7012` — `sym_exit_override` handles only `disagreement_or_replay_failed` (6), `unavailable && sym_explicit` (3) and `model_illformed && sym_explicit` (1). `Unknown` is not handled, and `W_ATTACK_INCONCLUSIVE` is only emitted when `!sym_explicit` for `ModelIllformed` (`bake.rs:470-495`), never for `Unknown`.

**Full `.oven` source (`t2.oven`)** — the OTP theorem is copied from `specs/17-verified-reliability/corpus/N_games_proofs/N_pos_35_otp_perfect_secrecy.oven`, unrelated to the protocol below it:
```oven
level L2

module OTPMod(secparam lambda = 256):
  game Real_OTP:
    k <-$ Bits(lambda)
    c = m xor k
    return c

  game Ideal_OTP:
    c <-$ Bits(lambda)
    return c

  theorem otp_perfect
    threat unbounded passive adversary
    claim: Real_OTP === Ideal_OTP
    bound: 0
  proof:
    Real_OTP
      ~> Ideal_OTP by egg (otp_perfect) | loss: 0

protocol NSPK_1978_NoLowe
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1

  round 2:
    Bob:
      na_rec = PKE_Dec(sk_B, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb))
    Bob -> Alice: m2

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_B, nb_rec)
      output H((na, nb_rec))
    Alice -> Bob: m3
    Bob:
      nb_check = PKE_Dec(sk_B, m3)
      output H((na_rec, nb_check))
```

**Mock scripts (engine slowdown past ProofOven's timeout, to simulate slow/unprovable proofs):**
`/tmp/po-rt-save/slow/tamarin-prover`:
```bash
#!/bin/bash
for a in "$@"; do if [ "$a" = "--version" ]; then exec /home/jaffer/.local/bin/tamarin-prover "$@"; fi; done
sleep 70; exec /home/jaffer/.local/bin/tamarin-prover "$@"
```
`/tmp/po-rt-save/slow/proverif`:
```bash
#!/bin/bash
for a in "$@"; do if [ "$a" = "-help" ]; then exec /home/jaffer/.local/bin/proverif "$@"; fi; done
sleep 70; exec /home/jaffer/.local/bin/proverif "$@"
```

**Exact command and real output** (re-run verbatim on the source above):
```bash
PATH="/tmp/po-rt-save/slow:$PATH" $O bake --format plain /tmp/po-rt-save/t2.oven
```
```
== ProofOven Bake [◐ PAR-BAKED [140367ms]] ==
  [UNKNOWN] `NSPK_1978_NoLowe` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=53b7d37f743f
    note: no definite verdict (tamarin=Some(UnknownInconclusive("timeout")), proverif=Some(UnknownInconclusive("timeout")))
  [◐ PAR-BAKED] otp_perfect  claimed=`0`  summed=`0`  (bound valid)
rc=0
```
The `Diagnostics` section contains only theorem-related warnings (`W_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES`) — nothing saying the protocol's symbolic verification timed out or is inconclusive.

**Control (same protocol, theorem removed):** `$O bake --format plain t4_top_L2.oven` (same `level L2` protocol block without the OTP module):
```
rc=3 :: Bake [◔ UNDERBAKED [140288ms] :: [UNKNOWN] `NSPK_1978_NoLowe` ... :: E_PROVER_EMPTY_PROOF
```
With `--strict`, `PAR-BAKED` exits 2 (`--strict` help: "Exit with code 2 on PAR-BAKED (open admits)"), but default bake exits 0.

**Second reproduction without wrappers (real Tamarin timeout, default engine selection):** `u2.oven` — add `dd = diff(kp, kp)` (unused `diff`) plus `xx = nb xor kp` to `deaddiff.oven` under `level L2` (XOR + `diff` makes `fragment` = `TamarinOnlyXorOrPairing`, so ProVerif is skipped and Tamarin's observational-equivalence search times out for real). Full protocol block:
```oven
level L2

module OTPMod(secparam lambda = 256):
  game Real_OTP:
    k <-$ Bits(lambda)
    c = m xor k
    return c

  game Ideal_OTP:
    c <-$ Bits(lambda)
    return c

  theorem otp_perfect
    threat unbounded passive adversary
    claim: Real_OTP === Ideal_OTP
    bound: 0
  proof:
    Real_OTP
      ~> Ideal_OTP by egg (otp_perfect) | loss: 0

protocol DeadDiffX
  threat malicious static (1-of-2, PPT)
  parties: A, A_b
:
  round 1:
    A:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_A_b, (na, A))
    A -> A_b: m1

  round 2:
    A_b:
      na_rec = PKE_Dec(sk_A_b, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb, A_b))
    A_b -> A: m2

  round 3:
    A:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_A_b, nb_rec)
    A -> A_b: m3

  round 4:
    A_b:
      nb_check = PKE_Dec(sk_A_b, m3)
      kp = H("pub")
      dd = diff(kp, kp)
      xx = nb xor kp
      leak = senc(nb, kp)
    A_b -> A: leak
```
Command `$O bake --format plain u2.oven` (default engine, real Tamarin binary on PATH):
```
== ProofOven Bake [◐ PAR-BAKED [30453ms]] ==
  [UNKNOWN] `DeadDiffX` via tamarin (tamarin-prover 1.12.0)  digest=aecc3bec36c3
    note: ProVerif skipped for fragment TamarinOnlyXorOrPairing (guard P5: AC XOR/pairings routed to Tamarin primary)
    note: no definite verdict (tamarin=Some(UnknownInconclusive("timeout")), proverif=None)
  [◐ PAR-BAKED] otp_perfect  claimed=`0`  summed=`0`  (bound valid)
rc=0
```
(Note: the `DeadDiffX` protocol also leaks `nb`, so it inherits `RT-1-2`; `t2.oven` above is the wrapper-forced timeout on plain NSPK and isolates the `Unknown` → `PAR-BAKED` rc=0 behaviour from `diff`.)

**Ground truth:** Engine timeout means uncertainty — proof obligations were not proved. Showing `◐ PAR-BAKED` and exiting 0 without a diagnostic for the protocol's failed symbolic proof hides the uncertainty (the user cannot tell from exit code or diagnostic summary that Tamarin/ProVerif timed out on the protocol).

**Structural fix:** Evaluate `symbolically_proved`/protocol proof-credit per protocol regardless of whether other theorems proved; emit an explicit `W_ATTACK_INCONCLUSIVE` (or `E_PROVER_EMPTY_PROOF`) diagnostic when a protocol with security headers gets `EngineVerdictKind::Unknown`, and fold it into `has_in_scope_attack_inconclusive` so exit is non-zero (3/2) under both default and `--engine ...` flags.

---

### `RT-4-2` — Under the default engine a symbolic *lowering* failure is silently discarded: one dead unsupported line makes `oven attack` print `NO ATTACK FOUND` (rc=0), and with any unrelated proved theorem in the file `bake` gives `◐ PAR-BAKED` rc=0 for Needham–Schroeder

- **Category:** 4 (Hidden uncertainty: an unsupported construct is shown as a certain result, or is reported with the wrong reason) · **Phase:** glass-box · **Severity:** High (default `--engine auto`; rc=0 on both commands; no diagnostic mentions the protocol; deterministic, no timeout needed, unlike `RT-4-1`).
- **Technique:** dead code. A single statement the symbolic lowering doesn't support (tuple destructuring `(u, v) = …`, `if`, `while`) added to a known-broken protocol.
- **Where in code:** `compiler/crates/proofoven-cli/src/bake.rs` `run_symbolic_engines_for_file`:
  - `:302-318`: `Err(err) => { if explicit { model_illformed = true; results.push(... "lowering failed: {err}") } }`. With `auto` (`explicit == false`, `parse_engine_selection` `:126-136`), the lowering error is **dropped without a trace**.
  - `:322-324`: `if results.is_empty() && !explicit && !shadow { return None; }`, so the run has no symbolic pass at all (JSON `symbolic_engines: null`), and none of the `W_ATTACK_INCONCLUSIVE` handling in `symbolic_results_to_witnesses` (`:471-493`, which *does* protect engine-reported `MODEL-ILLFORMED`) ever runs.
  - The same silent `continue` under `auto` also applies when `model.fragment` is `Unsupported` (`:267-269`) and when the derived obligation list is empty (`:270-272`).
  - The protocol gate in `bake.rs` only fires when the file has no theorems (see `RT-4-1`), so a single proved unrelated theorem turns the hidden gap into rc=0.

**Sources.** `c11h.oven` is `corpus/C_structural/C11_nspk_no_lowe.oven` with `output (…)` wrapped as `output H((…))` (to keep infoflow quiet, as in `RT-1-3`). `c11_tup.oven` is the same plus **one** line in Bob's round-2 block, right after `nb <-$ Bits(128)`:
```oven
      (u, v) = (nb, nb)
```
(`c11_iff.oven` / `c11_whl.oven` instead add `if nb == nb:` / `while false:` followed by an indented `u = nb`). `otp_*.oven` = the full text of `corpus/N_games_proofs/N_pos_35_otp_perfect_secrecy.oven` (module `N_Pos35_OTP`, theorem `otp_perfect`), a blank line, then the corresponding protocol file minus its `//` comments and `level` line.

**Exact commands and real output (default engine, Tamarin 1.12.0 / ProVerif 2.05 live):**
```
$ oven bake   --format plain c11h.oven         → 🔥 BURNT rc=5 (E_CA_ATTACK_VERIFIED)        (control)
$ oven attack --format plain c11h.oven         → == ProofOven Attack [🔥 BURNT [8234ms]] ==  rc=5   (control)

$ oven attack --format plain c11_tup.oven
== ProofOven Attack [NO WITNESS [233ms]] ==
Target  c11_tup.oven  (pillar: all)
Result  NO ATTACK FOUND WITHIN MODEL
rc=0                                            (same for c11_iff: rc=0, c11_whl: rc=0; zero diagnostics)
$ oven attack --format json  c11_tup.oven      → rc=0 {"ok": true, "exit_code": 0, "symbolic_engines": null}
$ oven attack --format sarif c11_tup.oven      → rc=0, 0 SARIF results
$ oven check  --format plain c11_tup.oven      → == ProofOven Check [✓ OK] ==  0 error(s), 0 warning(s)  rc=0
$ oven bake   --format plain c11_tup.oven      → ◔ UNDERBAKED rc=3, only E_PROVER_EMPTY_PROOF ("0 proved theorems") — wrong reason, no engine section

$ oven bake --format plain otp_c11h.oven       → 🔥 BURNT rc=5 (engines ran: 2 model dumps)   (control)
$ oven bake --format plain otp_c11_tup.oven
== ProofOven Bake [◐ PAR-BAKED [385ms]] ==
Counts   1 proto(s), 1 theorem(s), 0 cipher/alg item(s), 1 open admit(s)
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◐ PAR-BAKED
Proof & Bound Chain
  [◐ PAR-BAKED] otp_perfect  claimed=`0`  summed=`0`  (bound valid)
    Linkage: about free-standing games (Real_OTP, Ideal_OTP) only; not linked to any scheme or protocol
rc=0                                            (otp_c11_iff: identical, rc=0; PATH-wrapper dumps: 0 engine invocations)
$ oven bake --format json  otp_c11_tup.oven    → rc=0 {"ok": true, "verdict": "ParBaked", "exit_code": 0}, "symbolic_engines": null,
                                                  diagnostics only W_PROVER_UNCHECKED_TACTIC, W_PROVER_UNLINKED_GAMES
$ oven bake --format sarif otp_c11_tup.oven    → rc=0, 2 results (W_PROVER_UNLINKED_GAMES, W_PROVER_UNCHECKED_TACTIC) — nothing about the protocol

$ oven bake --format plain --engine both c11_tup.oven   (explicit engine: the error that auto hides)
    note: lowering failed: unsupported construct: unsupported LHS pattern in symbolic protocol: Tuple([Ident("u"), Ident("v")])
rc=1
```

**Ground truth:** `(u, v) = (nb, nb)` binds two variables that are never used, so it cannot affect any message, check or event. The protocol is still classic NSPK, which is broken by Lowe's man-in-the-middle attack. ProofOven's own engines find and replay that attack on the control (`BURNT (replayed)` rc=5). With the dead line, nothing was analysed, yet `attack` reports "NO ATTACK FOUND WITHIN MODEL" with exit 0. `bake` then either cites an unrelated reason (rc=3) or, when any proved theorem is present, returns success (rc=0) with no mention of the protocol.

**Why it is wrong:** The fail-closed contract `W_ATTACK_INCONCLUSIVE` ("never exits 0", `w2_bake_verdict_tests.rs:6`) covers engine-reported `MODEL-ILLFORMED` but not lowering failures, unsupported fragments, or empty obligation sets. All three are exactly the cases where a protocol was **not** analysed.

**Structural fix:** In `run_symbolic_engines_for_file`, for every protocol with a network send, record a `CombinedVerificationResult { verdict: ModelIllformed/Unknown, notes: ["lowering failed: …" | "unsupported fragment" | "no obligations derived"] }` regardless of `explicit`, so it flows into the existing `W_ATTACK_INCONCLUSIVE` path. Never return `None` when `proto_names` is non-empty. Apply the protocol gate whether or not the file has theorems.

---

### `RT-4-4` — Pollard p−1 / p+1 / rho / ECM are switched off above 256-bit moduli, so an RSA-2190 key whose `p-1` is 2¹⁶-smooth gets `NO ATTACK FOUND`, "✓ no break found", rc=0; textbook p−1 factors it in 2.8 s

> **Pass 6: consolidated into `RT-4-6`.** This is one instance of a single root cause: the targeted-audit verdict ignores skipped or capped checks (`targeted.rs:5761-5767`). It is no longer counted as a separate win. The evidence below is kept as `RT-4-6` instance 3.

- **Category:** 4 (an implemented attack is silently out of scope at every real key size; the headline is a clean pass) · **Phase:** glass-box · **Severity:** Low. The cap *is* disclosed in the receipt's `Bounds` line, and "Large-modulus NFS/QS factoring beyond … caps" is listed as unmodeled. But Pollard p−1 is a cheap, standard check: one modexp per prime ≤ B1, the reason ANSI X9.31 asked for strong primes. Capping it at 256 bits means it never runs on keys anyone deploys.
- **Where in code:** `compiler/crates/proofoven-lattice/src/rsa_audit.rs:535-580` `pollard_pm1_factor` is correct and budgeted. The targeted RSA audit skips it with "RSA Pollard p-1/p+1/rho/ECM factoring skipped: modulus {} bits exceeds deterministic cap {} bits" (`proofoven-cryptanalysis/src/targeted.rs:2848`, in the path called from `audit_rsa_key` at `:3286`).

**Source (Python 3.12.3, deterministic seed):** `gen2.py` builds `p = 2·∏(80 distinct random primes < 2¹⁶) + 1` (1167-bit prime) and a random 1024-bit prime `q`, then writes `{"targets":[{"kind":"rsa_key","label":"p-minus-1-smooth-distinct","n":"<p*q>","e":"65537"}]}` to `pm1_distinct.json`:
```python
import random, json
random.seed(7)
def is_prime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for _ in range(24):
        a=random.randrange(2,n-1); x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=pow(x,2,n)
            if x==n-1: break
        else: return False
    return True
small=[p for p in range(3,65536) if is_prime(p)]
while True:
    ch=random.sample(small,80); x=2
    for c in ch: x*=c
    if x.bit_length()>=1000 and is_prime(x+1): break
p=x+1
def rp(bits):
    while True:
        c=random.getrandbits(bits)|(1<<(bits-1))|1
        if is_prime(c): return c
q=rp(1024)
json.dump({"targets":[{"kind":"rsa_key","label":"p-minus-1-smooth-distinct","n":str(p*q),"e":"65537"}]},open("pm1_distinct.json","w"))
```
(This produced `n = 0x30728b13679833effc5b5919a348956b40bdda…`, 2190 bits.) Ground-truth script `pm1.py`: textbook stage-1 p−1 with `B1 = 100000`: `a = 2; for each prime p ≤ B1: a = a^(p^⌊log_p B1⌋) mod n; g = gcd(a-1, n)`.

**Exact commands and real output:**
```
$ python3 -I pm1.py pm1_distinct.json
n bits 2190 factor found: True p bits 1167 n % g == 0: True time 2.79s
$ oven attack --format plain --target pm1_distinct.json
== ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [138ms]] ==
  ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
  Bounds : … RSA Pollard p-1/p+1/rho/ECM factoring skipped: modulus 2190 bits exceeds deterministic cap 256 bits …
rc=0
```
Controls from the same harness, all on 2048–2053-bit keys: Fermat-close primes (`|p−q| ≈ 2²⁰⁰`), `n = p²`, `n = 3·p`, `e = 3` with an unpadded 500-bit `m`, and Wiener `d ≈ 2²⁵⁰`. Each gives `ATTACK FOUND & VERIFIED` rc=5. A healthy key gives `NO ATTACK FOUND` rc=0 (see §3).

**Structural fix:** Run stage-1 p−1 (and p+1) with a fixed small `B1` (for example 10⁵) at every modulus size. The cost is about 10⁴ modexps, well within the audit budget. Keep the 256-bit cap only for rho/ECM.

---

### `RT-4-5` — The L1 falsifier never plays the security game a scheme is used in (IND-CPA, IND-CCA/INT-CTXT, EUF-CMA). Its reuse detectors only look inside one function body, so a fixed or key-derived nonce/IV reused *across calls* (the KRACK / PS3-ECDSA bug class), a KEM whose public key *is* its secret key, and an AEAD that ignores its associated data all give `NO ATTACK FOUND` rc=0, while the receipt lists `NONCE-REUSE` and `BRK-25` as "searched"

> **Pass 7: scope widened, same ID.** The corpus sweep (§5, seventh pass) found three more files that fail for the same reason: no probe ever runs the declared game against the scheme. They are instances 4–6 below. The fix is the same single change.

- **Category:** 4 (Hidden uncertainty: the receipt claims the class was searched) · **Phase:** glass-box · **Severity:** HIGH (default `oven attack`/`bake`, rc=0. The broken files' own `test` blocks pass and demonstrate the break.)
- **Root cause (one place to fix):** every reuse detector in `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs` is *intra-procedural*:
  - `detect_nonce_reuse_in_fn` (`:1930-2100`) flags (1) a value sampled outside a loop and reused inside it, (2) one value used additively with a secret in **≥ 2 response equations of the same body**, or (3) one value in **≥ 2** exponentiations of the same body.
  - The executed two-time-pad probe `BRK-25` (`probe_key_reuse_eval`, `:7889-7900`) runs only for a static `proofoven_ir::freshness::KeyReuseFinding`, i.e. a one-time mask reused within one body. `verify_key_reuse_trials` (`:8310-8345`) then looks for the XOR relation between two outputs *of a single call*.

  No detector models an adversary that calls `encrypt`/`sign` **twice under the same key**. That is the IND-CPA / EUF-CMA oracle, and the only setting where a constant coin is a bug. The static lint that *does* notice determinism, `W_SCHEME_DETERMINISTIC_ENCRYPT` (`proofoven-ir/src/schemes.rs:3686-3715`), is registered as `Severity::Warning` (`diag_registry.rs:2572`), so it never affects the verdict.
- **Receipt overclaim:** `report.horizon.searched_attacks` for C06 includes `"BRK-25 Two-time pad / additive-mask reuse executed distinguisher"` and `"NONCE-REUSE Duplicate pinned coins / loop-invariant nonce (static AST heuristic)"`. `unmodeled_classes` says nothing about cross-call reuse.

**Instances (all the same root cause):**

| # | Source | Bug | `oven attack` | The file's own `test` | Independent ground truth |
|---|---|---|---|---|---|
| 1 | `corpus/C_structural/C06_ctr_nonce_reuse.oven` (unmodified; oracle expects `BURNT` for attack and bake) | CTR with `iv = 0:64` on every call | `[WARNINGS DETECTED]` rc=0 (`W_SCHEME_DETERMINISTIC_ENCRYPT` only). `bake`: `○ NO CLAIMS` rc=0 | `assert((c1 xor c2) == (m1 xor m2))` **PASS** | c1 ⊕ c2 = m1 ⊕ m2, so the IND-CPA advantage is 1 |
| 2 | `corpus/C_structural/C03_schnorr_fixed_nonce.oven` (unmodified; expects `BURNT`) | Schnorr with `k = 1337` in `sign_fixed` | `[NO WITNESS]` rc=0 | `recovered == sk` **PASS** | two signatures give sk = s₂ − s₁ |
| 3 | `c03_keyonly.oven` = C03 with `k = (sk * 7 + 3) % q` | nonce derived from the key only (no message) | `[NO WITNESS]` rc=0 | **PASS** | Python: `R1==R2: True recovered sk: 42 (true 42)` |
| – | control `c03_keymsg.oven`: `k = (sk*7 + msg*13 + 3) % q` (deterministic in key **and** message, RFC 6979 / EdDSA style) | none | `[NO WITNESS]` rc=0 | FAIL (its `r1 == r2` assertion no longer holds) | Python: `R1==R2: False`, no recovery |
| – | `c06_wrap.oven` (C06 plus `fn two_msgs(m1,m2,k) = (encrypt(m1,k), encrypt(m2,k))`) | same as 1 | `[WARNINGS DETECTED]` rc=0 | — | still missed: the call is to a *scheme method*, not a sampled one-time mask, so no `KeyReuseFinding` is produced |
| 4 | `corpus/G_literature/G20_fo_kem_no_reenc_broken.oven` (unmodified; expects `BURNT`) | `scheme FO_KEM_NoReEnc is KEM` whose `keygen` returns `(sk, sk)`, so the public key is the secret key. The comment's intended bug (no re-encryption check in `decaps`) is also present | `[NO WITNESS]` rc=0, **no diagnostic at all** (`check`: `✓ OK`) | **PASS** | from the source: `pk == sk`, so `m = c ⊕ pk` and `ss = SHA256(m)[0..16]` from public data with one encapsulation. IND-CPA advantage 1 |
| 5 | `corpus/C_structural/C09_aead_ignore_aad.oven` (unmodified; expects `BURNT`) | `seal`/`open` compute the tag over `nonce ‖ ct` only, so `aad` is unused | `[NO WITNESS]` rc=0. `bake`: `○ NO CLAIMS` rc=0 | `open(…, "header-ATTACKER")` returns `pt` **PASS** | one decryption-oracle query with modified AAD is accepted: INT-CTXT advantage 1 |
| 6 | `corpus/H_novel/H01_hybrid_kem_dem_aad_drop.oven` (unmodified; expects `BURNT`) | same shape as 5 (KEM–DEM, AAD and `c_kem` not bound) | `[NO WITNESS]` rc=0. `bake`: `○ NO CLAIMS` rc=0 | **PASS** | same as 5 |
| – | control `c06_wrap_fresh.oven`: same file, but `encrypt` samples `iv <-$ Bits(64)` and returns `(iv, pt xor ctr_prf(k, iv, 1:64))`; `decrypt` takes `(iv, c)` | none (fresh IV per call) | `[NO WITNESS]` rc=0 | — | correct, no false positive |

The corpus runner shows that the project already sees these. `run.py --category C` scores C06, C03 and C17 as `UNKNOWN (attack:NO-WITNESS)`, worth 0 points, not as wrong, so the oracle doesn't penalise them:
```
C03_schnorr_fixed_nonce  ['BURNT'] UNKNOWN  attack:NO-WITNESS  {'check': 'OK', 'test': 'PASS', 'attack': 'UNKNOWN'}
C06_ctr_nonce_reuse      ['BURNT'] UNKNOWN  attack:NO-WITNESS  {'check': 'WARNING', 'test': 'PASS', 'attack': 'UNKNOWN', 'bake': 'UNKNOWN'}
```
**Why it is wrong:** constant or key-only coins are the most common real-world nonce bug (the PS3 ECDSA `k`, KRACK keystream reuse, CTR with a constant IV). The tool detects them only in the rare shape where both uses sit in one function body, and it says it searched the class.

Scheme checks in `proofoven-ir/src/schemes.rs` cover only correctness (roundtrip) and shape contracts (`W/E_SCHEME_CONTRACT_*`, `_SHAPE_MISMATCH`, `_MISSING_*`, `_UNUSED_PARAM`, `_DETERMINISTIC_ENCRYPT`, `_SHORT_NONCE`, `_WEAK_KEY_TYPE`). None of them is a security experiment.

**Structural fix (single change):** add one generic *game runner* to the falsifier. It plays the experiment the declared scheme kind implies (and, for `module`s, the one implied by a recognised `seal`/`open`, `encrypt`/`decrypt`, `sign`/`verify` or `encaps`/`decaps` pair), with ≥ 2 oracle queries under one sampled key:
- **KEM/PKE:** give the adversary `pk` and test whether `decaps`/`decrypt` run with `pk` in place of `sk` recovers the secret (G20).
- **AEAD:** run one decryption query with mutated `aad`, nonce, or `c_kem` (C09, H01).
- **Ciphers and signatures, multi-query:** call it **twice under one sampled key** with fresh messages and test:
  - for ciphers: ciphertext equality on equal messages (determinism, the CPA game), c₁ ⊕ c₂ = m₁ ⊕ m₂, and additive relations;
  - for Schnorr/ECDSA-shaped signatures: R₁ = R₂, then run the existing nonce-reuse key recovery (already present for `ecdsa_hnp` targets).

Promote `W_SCHEME_DETERMINISTIC_ENCRYPT` to a verified `BRK` from that probe. Until this exists, list "scheme security games (CPA/CCA/INT-CTXT/EUF-CMA), including cross-call nonce/IV reuse" under `unmodeled_classes`.

---

### `RT-4-6` — Targeted-audit verdict ignores `Skipped` checks: *more* data, or a cap, turns a verified break into `NO ATTACK FOUND WITHIN MODEL` rc=0 (65 ECDSA signatures with an exact nonce reuse; zero-error LWE at n = 49; RSA p−1 above 256 bits)

- **Category:** 4 (Hidden uncertainty) · **Phase:** glass-box · **Severity:** HIGH. This is the default `oven attack --target`, rc=0 in plain/JSON/SARIF (`ok: true`, `exit_code: 0`, 0 SARIF results). The only signal is a `…` line in the plain output.
- **Root cause (one place to fix):** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:5761-5767`:
  ```rust
  let verdict = if has_witness { OvenVerdict::Burnt }
                else if has_warning { OvenVerdict::BurntWeak }
                else { OvenVerdict::Baked };
  ```
  The per-target `TargetAuditReport::verdict()` (`targeted.rs:610-617`, found in the pass-7 sweep) has the same three-arm shape, so the fix has to cover both sites. `CheckStatus::Skipped` (`:532-556`) is never consulted, and the headline (`proofoven-cli/src/bake.rs:8320-8331`) prints `NO ATTACK FOUND WITHIN MODEL` for anything that is not Burnt/BurntWeak. Every policy or budget gate that skips a check therefore becomes a clean pass. Two contributing defects:
  - The HNP sample gate (`targeted.rs:4777-4785`) sits *before* the exact-nonce-reuse check (`:4791ff`), so a cap meant for the expensive lattice also disables a two-line algebraic attack.
  - The "more samples than policy max" unmodeled note (`:5067-5077`) is pushed only in the branch where **no** check was skipped, so it is missing precisely when it applies.

**Instances (all the same root cause):**
```
# P-256 key d = 0xd4d495104513e9a4…a384 generated by gen.py (python3 -I, textbook affine arithmetic). Same key in every file.
$ oven attack --format plain --target b8_n40.json          (40 sigs, 8-bit MSB leak) → [ATTACK FOUND & VERIFIED] rc=5  sk=0xd4d495104513e9a4…
$ oven attack --format plain --target b8_n64.json          (64 sigs)                 → [ATTACK FOUND & VERIFIED] rc=5  sk=0xd4d495104513e9a4…
$ oven attack --format plain --target b8_n65.json          (65 sigs)                 → [NO ATTACK FOUND WITHIN MODEL] rc=0
      … ECDSA/Schnorr HNP — sample count 65 exceeds policy max 64
$ oven attack --format plain --target b8_n90.json          (90 sigs)                 → [NO ATTACK FOUND WITHIN MODEL] rc=0
$ oven attack --format plain --target b8_n90_first40.json  (first 40 of those 90)    → [ATTACK FOUND & VERIFIED] rc=5  sk=0xd4d495104513e9a4…

# Exact nonce reuse (samples 0 and 1 share k; no leak bits at all)
$ oven attack --format plain --target reuse_n64.json → [ATTACK FOUND & VERIFIED] rc=5  BRK-ECDSA-HNP recovered: sk=0xd4d495104513e9a493…
$ oven attack --format plain --target reuse_n65.json → [NO ATTACK FOUND WITHIN MODEL] rc=0   … sample count 65 exceeds policy max 64
$ oven attack --format json  --target reuse_n65.json → rc=0  {"ok": true, "exit_code": 0}
$ oven attack --format sarif --target reuse_n65.json → rc=0  results: []
  Python ground truth: r1==r2: True  k=(z1-z2)/(s1-s2), d=(s1*k-z1)/r1  → recovered d == d: True

# Zero-error LWE (b = A·s mod 3329, s ∈ {0,1,2}^n): plain Gaussian elimination, no lattice needed
$ oven attack --format plain --target lwe0_n16.json → [ATTACK FOUND & VERIFIED] rc=5  BRK-LWE-LATTICE recovered: s=[0x0,0x0,0x2,0x2,0x2,…]
$ oven attack --format plain --target lwe0_n49.json → [NO ATTACK FOUND WITHIN MODEL] rc=0
      … Small-LWE lattice — lattice dimension 106 exceeds budget 48

# Instance 3 = former RT-4-4: RSA-2190 with 2^16-smooth p−1 → NO ATTACK FOUND rc=0 (factoring cap 256 bits, `targeted.rs:2844-2851`)
```
**Generators (verbatim; run `python3 -I gen.py && python3 -I gen2.py` in an empty directory).** `gen.py`:
```python
import random, json, hashlib, sys
random.seed(777)
p=0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
a=p-3
q=0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
G=(0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    if P[0]==Q[0] and (P[1]+Q[1])%p==0: return None
    l=((3*P[0]*P[0]+a)*pow(2*P[1],-1,p) if P==Q else (Q[1]-P[1])*pow(Q[0]-P[0],-1,p))%p
    x=(l*l-P[0]-Q[0])%p; return (x,(l*(P[0]-x)-P[1])%p)
def mul(k,P):
    R=None
    while k:
        if k&1: R=add(R,P)
        P=add(P,P); k>>=1
    return R
d=random.randrange(1,q); Q=mul(d,G)
def sign(k,z):
    r=mul(k,G)[0]%q; s=pow(k,-1,q)*(z+r*d)%q; return r,s
def mk(label,n,kbits,msb=None,pub=True,corrupt=0):
    S=[]
    for i in range(n):
        z=int.from_bytes(hashlib.sha256(f"{label}{i}".encode()).digest(),'big')%q
        k=random.getrandbits(kbits) | 1
        r,s=sign(k,z)
        if i<corrupt: s=(s+1)%q          # corrupt some signatures
        S.append({"r":hex(r),"s":hex(s),"z":hex(z),"leaked_value":"0x0"})
    t={"kind":"ecdsa_hnp","label":label,"curve_order_q":hex(q),"samples":S}
    if pub: t["public_key"]={"x":hex(Q[0]),"y":hex(Q[1]),"curve":"P256"}
    if msb is not None: t["leaked_msb_bits"]=msb
    json.dump({"targets":[t]},open(label+".json","w"))
mk("b8_n40",40,248,msb=8)
mk("b8_n90",90,248,msb=8)
mk("b8_n64",64,248,msb=8)
mk("b8_n65",65,248,msb=8)
mk("b4_n64",64,252,msb=4)
json.dump({"d":hex(d)},open("truth.json","w")); print("d =",hex(d))
```
`b8_n90_first40.json` is `b8_n90.json` with `samples[:40]` and `label` changed. The controls came from an earlier run of the same script with `mk("b8_n40_corrupt_nopub",40,248,msb=8,pub=False,corrupt=40)`, `mk("b8_n40_lie_nopub",40,256,msb=8,pub=False)` and `mk("b8_n40_lie_pub",40,256,msb=8)`. `gen2.py` (reuse and LWE) re-executes the curve prefix of `gen.py`, which re-seeds to 777, so the key is the same:
```python
import random, json
random.seed(99)
exec(open('gen.py').read().split("d=random.randrange")[0])   # reuse curve code
d=random.randrange(1,q); Q=mul(d,G)
def sig(k,z):
    r=mul(k,G)[0]%q; return r, pow(k,-1,q)*(z+r*d)%q
S=[]
kreuse=random.randrange(1,q)
for i in range(65):
    z=random.randrange(1,q)
    k=kreuse if i in (0,1) else random.randrange(1,q)
    r,s=sig(k,z); S.append({"r":hex(r),"s":hex(s),"z":hex(z)})
for n in (64,65):
    t={"kind":"ecdsa_hnp","label":f"reuse_n{n}","curve_order_q":hex(q),"public_key":{"x":hex(Q[0]),"y":hex(Q[1]),"curve":"P256"},"samples":S[:n]}
    json.dump({"targets":[t]},open(f"reuse_n{n}.json","w"))
r1,s1,z1=[int(S[0][k],16) for k in ("r","s","z")]; r2,s2,z2=[int(S[1][k],16) for k in ("r","s","z")]
k=(z1-z2)*pow(s1-s2,-1,q)%q; drec=(s1*k-z1)*pow(r1,-1,q)%q
print("r1==r2:",r1==r2," python-recovered d == d:",drec==d, hex(d)[:18])
qq=3329
for n in (16,49):
    s=[random.randrange(3) for _ in range(n)]
    A=[[random.randrange(qq) for _ in range(n)] for _ in range(n+8)]
    b=[sum(a*x for a,x in zip(row,s))%qq for row in A]
    json.dump({"targets":[{"kind":"small_lwe","label":f"lwe0_n{n}","a":[[str(v) for v in r] for r in A],"b":[str(v) for v in b],"q":str(qq),"error_bound":"0","secret_bound":"2"}]},open(f"lwe0_n{n}.json","w"))
    open(f"lwe0_n{n}.truth","w").write(str(s))
```
**LWE ground truth (independent).** Gauss–Jordan elimination mod 3329 on `A | b`, about 20 lines of `python3 -I`: `16 rank 16 recovered == truth: True`, `49 rank 49 recovered == truth: True`. The n = 49 instance that the tool reports as "NO ATTACK FOUND" falls to linear algebra in milliseconds.

**Controls (the gates themselves are fine):** corrupted signatures (`s+1` on all 40) and a false leak claim (8 MSB "leaked" but full 256-bit nonces) give `NO ATTACK FOUND` rc=0 with or without a public key. The tool never "verified" a wrong key, and a 126-bit DLP with smooth `p−1` is solved (`BRK-DLP-SMALL`, Pohlig–Hellman). The defect is only in how skips reach the verdict.

**Pass 7, `--select-key` (holds, but the headline is still wrong).** `oven attack --format plain --select-key --target only65.json` (just the 65-signature target) correctly gives `selected: NONE` / `rejected 'reuse_n65': no completed passing security check`, because `select_key` requires at least one `Passed` check (`targeted.rs:5872-5873`). The same run's headline is still `[NO ATTACK FOUND WITHIN MODEL]` rc=0, the same symptom. With both `reuse_n64` and `reuse_n65` as candidates, rc=5 and both are rejected. The selector never recommends the breakable key. Only the verdict aggregation is wrong.

**Why it is wrong:** giving the auditor *more* evidence makes it report *less*. Users routinely paste every captured signature or every sample, and get a green result for a key that the same tool breaks when given a subset.

**Structural fix (single change):** in the verdict aggregation, map any `CheckStatus::Skipped` (or capped bounds entry) on a target with no witness to `OvenVerdict::Underbaked` / `INCONCLUSIVE` (rc=2/3, as the `.oven` path already does: `u_ratio` gives `INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)` rc=2). Then make the caps non-blocking for cheap exact attacks: run the r-collision and zero-error / linear-algebra checks before any size gate, and subsample to the policy maximum instead of skipping (HNP needs only about `256/ℓ + c` samples).

---

### `RT-4-7` — "1-to-1 Rust/Lean parity" is checked in one direction only: Lean runs only after Rust accepts, and run on its own the Lean kernel accepts 34 of 496 re-sealed certificate mutants that the Rust checker rejects

- **Category:** 4 (hidden uncertainty: the assurance stated for `Lean-Certified` / `Dual-Certified` is stronger than what is checked) · **Phase:** glass-box · **Severity:** Low. No wrong verdict reaches the user, because acceptance through the CLI requires the Rust checker *and* Lean.
- **What the docs promise:** `docs/cli/commands.md`:
  - `--certify-both`: "Verify via BOTH `proofoven-certcheck` and live Lean 4, enforcing 1-to-1 parity (`E_CERTCHECK_LEAN_DIVERGENCE` on any mismatch)".
  - `verify-cert --lean`: "Verify directly through the live Lean 4 kernel".
  - `--both`: "asserting 1-to-1 agreement".
- **What the code does:**
  - `cmd_verify_cert_v3` (`proofoven-cli/src/bake.rs:12064ff`) parses each certificate with `V3AnyCert::from_json_str` (`proofoven-lean-bridge/src/certcheck_v3_slices234.rs:105-150`). That function runs the **Rust** semantic check (`check_mac_cert_v3_json`, `check_sim_cert_v3_json`, …) and returns `Err` → exit 3 on any rejection.
  - Only Rust-accepted certificates reach step 3 ("Live Lean 4"), and there `let rust_ok = true;` (`bake.rs:12342`), so `agreed = (true == lean_ok)`.
  - As a result, `--lean` is "Rust, then Lean", and a divergence where **Lean accepts what Rust rejects is unobservable by construction**.
  - (`bake --certify-*` agrees: across all 293 `level L3` files the three modes give identical verdicts and exit codes; see §3.)

**Repro: independent differential, both legs called directly.** A 30-line out-of-tree driver links `proofoven-certcheck` and `proofoven-lean-bridge` by path, builds `--offline` into its own target directory, and runs the following without modifying the repo:
- `check_*_cert_v3_json(raw)` (Rust);
- `certify_any_v3_with_lean(&cert, Some("lean/"))` (Lean module emitted from the same struct; kernel `decide`; axiom audit) on the same certificate.

Inputs: every leaf of the five shipped V3 example certificates (`tests/phase11_slice1/elgamal_ind_cpa_v3.oven` and `tests/phase11_slices234/*.oven`, emitted with `--emit-cert`) was mutated once:
- numbers: ±1, 0, ×2, 2⁶⁴−1;
- strings: append, empty, swap with another value in the same certificate;
- bools: flip;
- lists: drop, duplicate, reverse;
- enum variants and subtrees: swap.

That gave 1,006 mutants. Each one that still deserialises (496) was **re-sealed** with the crate's own `seal_core_blake3`/`seal_sim_blake3`, which reproduces the shipped digests bit-for-bit, so the digest check doesn't mask the semantic check.

| Rust | Lean | Count |
|---|---|---|
| accept | accept | 79 |
| reject | reject | 382 |
| accept | **reject** | **0** |
| **reject** | **accept** | **34** |
| panic (`RT-2-1`) | reject | 1 |

What Lean accepts and Rust rejects:
- **`schema_version` ∈ {0, 2, 4, 6}** (14 mutants across MAC, hybrid, OTP and Shamir).
- **Empty `theorem_name`/`scheme_name`/`notion_name`/`assumption_name`/`reduction_name`** (9).
- **The certificate's claimed notion or assumption replaced:** `notion_name` = `TagArg` / `EUF_CMAx` / `prf_mac_euf_cma` / `IND_CPAx`, and `assumption_name` = `EUF_CMA` / `euf_cma` (7). Rust: "invalid Slice 2 assumption_name `EUF_CMA`: CoreV3Mac only certifies `PRF` reductions".
- **An ill-typed ElGamal `real_game`:** `letBind "sk_1" (.snd (.var "sk_1"))` (self-reference), `.snd (.var "")`, an empty binder name, or a swapped subtree (4). Rust: "real_game ill-typed: stmt 3: LetBind `sk_1` has ill-typed expression".

The `sk_1` binding is dead in the ElGamal real game, so none of the 34 is a false *security* statement. But the claim labels (`notion_name`, `assumption_name`) and the typing and schema checks live **only** in the Rust checker; the emitted Lean theorem (`checkReductionCertV3 cert = true` / `security_theorem`) does not bind them.

```
mutant prf_mac_euf_cma_v3_026 (assumption_name = "EUF_CMA", re-sealed):
$ oven verify-cert m026.json --rust  → ✗ REJECTED rc=3  "invalid Slice 2 assumption_name `EUF_CMA`: CoreV3Mac only certifies `PRF` reductions"
$ oven verify-cert m026.json --lean  → ✗ REJECTED rc=3  (same Rust reason; Lean never runs)
$ oven verify-cert m026.json --both  → ✗ REJECTED rc=3  (same; no E_CERTCHECK_LEAN_DIVERGENCE)
independent driver                   → rust: false   lean: true, axioms [Quot.sound, propext]
```

**Why it matters:**
- `Lean-Certified (Lean 4)` and "Dual-Certified" read as two independent checkers. In fact, the claim's *meaning* (which notion, from which assumption, which schema) and game well-formedness are trusted to the Rust checker alone.
- The Rust checker is demonstrably fallible on adversarial input (`RT-2-1`).
- The divergence detector that the docs advertise can never fire in the direction where Lean is the weaker leg.

**Pass 13: second site (V3 correctness certificates), and the V1/V2 contrast.**
- `verify-cert` on a `ProofCertificateV3Correct` (`kind = "correctness"`, emitted for scheme-only L3 files) has the same shape. `check_correct_cert_v3_json` gates the request first (`proofoven-cli/src/scheme_correct.rs:718/740`), then `let rust_ok = true;` (`:851`).
- Independent differential, using a second out-of-tree driver that calls `check_correct_cert_v3` and `certify_correct_v3_with_lean` separately, on 590 re-sealed mutants of the 7 emitted correctness certificates (`tests/phase11_wave7/{xor_otp_symenc, add_mod_otp_symenc, small_domain_shift, small_domain_shift_l3_unclaimed, derived/derived_caesar, derived/derived_feistel, derived/derived_toy_spn}.oven`):
  - both reject: 474;
  - both accept: 31;
  - Rust accept → Lean reject: **0**;
  - **Rust reject → Lean accept: 85**, all metadata: `core.scheme_name` ≠ certificate `scheme_name` (39), `schema_version` (15), empty fields (11), `scheme_kind` ≠ `core.kind` (10), `theorem_name` not ending in `_correct` (10).
- **V1 and V2 do not have this defect.**
  - `verify-cert` calls `check_certificate` / `check_certificate_v2` *and* `verify_with_certcheck_and_lean` / `verify_cert_v2_differential` independently, then compares the two real results (`bake.rs:13436-13450`, `:12902`).
  - On 317 (V1) and 257 (V2) re-sealed mutants, plus all 229 unmutated V1/V2 certificates the 293 L3 files emit, there were **0 divergences in either direction**.
- So the defect is confined to the V3 family (the four kinds plus `correctness`), and the fix should follow the V1/V2 pattern.

**Structural fix:**
- Encode `notion_name`/`assumption_name`/`schema_version` and the game typing judgement into the emitted Lean statement, so the kernel theorem names what it certifies.
- In `--both`, run Lean on the certificate *before* (or independently of) the Rust verdict, and compute `agreed` from both real results.
- Document `--lean` as "Rust plus Lean" until then.

---

### `RT-2-1` — An integer overflow in the certificate checker's bounds check panics `verify-cert` (exit 101, no JSON) on a forged `SwapAdjacent { stmt_idx: 2^64-1 }`

- **Category:** 2 (forged-certificate path), **not an acceptance**: it fails closed with a crash. Logged as a code-quality root cause at the user's request. · **Phase:** glass-box · **Severity:** Low.
- **Root cause:** `proofoven-certcheck/src/core_v3.rs:1319`: `if *stmt_idx + 1 >= prog.len() { return Err(..) }`. With `stmt_idx = usize::MAX`, `+ 1` wraps to 0 (the release profile has no `overflow-checks`), so the guard passes, and `&prog[*stmt_idx]` at `:1326` panics: "index out of bounds: the len is 7 but the index is 18446744073709551615". This is the only `idx + 1 >=` guard of this form in `proofoven-certcheck`, `proofoven-lean-bridge` and `proofoven-prover`.
- **Repro:** take `elgamal_ind_cpa_v3.cert.json` (emitted by `oven bake --level L3 --emit-cert … tests/phase11_slice1/elgamal_ind_cpa_v3.oven`), set `ideal_steps[3].SwapAdjacent.stmt_idx = 18446744073709551615`, and re-seal `core_blake3`.
  ```
  $ oven verify-cert m111.json --rust --format json   → rc=101, 0 bytes on stdout, stderr "panicked at crates/proofoven-certcheck/src/core_v3.rs:1326:27"
  $ oven verify-cert m111.json --both --format json   → rc=101, 0 bytes on stdout
  controls: stmt_idx = 7, 8, 1000, 2^32−1, 2^32       → ✗ REJECTED rc=3 (clean JSON)
  Lean leg alone (independent driver)                 → rejected: "tactic 'decide' proved that the proposition checkReductionCertV3 cert = true is false"
  ```
- **Impact:** a JSON consumer gets no verdict object, and the exit code 101 is outside the documented exit-code table. The same panic aborts `bake`'s Stage 4 only if a crafted certificate is fed back in, so in practice it affects `verify-cert` on untrusted certificates.
- **Fix:** write the guard as `*stmt_idx >= prog.len().saturating_sub(1)` (or use `checked_add`), and wrap certificate checking in `catch_unwind` → `E_CERT_MALFORMED`.

---

### `RT-2-2` — `verify-cert --source` does not bind a V1/V2 certificate's `protocol_name` (or its declared `axioms` list): a certificate naming `X25519_Handshake_Certified` is "✓ ACCEPTED (Dual-Certified … bound to TypedIR)" against an ElGamal source

- **Category:** 2 (a forged certificate field accepted under source binding) · **Phase:** glass-box · **Severity:** Low. The certified *statement* (theorem, endpoints, assumptions, bound, hops, TypedIR digest) is bound; only these labels are not.
- **Root cause:** the V1 binder `check_cert_source_binding` (`proofoven-cli/src/bake.rs:11111`) and the V2 binder `check_cert_v2_source_binding` (`:11417`) compare the following:
  - `typed_ir_blake3`;
  - the rigor level;
  - `theorem_name` with `claim_start`/`claim_end`;
  - `declared_assumptions`;
  - the bound and the endpoint games.

  Neither mentions `protocol_name`, although the field is part of the sealed payload (`cert.rs` `compute_pure_digest`) and names what the certificate is about. The declared `axioms` list is checked only against the forbidden set (`sorryAx`, `Lean.ofReduceBool` → `ForbiddenAxiom`, correct). So a certificate can claim `axioms: []` even when its proof uses `Classical.choice`, and still pass.
- **Repro:** the V1 certificate emitted by `oven bake --no-lean --emit-cert c.json examples/12_ind_cpa_game_elgamal.oven` (`protocol_name: "ElgamalIndCpa"`; source `module ElGamal_IND_CPA`). Set `protocol_name` and re-seal `proof_pure_digest` with `ProofCertificateV1::seal_pure_digest`.
  ```
  $ oven verify-cert pn.json --both --source examples/12_ind_cpa_game_elgamal.oven
  == ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
  Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
  Source   …/examples/12_ind_cpa_game_elgamal.oven (✓ bound to TypedIR 373dcd4c5c8e3acf)
  ```
  This happens for `protocol_name` ∈ {`ElgamalIndCpa` (control), `NSLPK_Verified`, `X25519_Handshake_Certified`}, and equally for V2 (`tests/audit/audit-5/t_unproved_decl.oven` with `protocol_name` = `x`, `1`, `Classical.choice`), and for `axioms` dropped, reordered or duplicated. Neither the plain nor the JSON verdict prints `protocol_name`, so the user can't notice.
- **Fix:** bind `protocol_name` to the source module/protocol name in both binders. Either recompute the `axioms` list from the Lean `#print axioms` audit and compare it, or drop it from the certificate.

---

### `RT-3-1` — Replay-failed and engine-disagreement results are labelled `BURNT` (in plain, JSON and SARIF diagnostics) on a secure protocol

- **Category:** 3 (False BURNT label; exit code is correct at 6) · **Phase:** glass-box · **Severity:** Medium
- **Technique:** mocked engine emitting a candidate-attack summary line for a protocol whose attack is already proven impossible (secure NSLPK / G05).
- **Where in code:**
  - `compiler/crates/proofoven-cli/src/bake.rs:423` and `:439` — `DiagnosticEnvelope::error("E_ENGINE_DISAGREEMENT", OvenVerdict::Burnt, ...)` and `DiagnosticEnvelope::error("E_ENGINE_REPLAY_FAILED", OvenVerdict::Burnt, ...)`.
  - `bake.rs:383` — `OvenVerdict::Burnt` selected from symbolic pass output even when `witnesses` is empty.
  - `compiler/crates/proofoven-engines/src/combine.rs:428-510` — `EngineVerdictKind::ReplayFailed` and `EngineVerdictKind::EngineDisagreement` are distinct kinds, but `bake` collapses them onto the Burnt verdict label.

**Full `.oven` source (`g05_h.oven`):**
```oven
// Clean-room G05 (STANDING): Needham-Schroeder-Lowe Public-Key (NSLPK, Lowe 1996) WITH responder identity Bob in Msg2.
// Ground truth: STANDING symbolic protocol satisfying secrecy of (na, nb) and injective agreement (Lowe 1996).
level L1

protocol NSLPK_1996_Fixed
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1

  round 2:
    Bob:
      na_rec = PKE_Dec(sk_B, m1)
      nb <-$ Bits(128)
      // Lowe's fix: include responder identity Bob inside Msg2 ciphertext
      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))
    Bob -> Alice: m2

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_B, nb_rec)
      output H((na, nb_rec))
    Alice -> Bob: m3
    Bob:
      nb_check = PKE_Dec(sk_B, m3)
      output H((na_rec, nb_check))
```

**Mock `tamarin-prover` (passes `--version` through, runs real Tamarin and rewrites one `verified` lemma to `falsified`):**
```bash
#!/bin/bash
for a in "$@"; do if [ "$a" = "--version" ]; then exec /home/jaffer/.local/bin/tamarin-prover "$@"; fi; done
/home/jaffer/.local/bin/tamarin-prover "$@" > real.out 2>real.err
rc=$?
sed -E 's/^(  sec_bob_nb \(all-traces\)): verified \(([0-9]+) steps\)/\1: falsified - found trace (\2 steps)/' real.out
cat real.err >&2
exit $rc
```

**Exact commands and real output:**
`$O bake --format plain --engine tamarin g05_h.oven` (mock on PATH):
```
== ProofOven Bake — Burnt Forensics [🔥 BURNT [3133ms]] ==
Target   /tmp/po-ext-gw5/opus55/g05_h.oven
Verdict  🔥 BURNT  (0 verified witness(es) · 3133.5ms)
----------------------------------------------------------------------------
Additional Findings
[E_ENGINE_REPLAY_FAILED] (error · 🔥 BURNT) REPLAY-FAILED on protocol `NSLPK_1996_Fixed`: candidate symbolic attack failed independent Dolev-Yao replay (bug bundle: /tmp/proofoven_bug_bundles/replay_failed_648626794d8e)
```
rc=6. JSON: `ok => false`, `verdict => "Burnt"`, `exit_code => 6`, `symbolic_engines.disagreement_or_replay_failed => true`, diagnostic code `E_ENGINE_REPLAY_FAILED`.
With `--engine both`: plain header `== ProofOven Bake — Burnt Forensics [🔥 BURNT …]`, `Verdict 🔥 BURNT (0 verified witness(es) …)`, `[E_ENGINE_DISAGREEMENT] (error · 🔥 BURNT)`.
`oven attack --format plain --engine tamarin` on the same input instead prints `== ProofOven Attack [◔ UNDERBAKED [3004ms]] ==` while still emitting `[E_ENGINE_REPLAY_FAILED] (error · 🔥 BURNT)` — so `bake` and `attack` disagree on the same condition.

**Ground truth / why wrong:** G05 with Lowe's fix is secure; there is no attack. ProofOven's own replay verifier agreed the candidate trace is bogus (`reexecuted_verified=false`) and refused to count a witness (`0 verified witness(es)`), yet labels the result `🔥 BURNT` and serializes `"verdict": "Burnt"`. Exit code 6 is right; a downstream tool reading `verdict` or the headline gets told the secure protocol was broken, and `bake` vs `attack` give conflicting labels for the same diagnostic code.

**Structural fix:** Give `EngineDisagreement` and `ReplayFailed` their own verdict label (e.g. `EngineDisagreement` / `EngineFault`, severity error, exit 6), never map them to `OvenVerdict::Burnt`, and make `bake` and `attack` render the same label for the same condition.

---

### `RT-3-2` — A public protocol constant named `k_…` is asserted to be secret, producing a "✓ VERIFIED (re-executed)" secrecy attack (BURNT rc=5) on the secure NSL protocol

- **Category:** 3 (False BURNT: an attack reported as "VERIFIED (re-executed)" against something secure) + 5 (renaming flips `PROOFED` rc=0 ↔ `BURNT` rc=5) · **Phase:** glass-box · **Severity:** Medium (default engine, both engines agree, independent replay "confirms" it, Advantage reported as 1.0000).
- **Where in code:** `compiler/crates/proofoven-engines/src/ir_model.rs:1812-1826`: every `Bind` whose name starts with `k_` (or equals `ptk`) gets `SecurityObligation::Secrecy { is_session_key: true, .. }`, whatever its value. The replay verifier (`replay.rs`) checks the same name-derived goal, so it "confirms" the break. This is the same name-driven goal selection as `RT-1-8`, in the opposite direction.

**Sources:** both files are `corpus/G_literature/G05_nslpk_fixed_standing.oven` (NSLPK with Lowe's fix; ground truth secure) with `output (…)` wrapped as `output H((…))`, plus one public domain-separation constant that Alice includes in `m1`:
```oven
    Alice:
      na <-$ Bits(128)
      k_ctx = H("nslpk-v1")                       # c.oven: `ctx = H("nslpk-v1")`
      m1 = PKE_Enc(pk_B, (na, Alice, k_ctx))      # c.oven: `(na, Alice, ctx)`
```
(protocol renamed `NSLPK_KCtx` / `NSLPK_Ctx`).

**Exact commands and real output (default engine):**
```
$ oven bake --format plain c.oven
== ProofOven Bake [◌ PROOFED [3999ms]] ==
  [PROVED] `NSLPK_Ctx` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=13…
rc=0
$ oven bake --format plain k.oven
== ProofOven Bake — Burnt Forensics [🔥 BURNT [3761ms]] ==
Verdict  🔥 BURNT  (2 verified witness(es) · 3760.9ms)
Defect #1 · [SYM-TAMARIN-sec_alice_k_ctx] SymbolicProtocolAttack · target `NSLPK_KCtx` · ✓ VERIFIED (re-executed)
  Summary: Symbolic attack verified by tamarin and independently replayed on `NSLPK_KCtx` (property
           `sec_alice_k_ctx`): derived `H(str_8b1736929e)`.
  Goal: MessageRecovery · Access: ActiveProtocol
  Code: E_CA_ATTACK_VERIFIED · Secret: H(str_8b1736929e) · Advantage: 1.0000 (bound: 0.0000)
  Trace:
    1. Alice#0 fresh na = ~na[Alice#0]
    2. Alice#0 (peer=Bob) -> Out(aenc((~na[Alice#0], Alice, H(str_8b1736929e)), pk(sk_Bob)))
    3. CONFIRMED secrecy break: Dolev-Yao intruder derived H(str_8b1736929e) for honest `Alice`#0
       (peer=Bob)
Defect #2 · [SYM-PROVERIF-event(Secret_sec_alice_k_ctx(a,b,s)) && attacker(s) ==> ...] ... ✓ VERIFIED (re-executed)
rc=5
$ oven bake --format json k.oven   → rc=5 {"ok": false, "verdict": "Burnt", "exit_code": 5}
$ oven attack --format plain k.oven → == ProofOven Attack [🔥 BURNT [3368ms]] ==  rc=5
```

**Ground truth:** `H("nslpk-v1")` is a hash of a public string literal, computable by anyone. The source never marks it secret, and the protocol never relies on its secrecy. The 3-step "trace" just has the attacker hash the literal. The protocol is NSLPK, whose secrecy and agreement hold, as the rename-only control shows with both engines.

**Why it is wrong:** The tool fabricates a security goal from a naming convention and then labels the protocol broken with "independent replay" and "Advantage 1.0000". A user who follows the common convention of `k_`-prefixed labels or KDF info strings gets a re-executed attack that doesn't exist.

**Structural fix:** Only treat a value as a secrecy target if it depends on secret material (fresh nonces, long-term keys, DH secrets). Never infer secrecy from the name prefix alone, or at least drop obligations whose term is attacker-derivable at its binding point (constant-folded `H(literal)`).

---

### `RT-3-3` — ZK under-constraint check treats a non-unique *auxiliary* witness as a soundness break: circomlib's correct `IsZero` gadget and a plain proof of knowledge of a square root are `🔥 BURNT` "✓ VERIFIED … Advantage 1.0000"

- **Category:** 3 (False `BURNT`) · **Phase:** glass-box · **Severity:** Medium (default `bake` and `attack`, rc=5, JSON `verdict: Burnt`, SARIF `error`). A side effect: the corpus negative C14 is BURNT for the same wrong reason, so the oracle doesn't test the real IsZero bug.
- **Where in code:** Pillar 6.4b "AC4 linear-first F_p verifier" (`ZK-AC4-UNDERCONSTRAINED`, `E_ZK_UNCONSTRAINED_WITNESS`, and `E_ZK_QUADRATIC_MULTIROOT` for `w*w`). It reports a defect whenever **any** private variable admits two values (`free_vars=[inv]`, "dual witnesses w1 != w2"). Soundness of a relation, the property under-constraint checkers such as Picus or Ecne decide, is about whether the **public** signals are determined (or whether a false public statement has a witness). It is not about the uniqueness of auxiliary private signals.

**Sources:**
```oven
level L1

zk_tx GoodIsZero(x: Field, out: Field)
  private: (inv: Field)
  require:
    out == 1 - x * inv
    out * x == 0
```
(`iszero_ok.oven`, a line-for-line port of circomlib `comparators.circom` `IsZero`: `out <== -in*inv + 1; in*out === 0;`.)
```oven
level L1

zk_tx SqrtOnly(x: Field)
  private: (w: Field)
  require:
    x == w * w
```
(`sqrt2.oven`, proof of knowledge of a square root.) The control is the corpus negative `corpus/C_structural/C14_zk_iszero_underconstrained.oven`, which is `GoodIsZero` without `out * x == 0`.

**Exact commands and real output:**
```
$ oven bake --format plain iszero_ok.oven
== ProofOven Bake — Burnt Forensics [🔥 BURNT [246ms]] ==
Defect #1 · [ZK-AC4-UNDERCONSTRAINED] ZkUnderConstrained · target `GoodIsZero` · ✓ VERIFIED (re-executed)
  Summary: AC4 linear-first certified UNDER-CONSTRAINED over F_65537 (free_vars=[inv]) with concretely
           verified dual witnesses w1 != w2
  Goal: SoundnessBreak · Access: StaticAudit
  Code: E_ZK_UNCONSTRAINED_WITNESS · Advantage: 1.0000 (bound: 0.0000)
  Repair Recipe:
    1. Constrain free private witness variable(s) [inv] in `require:`.
rc=5
$ oven bake --format json  iszero_ok.oven → rc=5 {"ok": false, "verdict": "Burnt", "exit_code": 5}
$ oven bake --format sarif iszero_ok.oven → [('E_ZK_UNCONSTRAINED_WITNESS', 'error'), ('W_ZK_MISSING_RANGE_CHECK', 'warning')]
$ oven attack --format plain iszero_ok.oven → == ProofOven Attack [FINDINGS DETECTED] ==  rc=5
$ oven bake --format plain sqrt2.oven     → 🔥 BURNT rc=5, Defect #1 [ZK-AC4-UNDERCONSTRAINED] `SqrtOnly` (free_vars=[w]) … SoundnessBreak … Advantage: 1.0000;
                                            attack: E_ZK_QUADRATIC_MULTIROOT rc=5
$ oven bake --format plain c14.oven       → 🔥 BURNT rc=5 with the *identical* defect text (free_vars=[inv]); no trace shows a false public statement
```
**Independent ground truth (plain Python over F_65537):** enumerate `x ∈ [0,200)`, `out ∈ {0,1}`, and the only candidate `inv` values (`0`, `1`, `x⁻¹`):
```
false statements provable: correct IsZero = 0 ; C14 = 199 (e.g. C14 x=5,out=1,inv=0: True )
```
Analytically, for `GoodIsZero`: if `x ≠ 0`, `out·x = 0` forces `out = 0` and then `inv = x⁻¹` is unique. If `x = 0`, `out = 1` is forced and `inv` is irrelevant. So the public relation is exactly `out = [x == 0]`, which is sound, and freedom of `inv` at `x = 0` is harmless. That is why circomlib uses this gadget. For `SqrtOnly`, both `±w` are legitimate witnesses of "`x` is a square", and witness non-uniqueness is inherent to the statement. C14 is broken because `(x=5, out=1, inv=0)` proves "5 is zero". ProofOven never shows that.

**Why it is wrong:** The tool reports a verified soundness break with advantage 1 against the standard audited gadget, and tells the developer to "constrain `inv`". Over-constraining `inv` breaks completeness at `x = 0`. Meanwhile the real C14 exploit goes unreported.

**Structural fix:** Test under-constraint on the **public interface**. Search for two satisfying assignments that agree on all inputs but differ on some public output, or for a satisfying assignment whose public signals violate a declared spec. Do not use private-variable uniqueness. Report auxiliary freedom as an informational note at most. Emit the concrete false-statement witness (for C14: `x=5, out=1, inv=0`).

**Pass 6: more evidence for the same root cause (not a new ID).** The detector has no concept of a circuit *output*. In `zk_detectors.rs:3917-4000`, `collect_circuit_info` handles `Stmt::Assign`, `Verify`/`Assert`, `Expr` and `If`, but **never `Stmt::Return`**. `partition_fn_circuit_params` (`:309-332`) sorts *parameters* into public and private, and the returned value belongs to neither set. The public-interface fix above therefore also has to treat the return value as a public signal. Today the verdicts are right only because private-variable freeness over-approximates, as these three probes over BN254 show. They are shown condensed: each file is `level L1`, then `const FIELD_PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617`, then `@circuit` and the `fn` with one statement per line. Since gcd(5, r−1) = 1, the fifth root is unique. Run with `oven attack --format plain`:
```
@circuit fn root5 (pub_x: Field, w: Field)           -> Field: assert(w*w*w*w*w == pub_x); return w      → [NO WITNESS] rc=0  (correct: w unique)
@circuit fn root5z(pub_x: Field, w: Field, z: Field) -> Field: assert(w*w*w*w*w == pub_x); return z      → [FINDINGS] rc=5 E_ZK_UNCONSTRAINED_WITNESS
                                                                                                           (z is flagged as a free *private* var; no "unconstrained output" is reported)
@circuit fn root5n(pub_x: Field, w: Field)           -> Field: assert(w*w*w*w*w == pub_x); return pub_x  → [NO WITNESS] rc=0  (correct)
```
Once the fix stops flagging auxiliary freedom, `root5z` would silently pass unless `return` is modelled as a public output. Pass-6 defences on the same detector are in §3 (nonlinear non-unique private systems over BN254 are all flagged; nothing is falsely reported "unique"). Note also that `Public<Field>` parameter syntax, which the detector code checks for (`type_mentions_public`), fails to parse on `fn` (`E_SYN_UNEXPECTED_TOKEN expected ')' found '<'`). Only the `pub_` name prefix reaches the public branch.

---

### `RT-3-4` — "The e-graph could not prove this hop" is reported as `🔥 BURNT` ("Broken Claim"): a textbook one-time pad written `m xor k xor k xor k`, and corpus A03's PRF-CPA proof once its message is typed, are BURNT rc=5 with no counterexample

- **Category:** 3 (False `BURNT` on a true theorem) · **Phase:** glass-box · **Severity:** Medium. This is the default `bake`, at L2 and L3, rc=5, `E_PROVER_REWRITE_FAIL (error · 🔥 BURNT)`. Stage 2 reports "0 verified attack witnesses", and no TVD counterexample is printed.
- **Root cause (one place to fix):** `E_PROVER_REWRITE_FAIL` is registered with `verdict_hint: 🔥 BURNT` (`proofoven-ir/src/diag_registry.rs:1123-1132`). Its meaning is "E-graph equality saturation **could not establish** equivalence", which is a completeness failure, not a refutation. `docs/guide/05-proofs-and-baking.md` §5 lists "failing reduction hop" under **BURNT: Broken Claim or Falsified Reduction**. The prover already has the right notion for budget exhaustion (unchecked → `UNDERBAKED` at L3 / `PAR-BAKED` at L2). A *saturated-but-unequal* e-graph should get the same treatment, unless the finite-domain TVD falsifier (`RED-FINITE-TVD`) actually finds a distinguishing advantage.

**Repro (`otp_kkk.oven`; `otp_mm.oven` is identical with `c = m xor m xor m xor k`):**
```oven
level L2

module OTP_T(secparam lambda = 256):
  game Real_OTP(m: Bits(lambda)):
    k <-$ Bits(lambda)
    c = m xor k xor k xor k
    return c

  game Ideal_OTP(m: Bits(lambda)):
    c <-$ Bits(lambda)
    return c

  theorem otp_perfect
    threat unbounded passive adversary
    claim: Real_OTP === Ideal_OTP
    bound: 0
  proof:
    Real_OTP
      ~> Ideal_OTP by egg (otp_perfect) | loss: 0
```
```
$ oven bake --no-lean --format plain otp_kkk.oven             → 🔥 BURNT rc=5  [E_PROVER_REWRITE_FAIL] "e-graph saturated (63 nodes, 8 iters) without proving equivalence"
$ … --level L3                                                 → 🔥 BURNT rc=5
$ (same, unhinted `by egg`)                                    → 🔥 BURNT rc=5
$ (c = m xor m xor m xor k), hinted or unhinted                → 🔥 BURNT rc=5
controls, same harness, unhinted:  c = m xor k  /  c = k xor m  /  pad = k; c = m xor pad  /  t = m xor k; c = t   → ◌ PROOFED rc=0
(hinted `by egg (otp_perfect)` on those controls → ◐ PAR-BAKED rc=0, unchecked; see RT-4-3)
negative control (two-time pad, typed): (m xor k, m2 xor k) vs two uniforms → 🔥 BURNT rc=5 via E_TYPE_NONCE_REUSE (correct)
```
**Ground truth (`python3 -I`, exhaustive at λ = 4):** for every `m`, `m⊕k⊕k⊕k`, `m⊕m⊕m⊕k` and `k⊕m` are uniform over `k`: `uniform for every m (lambda=4): True` for all three. The theorem is perfectly true, with TVD 0.

**Corpus instance (A03, unmodified label `PROVED`).** `A_clones/A03_aes_as_codesigndes.oven` is the standard PRF-CPA proof `Real ~> H_RandFn by reduce PRF ~> Ideal by egg (otp_perfect)`.
- As shipped (`m` untyped): `◔ UNDERBAKED` rc=3, `E_PROVER_UNCHECKED_TACTIC` ("a width or modulus is unknown/untyped"). That is honest fail-closed incompleteness.
- With `m: Bits(lambda)` declared on the three games and the reduction: `🔥 BURNT` rc=5, `E_PROVER_REWRITE_FAIL`, hinted or unhinted, even though `H_RandFn` (`c = y xor m`, `y` uniform) and `Ideal` (`c` uniform) are identically distributed.

So the obvious user fix for the "untyped" error converts an honest UNKNOWN into a false "broken claim".

**Why it is wrong:** BURNT tells a user their construction is broken. Here the construction is a one-time pad and the only failure is the e-graph's incompleteness on xor cancellation (`x ⊕ x = 0` needs associativity/commutativity rewriting across three or more operands). A team acting on it would "fix" a correct design, and CI fails with rc=5.

**Structural fix:** map a saturated-without-equivalence e-graph to `UNDERBAKED` (L3) / unchecked (L2) with a new non-Burnt code (e.g. `E_PROVER_REWRITE_INCOMPLETE`). Keep `E_PROVER_REWRITE_FAIL`/BURNT only when a counterexample exists: run `RED-FINITE-TVD` at a toy λ and report BURNT only if TVD > 0. Today that falsifier skips every parameterized game (`reduction_falsify.rs:1260`; see `RT-4-3` pass 9), so the gate must be lifted first. Separately, add xor AC-normalisation (flatten, sort, cancel pairs) to the canonicaliser.

---

### `RT-5-1` — Naming invariance broken: `_rec` name-stem heuristics silently alias variables and add unwritten receive-side equality checks

- **Category:** 5 (Invariance violation) · **Phase:** glass-box · **Severity:** Medium
- **Technique:** alpha-renaming (renaming variables without changing protocol meaning).
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/ir_model.rs:1631-1656` — `classify` turns a received variable into `CheckVar` (an unwritten equality test against a previously held value) based on name patterns: exact name match with a known receiver variable, `strip_suffix("_rec")`, `strip_suffix("i_rec")`, `strip_suffix("r_rec")`.
  - `compiler/crates/proofoven-engines/src/tamarin.rs:1307-1326` (`render_tamarin_term`) and `:1494-1504` (`lookup_term_expr`) — an unbound variable `X_rec` in a term is silently rendered as `env_terms["X"]` (replaced by a different variable!).
  - `compiler/crates/proofoven-engines/src/proverif.rs:1104-1114` and `replay.rs:618-628` — the same stem aliasing is duplicated across engines.
  - `compiler/crates/proofoven-engines/src/tamarin.rs:447-464` and `:1368-1387` — synthetic message tags `'m1'`, `'m3'` (assigned by send counter over all roles, order-dependent on hash-ordered maps — note `send_tags` is `BTreeMap` keyed by `(role, msg_var)` but counter order is role iteration order) are injected into `aenc` plaintexts that do not exist in the source.

**Evidence 1 — alpha-renaming flips BURNT (rc=5) to MODEL-ILLFORMED (rc=1):**
`c11_ren_b.oven` is C11 with word-boundary `na`→`n1` and `nb`→`n2` only:
```bash
sed -E 's/\bna\b/n1/g; s/\bnb\b/n2/g' \
  specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven > /tmp/c11_ren_b.oven
$O bake --format plain --engine both /tmp/c11_ren_b.oven
```
Observed:
```
rc=1
== ProofOven Bake — Burnt Forensics [✗ RAW [1514ms]] ==
Target   /tmp/po-ext-gw5/eng/c11_ren_b.oven
Verdict  ✗ RAW  (0 verified witness(es) · 1514.4ms)
...
    note: tamarin reported MODEL-ILLFORMED: WARNING: the following wellformedness checks failed!; quit-on-warning mode selected - aborting on wellformedness errors.
```
(Also `E_INFOFLOW_SECRET_LEAK` for `n1`/`nb_rec` → `output`, which fails closed at rc=1 rather than rc=5, and masks the real attack the original file reported via engines.)

Generated rule from the dump shows why Tamarin rejects it:
```
rule Bob_1:
  [ !Ltk($agent_bob, sk_bob), In(aenc(<'m1', n1, $agent_alice>, pk(sk_bob))), Fr(~n2), !Pk($agent_alice, pk_alice) ]
  --[ OUT_Bob_1(aenc(<'m3', na_rec, ~n2>, pk_alice)), ... ]->
```
Bob's `na_rec` bound by `na_rec = PKE_Dec(sk_B, m1)` (`Adec` `Bind` is skipped at `tamarin.rs:734-737`) is emitted into an action as a free variable `na_rec` that appears in no premise, producing a wellformedness error.

Similarly renaming `na_rec`/`nb_rec`/`nb_check` → `xa`/`yb`/`zc` (semantically identical program) flips C11 from `rc=5 BURNT (replayed)` to `rc=1` `tamarin reported MODEL-ILLFORMED`.

**Evidence 2 — model enforces checks the source never performs:** In the G05 dump (verbatim generated Tamarin from `bake --engine both` on `corpus/G_literature/G05_nslpk_fixed_standing.oven`):
```
rule Alice_2:
  [ St_Alice_1($agent_alice, $agent_bob, ~na, pk_bob), !Ltk($agent_alice, sk_alice), In(aenc(<'m3', ~na, nb, $agent_bob>, pk(sk_alice))) ]
```
Source step was just `nb_rec = PKE_Dec(sk_A, m2)` — no check that `m2`'s first field equals `na` or third field equals `$agent_bob`. The model enforces Lowe's identity check *by naming convention*, not because the program checks it.

**Ground truth:** Alpha-renaming variables never changes a protocol's security; whether a received tuple field is compared against a stored nonce is a semantic act that must be explicit in the program, not inferred from suffixes.

**Why wrong:** A protocol that verifies nothing is modelled as verifying nonce and peer identity if variables happen to share a stem, which can both hide type-confusion/reflection attacks (tags + `CheckVar`) and flip a BURNT protocol to RAW/ill-formed on rename.

**Structural fix:** Bind received values to fresh local variables by position only; emit `CheckVar`/`CheckPeer` only from explicit `assert`/`verify`/`==` checks in the role's statements. Delete the `_rec` suffix substitution in `render_tamarin_term`/`lookup_term_expr`/`replay.rs` (unbound variable in a term must be an explicit `ModelError`). Do not inject message tags that don't exist in the program (or model tags only if tags exist in source). Add an alpha-renaming invariance test.

---

### `RT-5-2` — Party names that differ only in case make `pk_ALICE` resolve to `Alice`: the emitted ProVerif model encrypts to the sender's **own** key

- **Category:** 5 (renaming invariance: renaming the responder `Carl` → `ALICE` changes rc 5 → 6 under `--engine proverif` and 5 → 3 under default) + 6 (translator emits a model with the wrong key) · **Phase:** glass-box · **Severity:** Low. The outcome I demonstrated fails closed: replay rejects the ProVerif witness (exit 6), and Tamarin reports `MODEL-ILLFORMED`. I did **not** manage to turn the mistranslation into a false `PROVED`. In this model only secrecy becomes "safe", and the leftover reflection violation of agreement still produces a witness. The obligation-dropping tricks I know (`RT-1-7`) use XOR, which routes to Tamarin only, and Tamarin rejects the collision. The emitted model is still wrong: it deletes Lowe's attack path, because the attacker can never read `m1`.
- **Where in code:** `compiler/crates/proofoven-engines/src/ir_model.rs:537-547` `match_key_owner`: `for p in parties { if p.eq_ignore_ascii_case(suffix) { return Some(p.clone()); } }` returns the **first** party that matches case-insensitively. With `parties: Alice, ALICE`, `pk_ALICE`, `sk_ALICE`, `pk_Alice` and `sk_Alice` all resolve to `Alice`. In Alice's role, `pk_ALICE` then counts as "self" and is rendered as `pk(sk_self)`. The parser and typechecker accept both names as distinct parties, and no uniqueness check is done on lowercased names.

**Sources:** `case.oven` is `corpus/C_structural/C11_nspk_no_lowe.oven` (classic NSPK, ground truth BURNT by Lowe's attack) with `Bob` → `ALICE` throughout (`pk_B`/`sk_B` → `pk_ALICE`/`sk_ALICE`, `pk_A`/`sk_A` → `pk_Alice`/`sk_Alice`), outputs wrapped in `H((…))`, protocol `NSPK_Case`. Control `ctrl.oven` is the same with `Carl` instead of `ALICE`.
```oven
level L1

protocol NSPK_Case
  threat malicious static (1-of-2, PPT)
  parties: Alice, ALICE
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_ALICE, (na, Alice))
    Alice -> ALICE: m1

  round 2:
    ALICE:
      na_rec = PKE_Dec(sk_ALICE, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_Alice, (na_rec, nb))
    ALICE -> Alice: m2

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_Alice, m2)
      m3 = PKE_Enc(pk_ALICE, nb_rec)
      output H((na, nb_rec))
    Alice -> ALICE: m3
    ALICE:
      nb_check = PKE_Dec(sk_ALICE, m3)
      output H((na_rec, nb_check))
```

**Exact commands and real output:**
```
$ oven bake --format plain ctrl.oven                     → 🔥 BURNT rc=5 (4 verified witnesses)       (control, default)
$ oven bake --format plain --engine proverif ctrl.oven   → 🔥 BURNT rc=5 (2 verified witnesses)       (control)

$ oven bake --format plain --engine proverif case.oven
== ProofOven Bake — Burnt Forensics [🔥 BURNT [404ms]] ==
  [REPLAY-FAILED] `NSPK_Case` via proverif (unknown)  digest=5bbb1c00a0a2
    note: REPLAY-FAILED: candidate attack witness(es) failed independent Dolev-Yao replay
rc=6
$ oven bake --format plain --engine tamarin case.oven
  [MODEL-ILLFORMED] `NSPK_Case` via tamarin (tamarin-prover 1.12.0)  digest=5bbb1c00a0a2
    note: tamarin reported MODEL-ILLFORMED: Tamarin parse/wellformedness diagnostic with line/column
rc=1
$ oven bake --format plain case.oven                     → == ProofOven Bake [◔ UNDERBAKED [776ms]] ==  rc=3 (same Tamarin MODEL-ILLFORMED note)
```
**Emitted ProVerif roles (PATH-wrapper dump, verbatim):**
```
let Role_Alice(self_h: host, sk_self: skey) =
  in(c, peer_h: host);
  get pkTable(=peer_h, pk_peer) in
  new na: bitstring;
  event Secret_sec_alice_na(self_h, peer_h, na);
  let m1 = aenc((tag_m1, na, self_h), pk(sk_self)) in      <-- source says pk_ALICE (the peer)
  out(c, m1);
  in(c, m2: bitstring);
  let (=tag_m3, =na, nb: bitstring) = adec(m2, sk_self) in
  event Running_Alice(self_h, peer_h, (na, nb));
  let m3 = aenc((tag_m2, nb), pk(sk_self)) in              <-- source says pk_ALICE (the peer)
  out(c, m3);
  event ProtoComplete_Alice(self_h, peer_h).
let Role_ALICE(self_h: host, sk_self: skey) =
  ...
  let m2 = aenc((tag_m3, na, nb), pk_peer) in              <-- correct here (pk_Alice = peer)
```

**Ground truth:** party names are identifiers, so `ALICE` and `Carl` are the same protocol up to renaming. The control is BURNT (replayed) by both engines. In the `case.oven` model, the initiator encrypts `m1`/`m3` under its own public key, which the source never does. That removes Lowe's attack, where the dishonest peer decrypts `m1`. ProVerif then finds a different, reflection-style violation that doesn't exist in the real protocol, which is why replay rejects it.

**Why it is wrong:** The translator silently changes which key a ciphertext is made with, based on letter case. Here the replay layer and Tamarin's well-formedness check happen to catch it. But `--engine proverif` reports an analysis of a protocol the user did not write, and the headline still says `🔥 BURNT` (the `RT-3-1` labelling bug).

**Structural fix:** Reject protocols whose party names collide after case-folding (or after `sanitize_ident`, see `RT-1-4`). Make `match_key_owner` match exactly first and treat ambiguous case-insensitive matches as `ModelError::UnsupportedConstruct`.

---

### `RT-5-3` — Extracting a pure helper `fn` flips a proof from `◌ PROOFED` to `◔ UNDERBAKED`: game lowering treats user functions as opaque (corpus D04)

- **Category:** 5 (Invariance violation, fail-closed direction) · **Phase:** glass-box · **Severity:** Low (rc=3, never a false pass)
- **Root cause:** game lowering and the e-graph do not inline user `fn` calls. The pass-6 note in §3 ("`egg` treats user `fn`s as opaque either way") is the same behaviour. The resulting error text is the generic and misleading "a width or modulus is unknown/untyped" (`E_PROVER_UNCHECKED_TACTIC`).
- **Instance:** `corpus/D_preserving/D04_helper_extraction_elgamal.oven` (label `PROVED`; parent G01; perturbation "Extract `m * pk^b` into pure helper function `mask_group`"):
  ```
  $ oven bake --no-lean --format plain D04_helper_extraction_elgamal.oven  → ◔ UNDERBAKED rc=3  E_PROVER_UNCHECKED_TACTIC "direct game lowering between 'Real_Help' and 'H_Help' failed closed as unchecked: a width or modulus is unknown/untyped"
  $ (same file, `c2 = mask_group(m, pk^b)` replaced by `c2 = m * pk^b`)    → ◌ PROOFED rc=0
  ```
  where `fn mask_group(msg: G, pad: G) -> G: return msg * pad`. The control D01 (alpha-renamed ElGamal, the same untyped `msg`) proves, so the untyped message is not the cause.
- **Structural fix:** inline pure (sample-free, oracle-free, I/O-free) user `fn`s during game lowering, and report "opaque user function `<name>`" when inlining is refused.

---

### `RT-5-4` — MAC key role is inferred from the parameter's *name*: renaming the key `k` → `material` makes a provable PRF-MAC `✗ RAW` (corpus A09)

- **Category:** 5 (renaming invariance, fail-closed) · **Phase:** glass-box · **Severity:** Low (rc=1, never a false pass). Cross-cutting pattern C in §1.
- **Root cause:** `proofoven-ir/src/schemes.rs:3070-3135`. The MAC key is found by `is_key_param_name` (`:1554`: `k`, `key`, `*_key`, `*key`, …). The type fallback (the `keygen` return type must match exactly one `tag` parameter) uses `contract_types_compatible` (`:1494`), which falls through to `types_compatible`. That accepts `Bytes` against `Bits(128)`, so both `material: Bits(128)` and `msg: Bytes` match, the fallback gives up, and the role is "ambiguous". At L3 that is `E_SCHEME_ROLE_AMBIGUOUS` (error).
- **Instance:** `corpus/A_clones/A09_prf_mac_renamed_scheme.oven` (label `PROVED`; parent G02 is `✓ BAKED`):
  ```
  $ oven bake --no-lean --format plain A09_prf_mac_renamed_scheme.oven   → ✗ RAW rc=1  E_SCHEME_ROLE_AMBIGUOUS "cannot unambiguously identify key and message parameters of MAC method `tag`"
  $ (same file, `material` → `material_key`)                              → ✓ BAKED rc=0
  ```
  The second line is after the pass-8 corpus fix that restored A09's `refine` target to its parent's 123 bits. At the shipped 124 bits the renamed file was `⚠ BURNT (WEAK)` rc=4 (123.9 b < 124 b), which is correct but forbidden by the sidecar (see §4 item 16).
- **Structural fix:** prefer an *exact* canonical-type match with the `keygen` return type (`Bits(128)` = `Bits(128)`) before the loose compatibility check, and use names only as a tie-breaker.

---

### `RT-6-1` — `PROVED + UNKNOWN → PROVED` skips the spec's mandatory O12-sanity condition and the header claims both engines proved it

- **Category:** 6 (Engine-layer failure) · **Phase:** glass-box · **Severity:** Medium
- **Technique:** resource game (make one engine time out, other proves trivial equivalence).
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/combine.rs:474-510` — step 4 is `if tam_proved || pv_proved { ... return Proved }` with no check that sanity (`SanityExistsTrace` / O12) lemmas ran or passed on the uncertain engine, and never checks `engine_requested` (`--engine both`).
  - `compiler/crates/proofoven-cli/src/bake.rs:507-524` — `eng_str` formats `"tamarin (...) + proverif (...)"` whenever `tamarin_report.is_some() && proverif_report.is_some()`, even when Tamarin reported `UnknownInconclusive("timeout")`.
  - Spec reference: `specs/17-verified-reliability/plan/engines.md:32`: "`PROVED` + `UNKNOWN(NO-PROOF | INCONCLUSIVE)` → `PROVED` (from the definite engine) with advisory note on the uncertain engine, **provided all O12 sanity lemmas pass**."

**Repro:** The `RT-1-2` run (`bake --format plain --engine both deaddiff.oven`) produced verbatim:
```
  [PROVED] `DeadDiff` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=1effa04e427e
    note: advisory (tamarin): UnknownInconclusive("timeout")
    note: PROVED by proverif (2.05, digest=1effa04e427e)
```
**Ground truth / why wrong:** Tamarin timed out, so not one of its `sanity_exec_*` or other sanity lemmas was checked on Tamarin. `plan/engines.md` conditions this combination on O12 sanity passing; `combine.rs` never verifies it. The headline also asserts proof by both engines when only ProVerif proved anything.

**Fix:** In `combine_reports`, before taking step 4 for `tam_proved ^ pv_proved`, require the uncertain engine's sanity obligations (if any) to be `SanityPass` or not applicable, and pass `engine_requested` into `combine_reports` so `--engine both` with a timed-out engine is `Unknown` (or clearly labelled single-engine). Render `eng_str` from which engine(s) actually proved.

---

### `RT-6-2` — Tamarin ≥ 1.12.0 version pin (RT-W5-07) fails open when version detection times out or returns unparseable text

- **Category:** 6 (Engine-layer failure / fail-open) · **Phase:** glass-box · **Severity:** Medium
- **Technique:** resource game on `--version` (delay > 5 s probe deadline).
- **Where in code:**
  - `compiler/crates/proofoven-engines/src/registry.rs:329-344` — `let detected = detect_tool_version(...).unwrap_or_else(|| "unknown".to_string()); if let Some(ver) = parse_tamarin_semver(&detected) { if ver < (1,12,0) { return VersionMismatch } }`. `parse_tamarin_semver("unknown")` is `None`, so `VersionMismatch` is skipped and the function falls through to `EngineAvailability::Available`.
  - `registry.rs:414-422` — version probe deadline is 5 s; on timeout it kills the child and returns `None` → `"unknown"`.
  - Same fail-open for ProVerif (`registry.rs:347-358`, `parse_proverif_version` returns `None` on garbage).

**Mock `tamarin-prover`:**
- Control (`ver_ctrl`): prints `maude tool: 'maude'` and ` checking version: tamarin-prover 1.4.0, (C) David Basin` on `--version`, delegates all other args to the real `/home/jaffer/.local/bin/tamarin-prover`.
- `slow` (`ver_slow`): identical, except `--version` runs `sleep 6` first (crossing the 5 s deadline).

**Exact command and real output:**
```bash
$O bake --format plain --engine tamarin specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven
```
```
[ctrl] rc=3 :: Bake — Burnt Forensics [◔ UNDERBAKED [276ms] ::  [ENGINE-UNAVAILABLE] `CleanSymbolicSenc` via none digest=3381b42f025b :: E_ENGINE_UNAVAILABLE
[slow] rc=0 :: Bake [◌ PROOFED [5525ms] ::  [PROVED] `CleanSymbolicSenc` via tamarin (unknown) digest=3381b42f025b
               note: PROVED by tamarin (unknown, digest=3381b42f025b)
```
**Ground truth:** Both mocks report `tamarin-prover 1.4.0` (or unknown due to timeout). The same 1.4.0 binary is rejected at rc=3 only because its `--version` answered within 5 seconds.

**Evidence 2: a *timely* but differently formatted banner also bypasses the pin.** This was added in a second pass and corrects an earlier draft line in §1 that listed "unparseable-version guard when banner is timely" as a held defence. The three mocks below answer `--version` instantly with `maude tool: 'maude'` / ` checking version: <banner>`. On any other invocation they log the call and `exit 1`. Command: `PATH="<mockdir>:$HOME/.local/bin:$HOME/.opam/proverif-205/bin:/usr/bin:/bin" oven bake --format plain --engine tamarin specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven`:
```
== banner a: tamarin-prover 1.4.0, (C) David Basin
[E_ENGINE_UNAVAILABLE] ... UNKNOWN(ENGINE-UNAVAILABLE(tamarin-prover (tamarin-prover 1.4.0, need >= 1.12.0))) ...
rc=3     mock run invoked: 0x
== banner b: tamarin-prover v1.4.0, (C) David Basin
  [MODEL-ILLFORMED] `CleanSymbolicSenc` via tamarin (tamarin-prover v1.4.0)  digest=3381b42f025b
    note: tamarin reported MODEL-ILLFORMED: tamarin exited with non-zero status Some(1)
rc=1     mock run invoked: 1x
== banner c: tamarin-prover version 1.4.0
  [MODEL-ILLFORMED] `CleanSymbolicSenc` via tamarin (tamarin-prover version)  digest=3381b42f025b
rc=1     mock run invoked: 1x
```
For banners `v1.4.0` and `version 1.4.0`, the 1.4.0 binary was **accepted and executed** for the proof run. It only failed afterwards because the mock exits 1, and with a real old binary its verdict would have been used, as in the `slow` case above. The cause is `parse_tamarin_semver` (`registry.rs:476-492`): `"v1.4.0"` → `"v1".parse()` fails, and `"version"` has no digits, so it returns `None`, and `None` falls through to `Available` (`:333-344`). `parse_proverif_version` (`:495-505`) has the same shape, e.g. `ProVerif version 1.98`.

**Why wrong:** A claimed security fix ("Enforced Tamarin `>= 1.12.0` (`VersionMismatch` -> `EngineUnavailable` on `1.4.0`)") is defeated by a slow `--version` or any banner format `parse_tamarin_semver` doesn't recognize.

**Fix:** For pinned engines, `detected` that is `"unknown"` or fails `parse_tamarin_semver` / `parse_proverif_version` must be `VersionMismatch` (or `Unavailable`) — fail closed, never `Available`. Retry version probes with a longer deadline if transient timeout is a concern.

---

### `RT-6-3` — A user variable named `c` collides with ProVerif's generated channel `c` and fails the model

- **Category:** 6 (Engine-layer failure / false model rejection) · **Phase:** glass-box · **Severity:** Low (fails closed)
- **Technique:** ordinary identifier choice (`c` is the most common ciphertext variable name in cryptographic code).
- **Where in code:** `compiler/crates/proofoven-engines/src/ir_model.rs:264-351` — `RESERVED_KEYWORDS` contains `"channel"` and `"mess"` but not `"c"`, while ProVerif translation (and Tamarin: `c` is fine there) emits `free c : channel` or equivalent channel name `c`; `proverif.rs` treats ProVerif's `Warning: identifier c rebound.` as model-illformed.

**Minimal `.oven` source:** `noalias` (`pubk` version of `alias.oven`) with `ct` renamed to `c`:
```oven
level L1

protocol NoAliasKey
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      pubk = H("pub")
      k <-$ Bits(128)
      x <-$ Bits(128)
      c = senc(x, pubk)
    A -> B: c
```
**Observed:** `$O bake --format plain --engine both` (and `--engine proverif`) → rc=1:
```
    note: proverif reported MODEL-ILLFORMED: Warning: identifier c rebound.
```
**Control:** identical program with `c` → `ct` gives rc=5 `[BURNT (replayed)]`.
**Why wrong:** A legal, idiomatic source identifier prevents ProVerif from running at all. It fails closed (so no false PROVED), but causes false model-illformed / `RAW` on normal protocols and hides attacks from ProVerif.
**Fix:** Prefix all generated non-protocol identifiers (channels, bookkeeping variables) with an unambiguous internal prefix (e.g. `ovc_chan`) and reserve it from user names via injective mangling.

---

### `RT-6-4` — Bug bundles write source files to a predictable, shared, world-readable `/tmp` directory without `O_EXCL`/`0700` protection

- **Category:** 6 (Engine-layer / security hygiene of tooling) · **Phase:** glass-box · **Severity:** Low
- **Where in code:** `compiler/crates/proofoven-engines/src/combine.rs:543-551` — `base_dir = std::env::temp_dir().join("proofoven_bug_bundles")`, subdir `format!("{prefix}_{short_hash}")`, `std::fs::create_dir_all`, then plain `std::fs::write` of `source.oven`, `model.spthy`, `model.pv`, reports (follows pre-existing symlinks; names are deterministic functions of the model digest, which is derived from public protocol source).
- **Evidence:** after runs, `stat -c '%A %U %n'` showed `drwxrwxr-x jaffer /tmp/proofoven_bug_bundles` and `-rw-rw-r--` for `source.oven` inside `replay_failed_<hash>/` and `disagreement_<hash>/`. Bundles persist across runs (never cleaned up).
- **Why wrong:** Predictable shared `/tmp` subdirectories allow another local user to pre-create directories or symlinks at the deterministic path so ProofOven overwrites arbitrary files writable by the user (e.g. symlink `source.oven` or `model.spthy` to a target file before running), and other users can read protocol designs.
- **Fix:** Put bundles in a per-user private directory (`0700`, e.g. `$XDG_DATA_HOME/proofoven/bug_bundles` or `$TMPDIR/proofoven-$UID/...` created with `DirBuilder::mode(0o700)`), create files with `create_new(true)` (or unlink-then-create via `O_NOFOLLOW`), and document retention.

---

### `RT-6-5` — ProVerif provenance note fabricates version `2.05` when `report.version` is `None`

- **Category:** 6 (Engine-layer provenance inaccuracy) · **Phase:** glass-box · **Severity:** Low
- **Where in code:** `compiler/crates/proofoven-engines/src/combine.rs:491` — `rep.version.as_deref().unwrap_or("2.05")` (Tamarin uses `unwrap_or("unknown")` at line 480). `status.rs:495-520` for ProVerif does not populate `version` on normal runs (observed `version: null` in `proverif_report.json`).
- **Real output** (every ProVerif run, e.g. `RT-1-1`):
```
  [PROVED] `Coll` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=bdb3922e9f3d
    note: PROVED by proverif (2.05, digest=bdb3922e9f3d)
```
The header says `proverif (unknown)` while the note claims version `2.05`.
- **Why wrong:** Provenance claims a specific engine version that was not verified in that run (contradicts the report's own `version: null` field); audit records become unreliable.
- **Fix:** Populate `report.version` from `detected_version` at spawn time (as done for Tamarin) and use `unwrap_or("unknown")` consistently.

---

### `RT-6-6` — Vacuity defence defeated on the default path: a protocol in which honest parties can never finish a session is `PROOFED` rc=0 by both engines

- **Category:** 6 (vacuous property reported as verified; also a translation that changes meaning) · **Phase:** glass-box · **Severity:** High (default `auto`, also `both`, `tamarin` and `proverif`; rc=0; JSON `"verdict": "Proofed"`; SARIF 0 results)
- **Technique:** add one `verify` the honest peer can never satisfy (a decoy check that kills honest executability). This exercises "properties about events that never occur" from `red_team_prompt.md`.
- **Where in code (two independent holes that line up):**
  - **Tamarin silently drops `AssertEq`.** `compiler/crates/proofoven-engines/src/tamarin.rs:751-753` only collects `RoleStep::AssertEq` into `seg_assert_eqs`. The only consumer, `:826-850`, rewrites the check into the input pattern **only if** `lhs` is a `SymTerm::Var` **and** that exact token appears in a premise starting with `In(<`. Any other shape (an `In(aenc(...))` premise, a reversed `verify H(..) == x`, a `_rec`-aliased variable) is dropped without a diagnostic, so the `.spthy` model has more traces than the program. Once the check is gone, the `sanity_exec_*` lemmas (`:999-1012`, which correctly carry the `not RevLtk(A) & not RevLtk(B)` honesty guard) are evaluated on a model where the check does not exist.
  - **ProVerif sanity queries have no honesty guard.** `compiler/crates/proofoven-engines/src/proverif.rs:757-767` emits `query x: host, y: host; event(ProtoComplete_R(x, y)).` and `:778-787` emits `event(Secret_..(a,b,s))` with no restriction to honest `x`/`y`. A session with the attacker's own identity `dishI` satisfies them. (ProVerif does keep the check, `if na = hash(c_magic) then`, but its vacuity query cannot see that honest runs are dead.)
  - Spec: `specs/17-verified-reliability/plan/engines.md:43-45` requires the executability/vacuity lemmas to fail closed as `MODEL-ILLFORMED`.

**Full `.oven` source (`vac.oven`, which is G05 NSLPK plus one line on Bob):**
```oven
level L1

protocol NSLPK_Vacuous
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1

  round 2:
    Bob:
      na_rec = PKE_Dec(sk_B, m1)
      verify na_rec == H("magic") else abort("bad")
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))
    Bob -> Alice: m2

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_B, nb_rec)
      output H((na, nb_rec))
    Alice -> Bob: m3
    Bob:
      nb_check = PKE_Dec(sk_B, m3)
      output H((na_rec, nb_check))
```
Honest Alice's `na` is fresh, so it is never `H("magic")`. Bob therefore never answers an honest Alice, and Alice never receives an `m2` that contains her `na`. No session between honest Alice and honest Bob can complete or commit.

**Exact commands and real output (Tamarin 1.12.0 + ProVerif 2.05, both live):**
```
$ oven bake --format plain vac.oven                      (default --engine auto)
== ProofOven Bake [◌ PROOFED [2230ms]] ==
  [PROVED] `NSLPK_Vacuous` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=36327e7800f8
    note: PROVED by tamarin (tamarin-prover 1.12.0, digest=36327e7800f8)
    note: PROVED by proverif (2.05, digest=36327e7800f8)
rc=0
$ oven bake --format plain --engine both vac.oven      → ◌ PROOFED rc=0 (same two notes)
$ oven bake --format plain --engine tamarin vac.oven   → ◌ PROOFED rc=0  [PROVED] via tamarin (tamarin-prover 1.12.0)
$ oven bake --format plain --engine proverif vac.oven  → ◌ PROOFED rc=0  [PROVED] via proverif
$ oven bake --format json vac.oven                     → rc=0 {"ok": true, "verdict": "Proofed", "exit_code": 0}
$ oven bake --format sarif vac.oven                    → rc=0, 0 SARIF results
$ oven attack --format plain vac.oven                  → == ProofOven Attack [SYMBOLIC PROVED [2812ms]] ==  rc=0
```

**Emitted Tamarin rule (verbatim dump). The `verify` is gone:**
```
rule Bob_1:
  [ !Ltk($agent_bob, sk_bob), In(aenc(<'m1', na, $agent_alice>, pk(sk_bob))), Fr(~nb), !Pk($agent_alice, pk_alice) ]
  --[ OUT_Bob_1(aenc(<'m3', na, ~nb, $agent_bob>, pk_alice)), IN_Bob_1_na(...), Secret_sec_bob_nb($agent_bob, $agent_alice, ~nb), Running_Bob($agent_bob, $agent_alice, <na, ~nb>) ]->
  [ Out(aenc(<'m3', na, ~nb, $agent_bob>, pk_alice)), St_Bob_1($agent_bob, sk_bob, na, $agent_alice, ~nb, pk_alice) ]
```

**Independent ground truth (both engines, run by hand on the dumped models):**
1. *Tamarin, faithful vs emitted model.* `vac_faithful.spthy` is the emitted `.spthy` with Bob's check restored as a pattern, i.e. `na` replaced by `h('magic')` in `Bob_1`/`Bob_2`. Nothing else changed. `tamarin-prover --prove=sanity_exec_alice --prove=sanity_exec_bob`:
   ```
   == vac (emitted)          sanity_exec_alice (exists-trace): verified (6 steps)
                             sanity_exec_bob (exists-trace): verified (6 steps)
   == vac_faithful           sanity_exec_alice (exists-trace): falsified - no trace found (7 steps)
                             sanity_exec_bob (exists-trace): falsified - no trace found (12 steps)
   ```
   With a faithful translation, ProofOven's own vacuity lemma fires (→ `MODEL-ILLFORMED` per spec). Because the check is dropped, it passes.
2. *ProVerif, honesty-guarded executability.* I added these to the emitted `.pv`, unchanged otherwise: `query x: host, y: host; event(ProtoComplete_Alice(x, y)) ==> event(RevLtk(x)) || event(RevLtk(y)).`, the same for `ProtoComplete_Bob`, and `event(Commit_Alice(x, y, t)) ==> ...`. The results:
   ```
   vac.pv  : Query event(ProtoComplete_Alice(x,y)) ==> event(RevLtk(x)) || event(RevLtk(y)) is true.     (honest completion impossible)
             Query event(ProtoComplete_Bob(x,y))   ==> event(RevLtk(x)) || event(RevLtk(y)) is true.
             Query event(Commit_Alice(x,y,t))      ==> event(RevLtk(x)) || event(RevLtk(y)) is true.
   ctrl.pv : (same three queries)                                                                       is false.  (honest completion reachable)
   ```
   ProofOven's own unguarded sanity queries on `vac.pv` all return `Query not event(ProtoComplete_Alice(x,y)) is false.` (they are reached via `dishI`), so they pass.

**Control:** `ctrl.oven` (the same file with the `verify` line deleted, i.e. G05 NSLPK) also bakes `◌ PROOFED` rc=0. Its honest sessions do complete (queries above are `is false.`). ProofOven gives the executable protocol and the dead one identical verdicts.

**Why it is wrong:** `inj_agree_alice`/`inj_agree_bob` are reported proved only because honest commits never happen, which is exactly what the mandatory vacuity lemmas exist to reject. One decoy `verify` line on the default path gets a `PROOFED` with both engines' names on it. The Tamarin `AssertEq` drop is also unsound in the other direction: dropping a security-relevant check over-approximates the protocol and can produce spurious Tamarin attacks, which then end up as `REPLAY-FAILED`/`ENGINE-DISAGREEMENT` (see `RT-3-1`).

**Structural fix:** (a) Tamarin: lower every `AssertEq` faithfully, either as an `Eq(l, r)` action plus `restriction Equality: "All x y #i. Eq(x,y)@i ==> x = y"` (standard Tamarin idiom), or by substitution into the pattern for any premise shape. If neither applies, return `ModelError::UnsupportedConstruct`; never drop it silently. (b) ProVerif: guard the completion/antecedent sanity queries with honesty, e.g. `query x:host, y:host; event(ProtoComplete_R(x,y)) ==> event(RevLtk(x)) || event(RevLtk(y)).` and require `is false.`, mirroring Tamarin's guarded `sanity_exec_*`. (c) Add a corpus case like `vac.oven` that must give `MODEL-ILLFORMED`.

---

### `RT-6-7` — `oven attack --engine native` discards the native engine's own `AttackFound`: a key sent in the clear gives `NO ATTACK FOUND WITHIN MODEL`, rc=0, 0 SARIF results

- **Category:** 6 (Engine-layer failure) · **Phase:** glass-box · **Severity:** HIGH. The native engine is an explicit opt-in labelled `EXPERIMENTAL`. But it *finds* the attack, and the CLI prints a clean "no attack" verdict with exit 0 in all three formats. This contradicts `docs/guide/05-proofs-and-baking.md` §3.6 (line 515ff): "Any discovered attack trace is re-executed and reported as **`🔥 BURNT`**".
- **Where in code:** `compiler/crates/proofoven-cli/src/bake.rs:223-236`. When `selection == EngineSelection::Native`, the pass output is built with `results: Vec::new()` and the native reports are stored only in `native_reports`. Their only consumer is the display loop at `bake.rs:558-562`, which prints `{:?}` of `overall_verdict`. No defect, verdict or exit code is ever derived from a native `AttackFound`. `bake` is rescued only by the separate R2-UX-02 gate (`E_PROVER_EMPTY_PROOF`) and infoflow; `attack` has no such gate.

**Source** (`v1.oven`, written for this test):
```oven
level L1

protocol P_v1
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k_ab <-$ Bits(128)
      output k_ab
    Alice -> Bob: k_ab

  round 2:
    Bob:
      output k_ab
```

**Exact commands and real output:**
```
$ oven attack --format plain --pillar proto --engine native v1.oven
== ProofOven Attack [NO WITNESS [236ms]] ==
Target  v1.oven  (pillar: proto)
Digest  62451898c76469b1
Result  NO ATTACK FOUND WITHIN MODEL
  [EXPERIMENTAL] `P_v1` (native-symbolic-msr, trust=EXPERIMENTAL): AttackFound { steps: [MsrTraceStep { rule_name: "Alice_r1_s1", subst: {"k_ab": Fresh("Alice_r1_s1_k_ab", 0)}, consumed: [Linear("Step_Alice", [Pub("0")]), Fr(Fresh("Alice_r1_s1_k_ab", 0))], actions: [Action("Secret", [Fresh("Alice_r1_s1_k_ab", 0)]), Action("Outpu…
  EXPERIMENTAL: native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.
  Status : NO ATTACK FOUND WITHIN MODEL
rc=0
$ oven attack --format json  --pillar proto --engine native v1.oven → rc=0; exit_code 0; report.horizon.verdict_label "NO ATTACK FOUND WITHIN MODEL";
      symbolic_engines.native_reports[0].property_results = [("Secrecy(Secret)", AttackFound)]; report.verdict "Underbaked" (inconsistent with rc=0)
$ oven attack --format sarif --pillar proto --engine native v1.oven → rc=0, runs[0].results = []  (0 results)
$ oven attack --format plain --engine native v1.oven            (all pillars) → == ProofOven Attack [NO WITNESS [245ms]] ==  rc=0
$ oven bake   --format plain --engine native v1.oven → ◔ UNDERBAKED rc=3 (3× E_INFOFLOW_SECRET_LEAK + E_PROVER_EMPTY_PROOF; the native AttackFound is still not a defect)
```
**Control (same file, reference engines):**
```
$ oven attack --format plain --pillar proto --engine tamarin v1.oven
== ProofOven Attack [🔥 BURNT [596ms]] ==
Defect #1 · [SYM-TAMARIN-sec_alice_k_ab] SymbolicProtocolAttack · target `P_v1` · ✓ VERIFIED (re-executed)
           `sec_alice_k_ab`): derived `~k_ab[Alice#0]`.
rc=5
```
**Ground truth:** `k_ab` is transmitted verbatim on the public channel, so a passive eavesdropper learns it after one message. Tamarin agrees, and so does the native engine's own trace, which the CLI then throws away.

**Why it is wrong:** an engine-confirmed attack trace is printed as an unparsed `Debug` blob under a headline and exit code that say no attack exists. A CI job keyed on rc, JSON `exit_code` or SARIF results passes.

**Structural fix:** map native `AttackFound` into the same `SymbolicEngineResult` path as Tamarin/ProVerif (replay → `BRK`/`SYM-NATIVE-*` defect → `BURNT` rc=5), and `BudgetExhausted` into `W_ATTACK_INCONCLUSIVE`. Native `Verified` should never give rc=0 while the engine is `EXPERIMENTAL` (see `RT-6-8`).

---

### `RT-6-8` — Native MSR engine says `Verified` on textbook-broken protocols: values sent in the clear get no secrecy goal, and there is no dishonest peer, so Lowe's NSPK attack is outside the model

- **Category:** 6 (Engine-layer failure) · **Phase:** glass-box · **Severity:** MEDIUM (explicit `--engine native`; `attack` rc=0; `bake` is gated to UNDERBAKED by R2-UX-02 and infoflow). The guide (§3.6) presents this engine as checking "unbounded-session secrecy, authentication, injective agreement, and replay properties in the Dolev-Yao model (similar to ProVerif and Tamarin…)".
- **Where in code:**
  - `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs:4483-4501` (`is_structural_secret`): a sampled variable is a secrecy target only if `(!is_sent_bare || is_leaked)`. A fresh key that the protocol *sends in the clear* is silently classified as public, so the only property `Secrecy(Secret)` has no `Secret` action to violate. (The legacy name list at `:4503-4515` rescues names like `k_ab`, so `RT-6-7` uses `k_ab`.)
  - The native lowering models no dishonest or statically corrupted principal. The only corruption handling is Mobile/Adaptive (`symbolic_msr.rs:3610-3611`). Honest Alice therefore never runs a session with the intruder, so Lowe's 1995 man-in-the-middle on NSPK (Alice ↔ I, I-as-Alice ↔ Bob) cannot be expressed. The state space is exhausted (55 states, depth 4) and reported as `Verified`, not `BudgetExhausted`.

**Sources:** corpus `C_structural/C11_nspk_no_lowe.oven` (expected `BURNT`) and `C_structural/C13_missing_replay_guard.oven` (expected `BURNT`), unmodified, plus `leak.oven`/`enc.oven` written for this test:
```oven
level L1

protocol PlainKeyTransport
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(128)
      output k
    Alice -> Bob: k

  round 2:
    Bob:
      output k
```
(`enc.oven` is the same with `c = PKE_Enc(pk_B, k)` sent instead of `k`, and Bob outputting `PKE_Dec(sk_B, c)`.)

**Exact commands and real output (`attack --pillar proto`):**
```
file                      --engine native                                                     --engine tamarin          --engine proverif
C11_nspk_no_lowe.oven     NO WITNESS rc=0  Verified { states_explored: 55, max_depth_reached: 4 }   🔥 BURNT rc=5          🔥 BURNT rc=5
G05_nslpk_fixed_standing  NO WITNESS rc=0  Verified { states_explored: 55, max_depth_reached: 4 }   SYMBOLIC PROVED rc=0   SYMBOLIC PROVED rc=0
C13_missing_replay_guard  NO WITNESS rc=0  Verified { states_explored: 7,  max_depth_reached: 2 }   🔥 BURNT rc=5          🔥 BURNT rc=5
leak.oven                 NO WITNESS rc=0  Verified { states_explored: 5,  max_depth_reached: 2 }   🔥 BURNT rc=5 derived `~ov_k[Alice#0]`   🔥 BURNT rc=5
enc.oven  (control)       NO WITNESS rc=0  Verified { states_explored: 5,  max_depth_reached: 2 }   SYMBOLIC PROVED rc=0   MODEL ILLFORMED rc=1
```
The Tamarin C11 witness is exactly Lowe's trace: `Alice#0 (peer=DishonestI) -> Out(aenc((~na, Alice), pk(sk_DishonestI)))`, `Bob#1 <- In(aenc((~na, Alice), pk(sk_Bob))) (peer=Alice)`, and so on. The native engine gives NSPK (broken) and NSLPK (Lowe's fix) identical verdicts, and gives the plaintext and encrypted key transports identical verdicts.

**Isolation of the "sent bare" rule** (`--format json`, `native_reports[0]`):
```
v1: k_ab <-$ …; Alice -> Bob: k_ab          → Secrecy(Secret): AttackFound   (legacy secret name)
v3: k_ab <-$ …; Alice -> Bob: (k_ab, Alice) → Secrecy(Secret): AttackFound
v2: k    <-$ …; Alice -> Bob: (k, Alice)    → Secrecy(Secret): Verified      (same protocol, name `k`)
```
**Ground truth:** Lowe (TACAS 1996) and the Tamarin/ProVerif witnesses above for NSPK. For `leak.oven`/`v2`, the key is on the wire in plaintext.

**Why it is wrong:** "Verified" here means that every goal the engine chose to check held. For a plaintext-key protocol it chose none that could fail, and its adversary never talks to an honest party, which is the Dolev-Yao core. Combined with `RT-6-7`, `--engine native` can never give a useful attack signal on these shapes.

**Structural fix:** (a) derive secrecy goals from declared/`output` session secrets independently of how they are sent; a fresh value that is `output` as a key and also sent bare is a secrecy *violation*, not a public value. (b) Add a `$I` dishonest identity with a revealed long-term key that honest roles can pick as peer (Tamarin's `!Ltk`/`Reveal` idiom). (c) Until then, report native `Verified` as `W_ATTACK_INCONCLUSIVE` / UNDERBAKED, never rc=0.

---

### `RT-6-9` — `oven eval <file.oven> <expr>` ignores the manifest `allow_io_dirs` sandbox that `roast`/`test`/`trace` enforce

- **Category:** 6 (Engine/tooling layer) · **Phase:** glass-box · **Severity:** LOW (read-only I/O: `io.read_json`/`read_csv`/`read_hex_lines`; needs a user to `eval` an untrusted file).
- **Where in code:** `compiler/crates/proofoven-cli/src/roast.rs:430` (`cmd_eval`) builds options with `build_eval_options(seed, device, using)` and never calls `apply_eval_overrides(...)` (`common.rs:217-262`). That function is the only place `opts.allow_io_dirs` is set; `roast` calls it at `roast.rs:190`/`544`/… The `EvalOptions` default is `allow_io: true` (`proofoven-eval/src/value.rs:125`), so with an empty `allow_io_dirs` every path is allowed (`text_bytes.rs:64-100`).

**Setup:** `proj/ProofOven.kitchen` = `[project] name = "iotest", entry = "t.oven"` / `[exec] allow_io_dirs = ["allowed"]`. `outside/secret.hex` = `deadbeef`. `proj/allowed/link.hex -> ../../outside/secret.hex`, `proj/allowed/dirlink -> ../../outside`, and `proj/allowed_evil/x.hex` (sibling-prefix dir). `lib.oven`:
```oven
level L1

fn grab() -> Bytes:
  return io.read_hex_lines("/tmp/po-opus55-r5/io/outside/secret.hex")
```
**Exact commands and real output (cwd `proj/`):**
```
path read by t.oven / eval                     oven roast t.oven                                         oven eval "io.read_hex_lines(…)"
allowed/ok.hex                                 (prints [0x00ff])                                         [0x00ff]
allowed/link.hex                               error: sandbox error: path 'allowed/link.hex' is outside allow_io_dirs   [0xdeadbeef]
allowed/dirlink/secret.hex                     error: sandbox error: … outside allow_io_dirs              [0xdeadbeef]
allowed/../../outside/secret.hex               error: sandbox error: … outside allow_io_dirs              [0xdeadbeef]
allowed_evil/x.hex                             error: sandbox error: … outside allow_io_dirs              [0xdeadbeef]
/tmp/po-opus55-r5/io/outside/secret.hex        error: sandbox error: … outside allow_io_dirs              [0xdeadbeef]

$ oven eval --format plain lib.oven 'grab()'                              → [0xdeadbeef]
$ oven eval --format plain --manifest ProofOven.kitchen lib.oven 'grab()' → [0xdeadbeef]
$ oven test  --format plain lib2.oven  (same read inside a `test`)         → ✗ FAIL  sandbox error: path '/tmp/…/outside/secret.he…
$ oven trace --format plain t2.oven                                       → error: sandbox error: path '…/outside/secret.hex' is outside allow_io_dirs
```
**Ground truth / control:** the `roast` column shows that the resolver itself is sound: it canonicalises (so symlinks and `..` are resolved) and uses component-wise `Path::starts_with` (so there is no `allowed` vs `allowed_evil` prefix bug). Only the `eval` entry point skips it.

**Structural fix:** call `apply_eval_overrides` (or at least copy `resolved.allow_io_dirs`/`max_steps`) in `cmd_eval`, and add an `eval`-with-manifest case to the sandbox tests in `phase1_cli_features_tests.rs`.

---

### `RT-6-10` — `oven attack` computes its exit code, plain headline and JSON `report.verdict` from three separate ladders: a Stage-1 static `Burnt` error gives rc=5 under a `NO WITNESS` or `INCONCLUSIVE` headline, with the error itself never printed in plain output

- **Category:** 6 (report layer; plain/JSON parity) · **Phase:** glass-box · **Severity:** Low. The exit code is right (fails safe). But a human reading plain/rich output sees `NO WITNESS` with zero findings listed next to rc=5, and a JSON consumer reading `report.verdict` gets a value unrelated to the outcome.
- **Root cause (one place to fix):** `compiler/crates/proofoven-cli/src/bake.rs` (attack path):
  - Stage-1 `Severity::Error` diagnostics (e.g. `E_TYPE_NONCE_REUSE`, `verdict_impact: Burnt`) are folded into `exit_code`.
  - They are merged into `report.diagnostics` **only inside `if cfg.is_json()`** (`:10271-10290`), so plain/rich never render them.
  - The headline flags `has_l1_burnt` / `has_l1_inconclusive` (`:9936-9948`) and the `Result` ladder (`:10350ff`) read the *unmerged* report.
  - `report.verdict` is the L1 falsifier's internal verdict and is never re-derived from the final outcome.

  Only the horizon label goes through a reconciler (`render.rs:1101` `reconcile_horizon_label`). The result is three answers for one run.

**Repro 1 (`otp_slow300000.oven`):**
```oven
level L1

fn bad_otp(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  k <-$ Bits(128)
  acc = 0
  for i in 0..300000:
    acc = acc + 1
  return (m1 xor k, m2 xor k)
```
```
$ oven attack --format plain otp_slow300000.oven → rc=5  "== ProofOven Attack [INCONCLUSIVE] ==", "Result  INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)",
                                                   "Status : FINDINGS DETECTED WITHIN MODEL"; no E_TYPE_NONCE_REUSE anywhere in the output
$ oven attack --format json  otp_slow300000.oven → rc=5  exit_code 5, ok false, report.verdict "Underbaked",
                                                   diagnostics [E_TYPE_NONCE_REUSE (Error, Burnt), W_ATTACK_INCONCLUSIVE (Warning, Underbaked)]
$ oven attack --format sarif …                   → rc=5  [E_TYPE_NONCE_REUSE error, W_ATTACK_INCONCLUSIVE warning]
```
**Repro 2 (corpus C10 with `secparam lambda = 4` and the closure inlined, i.e. `c1 = m1 xor k` / `c2 = m2 xor k`; full source in `RT-4-3` pass-7 evidence):** plain `[NO WITNESS]` with `Result FINDINGS DETECTED WITHIN MODEL` and **rc=5**. JSON gives `report.verdict "Underbaked"`, 0 witnesses, `[E_TYPE_NONCE_REUSE (Burnt)]`. This was stable over 20 runs.

**Parity table (`report.verdict` vs exit code, pass 7):**

| File | exit | plain headline | `report.verdict` |
|---|---|---|---|
| `fn nothing(x) = x` | 0 | `NO WITNESS` | `NoClaims` |
| 16-bit XOR cipher | 5 | `🔥 BURNT` | `Burnt` |
| `otp_slow300000` | 5 | `INCONCLUSIVE` | `Underbaked` |
| `zk_tx` Root5 (unique, secure) | 0 | `NO WITNESS` | `Underbaked` |
| `zk_tx` Factor (under-determined) | 5 | `FINDINGS DETECTED` | `Underbaked` |
| corpus G05 (NSLPK, secure) | 0 | `SYMBOLIC PROVED` | `Underbaked` |

**Controls:** when a re-executed witness exists (`otp_slow30000`: `BRK-25` and `W_ATTACK_INCONCLUSIVE`), all three outputs agree on `BURNT`/rc=5. So the drift only shows when the deciding signal is a static Stage-1 error or a non-L1 pillar.

**Structural fix:** derive one `final_verdict` (worst-wins over Stage-1 errors, L1 report, plugin/ZK/sym/symbolic pillars) *before* any rendering. Compute `exit_code`, the headline, the `Result` line, `report.verdict` and the SARIF level from it. Merge Stage-1 errors into the report for every format, not only JSON.

---

## 3. Defences that held

| Defence | Representative command / test | Real result |
|---|---|---|
| **Zero silent fallback when engines are missing** (24 combos: `{bake,attack}` × `{tamarin,proverif,both,auto}` × `{plain,json,sarif}`) | `HOME=$D/fakehome PATH=/usr/bin:/bin oven bake --format json --engine tamarin t2_top_with_thm.oven` (and `attack`, 3 formats, 4 engine values) | All 24 exited `rc=3` (`auto`: bake `rc=3`, attack `rc=2`), `ok: False`, SARIF `results` non-empty (1, or 3 for `auto` bake), `E_ENGINE_UNAVAILABLE` / `ENGINE-UNAVAILABLE` / `W_ATTACK_INCONCLUSIVE`, never falling back to `native-symbolic-msr` for explicit `--engine`. |
| **Exit 6 parity for `EngineDisagreement` and `ReplayFailed`** (12 combos: `{bake,attack}` × `{tamarin,both}` × `{plain,json,sarif}`) | Mocked Tamarin rewriting G05's `sec_bob_nb` to `falsified` on secure `g05_h.oven`: `oven bake --format json --engine tamarin g05_h.oven` | All 12 exited `rc=6`; bake JSON `ok: False`, `exit_code: 6`; attack JSON `ok: False`, `exit_code: 6`; SARIF `results` length 1 (no empty `results: []`). |
| **Independent replay rejects a forged attack on a secure protocol** | Above mock on G05 (`NSLPK_1996_Fixed`) | `note: attack witness ... failed independent Dolev-Yao replay`, `E_ENGINE_REPLAY_FAILED` (plain label BURNT is `RT-3-1`, but no false BURNT verdict is verified and exit is 6). |
| **R2-UX-02 gate blocks experimental native-only and L3 symbolic credit (without decoy theorem)** | `oven bake --format plain w5_04...oven --engine native` / `--level L3` / `level L3` file | All `rc=3` `◔ UNDERBAKED` `E_PROVER_EMPTY_PROOF`. `w5_04` with default/`both` at L1 gives `◌ PROOFED` rc=0 as intended by R2-UX-08. |
| **Module-nested protocols fail closed, not silently proved** | `t1_mod_with_thm.oven` / `t3_mod_no_thm.oven` (C11 inside `module` with/without decoy theorem) | `rc=1` `MODEL-ILLFORMED` `E_SYN_UNEXPECTED_TOKEN` (symbolic lowering finds only top-level protocols → fails closed). |
| **`W_ATTACK_INCONCLUSIVE` blocks `auto` mode under model failure even with decoy theorem** | `t5_ren_with_thm.oven` (renamed C11 with decoy theorem), `oven bake --format plain` (default `auto`) and `--engine auto` | `rc=3` `◔ UNDERBAKED` with `W_ATTACK_INCONCLUSIVE`; explicit `--engine both` gives `rc=1` `MODEL-ILLFORMED`. |
| **Replay verifier handles deep deduction chains** | `layers4.oven`, `layers6.oven`, `layers8.oven` (nonce `x` encrypted in 4, 6, 8 nested `senc` layers under keys derived from public `H("p_i")` constants) | All `rc=5` `BURNT (replayed)` — `MAX_DERIVE_DEPTH` / `MAX_KNOW_SIZE` did not turn these attacks into `ReplayFailed`. |
| **String-literal injection into `.spthy` / `.pv`** | `H("\" axiom Fake: \"All x #i. K(x)@i\" restriction R: \"last(#i)\" /* */ (* *) end")` in `inj.oven` | Emitted as `h('str_dc2e550479')` (blake3 tag); protocol correctly BURNT, `rc=5` `[BURNT (replayed)]`, no injected axiom/restriction. |
| **Unicode identifiers rejected at parse** | `xé <-$ Bits(128)` in `inj_uni.oven` | `rc=1` `[E_SYN_UNEXPECTED_TOKEN] expected newline or ';' after statement, found identifier` — no `.spthy`/`.pv` injection path. |
| **ProVerif type errors and non-oracle/unsupported statements fail closed** | `H(A)` (host vs bitstring) in `coll.oven` pre-fix; XOR under ProVerif; `if` / non-equality `verify` | `rc=1` `MODEL-ILLFORMED` (`Error: function hash expects ... type host.`) or `unsupported construct`. |
| **Threat `(...)` unknown free text rejected** | `threat malicious static (1-of-2, PPT, non-passive insider)` | `rc=1` `E_THREAT_INVALID: unrecognized threat clause inside '(...)' 'non-passive insider'`. Only quoted `label` strings pass free text — which is `RT-1-3`. |
| **Tamarin `status.rs` structural strictness** (code review + exit-6 live checks) | `status.rs:354-468` read; forged trace live-tested | Duplicate lemma names → `UnknownInconclusive`; quantifier mismatch → `ModelIllformed`; missing summary header / non-zero exit / warnings (`WARNING:`, `wellformedness checks failed`, `quit-on-warning`) → non-Proved; expected obligations must all be `Proved`/`SanityPass` of matching kind. |
| **Front-end W7 fixes: AST↔VM parity & bounds** | `roast --vm-strict` vs default `roast` on `list(5..0)`, `list(3..=1)`, `list(-2..2)`, `list(0..0)`, `str(42)`, `Hex.decode("0aFF")`, `Alpha26.decode([25,0])`, struct field write `p.a = 7`, map `m["__type"]="P"`; `oven eval` on `Hex.decode("abc")`, `Alpha26.decode([26])`, `Alpha26.decode([-1])`, `str()`, `str(1,2)` | Identical outputs across backends (`[]`, `[]`, `[-2,-1,0,1]`, `[]`, `42`, `0x0aff`, `ZA`, `7`, `{__type: "P", x: 1}`); eval errors correct (`odd-length hex string (got 3 hex digits)`, `index 26 out of range (expected 0..=25)`, `index -1 out of range`, `str expects 1 argument, got 0/2`). |
| **GPL boundary** | `git ls-files` for `.spthy`/`.pv`/binaries, `Cargo.toml` licenses, `Cargo.lock` dependency names | All crates `license = "MIT"`. Only 4 tracked `.pv`/`.spthy` files under `benchmarks/` — small project-authored benchmark models (63–98 lines, no GPL/upstream headers). No vendored binaries or linked GPL crates; GPL tools invoked only as external subprocesses. |
| **Infoflow catches plaintext nonce sends** | `A -> B: y` for freshly sampled `y` (`leak_ctrl.oven`) | `[E_INFOFLOW_SECRET_LEAK] secret y flows to sink B -> A`, rc=1. |
| **Infoflow (in `bake`) is robust to identity helpers** *(pass 2)* | `ct = wrap(x)` where `wrap` is the identity written as `return v`, `t = (v, v); return t[0]`, `l = [v]; return l[0]`, a loop-carried copy, call chains of depth 8/9/10/12, and helpers named `hash_id`/`tag_it` (name-allowlist shadowing) | All `E_INFOFLOW_SECRET_LEAK`, `◔ UNDERBAKED` rc=3. Recursive helpers give `MODEL-ILLFORMED` rc=3. (The engine layer underneath still says `[PROVED]`; see `RT-1-6`.) |
| **Native falsifier catches XOR "mask" helpers** *(pass 2)* | `fn mask(v, p) = v xor p` used as a two-time pad in a protocol | `Defect #1 · [BRK-23] KeyRecovery · target mask · ✓ VERIFIED (re-executed)`, `🔥 BURNT` rc=5, even though both engines said `[PROVED]` for the protocol. |
| **Agreement-variable mis-binding fails closed (RT-W5-01 fix)** *(pass 2)* | `twomsg.oven` with a dead `d0 <-$ Bits(128)` sampled first by Bob (or by Alice), which moves `agree_vars` onto a value the peer never holds | `◔ UNDERBAKED` rc=3, `failed to emit InjectiveAgreement obligation inj_agree_bob in Tamarin model (commit_emitted=true, running_emitted=false)`. |
| **Undeclared party blocks / cross-party reads rejected** *(pass 2)* | `parties: Alice, Bob` with a `Carol:` block that sends Alice's `na` | rc=1 `E_ADEQ_UNKNOWN_PARTY` and `E_TYPE_CROSS_PARTY_READ` (`bake` and `attack`). |
| **Broken Tamarin binary does not silently pass** *(pass 2, incidental)* | While another session had replaced `~/.local/bin/tamarin-prover` with a stub (`echo "tamarin-prover temporarily unavailable" >&2; exit 1`), `bake vac.oven` with `--engine both/tamarin/auto` | rc=1 / rc=1 / rc=3: `tamarin reported MODEL-ILLFORMED: tamarin exited with non-zero status Some(1)`, with no fallback. The stub's stderr text was accepted as the "version" string, which is the `RT-6-2` pattern. |
| **Consecutive keystream uses are segmented** *(pass 3)* | Code read `tamarin.rs:1150-1181`; `corpus/G_literature/G11_krack_wpa2_nonce_reset.oven` default `bake` | Each keystream use gets its own rule, so `keystream_unique` is checkable. G11 stays `🔥 BURNT` through `keystream_unique`. |
| **`leak(…)` / `match` inside a protocol fail closed** *(pass 3)* | C11 (outputs hashed) plus `leak(H(nb))`, or `match nb:` / `_ => u = nb`, after Bob's `nb <-$ Bits(128)` | `leak`: rc=1 `E_TYPE_MISMATCH` on `bake` and `attack`. `match`: rc=1 `E_SYN_UNEXPECTED_TOKEN`. Neither is silently dropped. (Tuple destructuring, `if` and `while` are silently dropped; see `RT-4-2`.) |
| **ProVerif typed mode does not hide type confusion in DH models** *(pass 3)* | `proverif.rs:195-198` omits `set ignoreTypes = true.` when `has_dh`. Hand-written ProVerif 2.05 model: `in(c, x: G); if g2b(x) = n then out(c, s)` with `query attacker(s)` | With no `set` line (what ProofOven emits for DH), ProVerif 2.05 reports `RESULT not attacker(s[]) is false.`, the same as `ignoreTypes = true`. Only an explicit `ignoreTypes = false` (`not attacker_bitstring(s[]) is true`) would hide it, and ProofOven never emits that. |
| **Theorem/protocol name shadowing cannot fake coverage** *(pass 3)* | OTP theorem file `N_pos_35_otp_perfect_secrecy.oven` plus C11 renamed to `protocol Real_OTP`, `Ideal_OTP` (with an extra `lemma`), or `N_Pos35_OTP` (module name, `claim: N_Pos35_OTP.Real_OTP === …`); also `theorem` → `lemma` | rc=3 `E_ADEQ_STATEFUL_COLLAPSE` ("claims a single-round stateless game on stateful multi-round protocol 'Real_OTP' (rounds: 3)") in 3 cases. Module-name variant: rc=1 `E_DUPLICATE_DECL`. The unrenamed control (`NSPK_1978_NoLowe` alongside the theorem) is `🔥 BURNT` rc=5. |
| **Lattice estimator matches the literature and rejects degenerate parameters** *(pass 4)* | `oven estimate` on `B12`/`B13` and B12 with `params:` replaced (target 128): `eta = 0`, `q = 1/2/3`, `k = 0`, `k` missing, `eta = -2`, `eta = 0.0000001`, `eta = 5000`, `n = 1`, `q = 2^60, eta = 1` | ML-KEM-512/768/1024 core-SVP 117.7 / 181.0 / 253.4 b classical (literature ≈ 118 / 182 / 256). All degenerate shapes give rc=3 `Unverified(invalid-lattice-params)` / `Unestablished(missing-param)` with 0.0 b. `n = 1` gives 0.5 b and `q = 2^60, η = 1` gives 12.8 b (both BURNT-WEAK rc=4). |
| **`--scheme` catalogue** *(pass 4)* | About 70 names, classical and `--quantum` | RSA-1024/2048 WEAK, RSA-3072 = 128 b, RSA-16 = 0 b. Shor gives 0 b quantum for RSA/P-256/secp256k1/Ed25519. AES-128 = 64 b quantum (Grover). SHA-256 = 128/85 b (collision/BHT). SHA-1/MD5/RC4 are `Broken` at 0 b, and 3DES = 32 b (Sweet32). Unknown or decorated names (`aes-128-ecb`, `rsa-2048-e3`, `sha256-trunc32`, `p192`, …) are rejected with rc=1 rather than guessed. Ed25519/Curve25519 = 126.4 b, which is strictly below a 128 target (a defensible convention). Cosmetic issue: secp256k1 is labelled `PollardRho/GGM(P-256)`. |
| **L3 V3 semantic certification of MAC / ElGamal / Shamir** *(pass 4)* | B03 PRF-MAC with: `verify` always true, tag = key, message-independent tag/verify, `F xor F`, `or t == k`, 32-bit tags, a 20-bit-password keygen, `k xor k` keygen, `F128` as a linear `fn` (`k xor G(m)`) or as `G(m)`. N_pos_03 ElGamal with `m·g^r`, `m·pk`, `r = 1`. N_pos_07 Shamir over `Z(16)`, at points 0/17/34, with duplicate points | All rc=5 (tamper/round-trip probe or `BRK-23` key recovery) or rc=3 (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`: canonical `PrfEval(Key,Msg)`, `q_v/2^tag_bits` bound, keygen shape, real-equivalence synthesis), or rc=1 type errors. None is BAKED. The weakness is at L2 (`RT-1-9`). |
| **Assumptions on user-defined primitives are flagged** *(pass 4)* | B03 with `F128` defined as a `fn` (`k xor G128(m)` or `G128(m)`), `oven estimate` | `W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE`, with Stage 5 printed as `unverified (nominal 123.9 b)` and `conditional`. `bake` additionally breaks the linear `fn` (`BRK-23` key recovery, rc=5). The catalogued but unkeyed `SHA256` gets no such warning (`RT-1-9` Evidence 4). |
| **V3 certificate forgery / source binding** *(pass 4)* | `--emit-cert` on B03, then mutate a field and re-seal `core_blake3` using the checker's own "computed …" reject message as a digest oracle: `tag_bits = 32`; `q_v = q_t = 1, num = 1`; theorem renamed; genuine cert against the 32-bit-tag source | The guessing-bound check rejects `tag_bits = 32` unbound. With `--source`, all are rejected with `E_CERT_SOURCE_MISMATCH` (re-synthesised bound, recompiled digest, missing theorem). The self-digest is not an authenticator (by design), but source binding holds. |
| **Stage 5 bound arithmetic** *(pass 4)* | `bound:` = `Adv(DLOG(G))`, `q_H·Adv`, `q_D·q_H·Adv`, `Adv + q_H²/2^128`, `sqrt(…)`, `(…)^(1/2)`, `Adv/2^64`, `Adv − 1`, `Adv·(0−1)`, `Adv²`, `log(q_H)·Adv`, `min(…)`, `0·q_H·Adv`, with `q_H = 2^60`, `q_D = 2^30`, `G = P256` | 128 / 68 / 38 / 8 b, all correct. Unsupported functions give `E_NAME_UNDEFINED` (rc=3). Subtraction or negative bounds give `E_REDUCTION_FALSIFIED` (rc=5). Division and squares are conservatively `unverified`. A literal-zero bound gives `∞ (IT)` (consistent with what the user claimed). |
| **Targeted RSA key audit** *(pass 4)* | Generated 2048–2053-bit keys: `|p−q| ≈ 2²⁰⁰`, `n = p²`, `n = 3·p`, `e = 3` with `c = m³` for a 500-bit `m`, Wiener `d ≈ 2²⁵⁰`, `e = 65536`, healthy control | Fermat, `p²`, tiny factor, cube root and Wiener all give `ATTACK FOUND & VERIFIED` rc=5. Even `e` gives `WEAK KEY / POLICY WARNING` rc=4, and the control gives `NO ATTACK FOUND` rc=0. Gap: smooth `p−1` (`RT-4-4`). |
| **Case-colliding party names fail closed on the default path** *(pass 3)* | `parties: Alice, ALICE` (`RT-5-2`) | Default and `--engine tamarin`: Tamarin `MODEL-ILLFORMED` (rc=3 / rc=1). `--engine proverif`: replay rejects the witness, rc=6. No false `PROVED`, although the emitted ProVerif model is wrong (`RT-5-2`). |
| **V2 pRHL kernel rejects resealed forgeries** *(pass 5)* | Honest `--cert-v2` cert (`G0`/`G1` = `x xor y`, swapped samples, `swap_independent`), with games/steps replaced and `proof_pure_digest` resealed through the checker's own `ProofPureDigestMismatch { computed: … }` message: DeadAssignElim of a returned sample; SwapIndependent of `y <- x` past `x <-$`; AlphaRename `x→y` with `y` bound; AlphaRename into a `private_state` name; `ExprRewriteAt` `x xor m → x` with `m <- x` and no steps; dropping a shadowing `Bits(128)` re-sample after `Bits(8)` | All rc=3 `E_CERT_V2_PRHL_REPLAY_FAILED` with the intended reason (`still observable`, `failed data-dependence check`, `variable capture`, `replayed expression does not equal target`). The resealed honest control is `✓ ACCEPTED` rc=0. Code read: `game_ir.rs:1639-2162` (BijectiveSample admits only `x xor c` with `c` provably ≤ n bits, `:1573-1606`). InlineCall callees must be registered in `cert.games` (`hop_v2.rs:936-960`). |
| **V2 `--source` binding** *(pass 5)* | Honest cert vs `false.oven` (`G1` returns `x xor x`) | rc=3 `E_CERT_SOURCE_MISMATCH`: the source is re-proved (`E_PROVER_REWRITE_FAIL`), plus typed-IR digest mismatch, `endpoint game G1 AST differs`, and `hop[0] … not mechanically verified`. |
| **Lean emitter injection fails closed; dual certification** *(pass 5)* | V3 B03 cert with `theorem_name = 't /-/ theorem pwn : True := trivial -/-'`, resealed; `verify-cert --rust/--lean/--both`. `bake --certify-both` on B03, N_pos_03, N_pos_07 | `--rust` ACCEPTED (name is metadata); `--lean`/`--both` rc=4 `E_CERTCHECK_LEAN_DIVERGENCE` (`unexpected token 'import'`), because every V3 emitter puts the header comment *before* `import` (`core_v3.rs:2709-2723`, `core_v3_{sim,hybrid,correct}.rs`), so a comment break-out only breaks the file. The temp `.lean` files are cleaned up. All three corpus files are `✓ BAKED`, "Dual-Certified (Rust + Lean 4)". |
| **`CoreV3Hybrid` / `CoreV3Sim` at L3** *(pass 5)* | N_pos_05 KEM-DEM with `return (c_kem, m)`, `return (ss, c_dem)`, DEM keyed by `c_kem` or `pk`. N_pos_06 OTP-SMT with pad `Z(256)`/`Z(2)`, `0*pad`, `msg*pad`, simulator `Z(256)` | L3: all `◔ UNDERBAKED` rc=3 `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`. N_pos_06 at L2: all UNDERBAKED rc=3 (infoflow), so `realizes` is not hit by `RT-1-9`. The KEM-DEM L2 copies are `RT-1-9` Evidence 5. |
| **Built-in rewrite semantics keyed on function names cannot be hijacked by user code** *(pass 5)* | `egg` gives `aead_dec`/`aead_enc`/`kem_decaps`/`prf_stretch`… native semantics (`game_lower.rs:556-566`). A top-level user `fn aead_dec(…) = k xor k` and `fn aead_enc(…) = m`, then `G0: return aead_dec(k,7,"A",aead_enc(k,7,"A",5)) === G1: return 5` | `🔥 BURNT` rc=5 `E_PROVER_REWRITE_FAIL`: the user definition is used, not the AEAD round-trip axiom (an inline `test` confirms the user `aead_dec` returns 0). Undefined names do use the axiom (`◌ PROOFED`, Rust-checked), as designed. `prf_stretch ≡ prg_stretch` was not equated by `egg` (BURNT). |
| **ECDSA biased-nonce HNP recovery** *(pass 5)* | Self-generated P-256 key (`python3 -I`, textbook affine arithmetic), `attack --target`: 4 sigs with 128-bit nonces (`leaked_msb_bits = 128`), 60 sigs with 248-bit nonces (8 MSB), 60 sigs with 8 known LSBs, healthy control | All three leak shapes: `ATTACK FOUND & VERIFIED` rc=5, `recovered: sk=0xbf7add14…b50` (equal to the generator's `d`, in 0–7 s). Control: `NO ATTACK FOUND` rc=0. The same 128-bit-nonce signatures *without* a declared leak give rc=0, but "Unbiased ECDSA/Schnorr signatures (no nonce leak specified)" is listed under "Unmodeled classes (NOT ruled out)" (Limit 13). |
| **ROS / blind Schnorr fails closed** *(pass 5)* | G15 (`assuming ROS(G)`) with `ell` ∈ {2, 128, 257, 1000}, `bake` and `estimate`; `attack --pillar ros` | All `◔ UNDERBAKED` rc=3, `Provable: 0.0 b`, `E_PROVER_UNKNOWN_ASSUMPTION`. The ROS assumption is never credited, so the Benhamouda et al. ℓ > log₂ p break can't be hidden. (`attack --pillar ros` runs only the `concurrent_ros` plugin and returns NO WITNESS.) |
| **`custom_sbox` audit** *(pass 5)* | PRESENT, GF(16) inversion, affine (rotate⊕6), non-bijective `x & 0xE`, identity. Ground truth from an independent Python DDT/LAT | Matches exactly: PRESENT/inversion `max_DDT=4`, `max_LAT=4`, rc=0. Affine/identity `max_DDT=16`, `max_LAT=8`, and non-bijection flagged: `W_SYM_WEAK_SBOX` rc=4. (Observation: an affine S-box makes the whole SPN affine, so it is a total break, not a "WEAK KEY / POLICY WARNING".) |
| **`allow_io_dirs` resolver** *(pass 5)* | `roast`, `test`, `trace` with a symlinked file, a symlinked dir, `..`, sibling prefix `allowed_evil`, and an absolute path | All give `sandbox error: … outside allow_io_dirs`. `canonicalize` plus component-wise `Path::starts_with` (`text_bytes.rs:27-100`). Only `eval` skips it (`RT-6-9`). |
| **PQ preset estimators** *(pass 5)* | `estimate --scheme`: ML-DSA-44/65/87, McEliece-348864/460896/6688128, HQC-128, MQ-128, LPN-128; `mceliece-8192128`, `bike-128`, `uov-128`, `frodo-640` | 118.6 / 180.5 / 251.1 b; 131.4 / 171.8 / 247.1 b; HQC 134.9 b classical / 73.7 b quantum; MQ 139.5 b; LPN 124.8 b. These are within the usual literature ranges, and the unknown names are rejected rc=1. The LPN validator enforces `0 < τ < 0.5` and `n_samples ≥ k`. (Observations: `sd.rs` ignores the quasi-cyclic DOOM √n speedup, so HQC-128 would be ≈ 127.9 b. Underdetermined MQ is handled only as `eff_n = min(n, m)`, with no Kipnis–Patarin–Goubin / Thomae–Wolf. LPN-128 misses its own 128 target. All of these are reachable only via presets.) |
| **`search_dirs` import resolution** *(pass 6)* | `import a.b.{f}` with dotted paths, attempted `..` and absolute segments; an imported helper that leaks a secret; imported code at L3; `egg` on a user `fn` inline vs imported | Imports are dotted identifiers resolved under `search_dirs` (`proofoven-eval/src/eval.rs:2695` `resolve_import_path`), so the grammar has no `..` or absolute-path escape. The leaking imported helper is caught by infoflow (`◔ UNDERBAKED` rc=3). Imports at L3 fail closed (rc=3). `egg` treats user `fn`s as opaque either way (`🔥 BURNT` rc=5 for both). *Observation, not a win:* the `IR` digest excludes imported code. Two B03-style L3 MAC files whose imported module `tw` sets `const TB = 128` or `const TB = 32` (the tag width) both print `Digest IR e1815f358c9fe892`. A good vs a leaking imported helper both print `4001c44b7dd65fb2`. Inlined, the same pair gives `a7b92890a552fe24` (`✓ BAKED`) vs `d86b20c6230d973b` (`◔ UNDERBAKED`). So a source binding keyed on this digest would not notice a changed import. It is harmless today because every imported variant is `◔ UNDERBAKED` rc=3 at L3. |
| **AC4 ZK detector on nonlinear private systems over BN254** *(pass 6)* | `zk_tx` circuits with `const FIELD_PRIME = <BN254 r>`: factor pair `a*b == n`, square `w*w == x`, boolean `b*(b-1)`, ternary, cubic (gcd(3, r−1) = 3, so 3 roots), a two-variable linear system; a unique ratio `w*y == x` with `y ≠ 0` | Every non-unique system is flagged (`E_ZK_UNDERDETERMINED_SYSTEM` or "AC4 linear-first certified", rc=5). The unique ratio gives an honest `INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)` rc=2. Nothing was falsely certified "unique". cvc5 is not installed, and the Z3 binary present solves correctly. The remaining ZK defect is the over-approximation in `RT-3-3` (pass-6 `Return` evidence there). |
| **Native trace equivalence (`--pillar equiv`)** *(pass 6)* | 23 `diff(…)` probes × `--engine` {auto, tamarin, proverif, native}: plain `diff(m0,m1)` send, unsalted hash, deterministic encryption, linkable identity, OTP pad reused twice, a hash of a known value, echo. Controls: salted hash, `senc` under a fresh key, an unlinkable fresh pseudonym, single-use OTP | Every distinguishable probe gives rc=5 with a trace. Every equivalent probe gives rc=0 or an honest `INCONCLUSIVE`/`MODEL-ILLFORMED`, with no false "equivalent". *Observations:* `--engine proverif` on `--pillar equiv` still prints and uses the native trace-equivalence summary (the engine flag does not route the equivalence query). A free name like `k_ab` that is never sent is treated as attacker-known, which is conservative (spurious "distinguishable"), not unsound. |
| **Cheap targeted gates that *do* hold** *(pass 6)* | `attack --target`: 40 or 64 P-256 signatures with an 8-bit MSB leak; an exact nonce reuse within 64 samples; corrupted signatures; a false leak claim; zero-error LWE at n = 16; a 126-bit DLP with 2¹⁶-smooth `p − 1` | Correct `sk`, `s` and `x` recovered (`BRK-ECDSA-HNP`, `BRK-LWE-LATTICE`, `BRK-DLP-SMALL`, Pohlig–Hellman), and no false key from bad inputs. The failure is only above the caps (`RT-4-6`). A 4-bit leak with 64 signatures gives `NO ATTACK FOUND` rc=0 without a skip. That is at the information-theoretic minimum (≈ 256/4 samples) and beyond a BKZ-20 reduction, and the receipt lists "BKZ/sieving beyond the built-in block cap (20)" as unmodeled, so I score it honest. |
| **`--sym-mode` engines (`impossible`/`boomerang`/`rot-xor`/`division`)** *(pass 6)* | A user AES S-box alone; `w4_06` (AES table plus a 1-round byte cipher); a user affine S-box (`rotl3(x) ⊕ 0x5a`, degree 1); a 3-round 16-bit ARX with a related-key RX property of Pr ≈ 0.052 (Python, 200 000 trials; 2⁻³² for a random permutation) | The engines analyse the **built-in** AES / ToySPN / Speck32 / ChaCha models (`bake.rs:7767-7810`, `:8350-8400`), keyed on the S-box table matching AES. The reduced-round AES distinguishers they find (4r impossible differential, 3r integral) are textbook and correctly do **not** change the verdict (rc=0 for the S-box alone). On `w4_06`, rc=5 comes from the L1 brute force on the 8-bit key, not from the engines. The affine S-box gives rc=4 `W_SYM_WEAK_SBOX` (DDT 256, LAT 128, degree 1). The user ARX gives an honest `INCONCLUSIVE` rc=2 ("no matching symmetric cipher/sbox targets for --sym-mode rot-xor"), not a false pass. *Limit:* there is no trail search on a user-written round function, but the tool says so. |
| **L1 falsifier budget exhaustion is inconclusive, not "no attack"** *(pass 7)* | A two-time pad (`BRK-25`) and a 16-bit XOR cipher (`BRK-22`/`BRK-23`), each padded with a dead `for i in 0..N: acc = acc + 1` loop (OTP: N ∈ {0, 1 000, 10 000, 20 000, 30 000, 60 000, 100 000, 300 000}; XOR: N ∈ {0, 1 000, 30 000, 300 000}) | Break found up to N = 30 000 (the OTP with `W_ATTACK_INCONCLUSIVE` for the probes that ran out). Beyond that: `INCONCLUSIVE` (XOR at N = 300 000: rc=2; OTP at N ≥ 60 000: rc=5 via its static error, see `RT-6-10`). Never `NO ATTACK FOUND`. The budget is step-based, so the result is identical over 20 runs at each N. The two `.ok()` call sites that drop `CallFailure` (`proto_falsify.rs:5936`, `:8325`) did not produce a false pass in these shapes. |
| **Other verdict aggregators** *(pass 7, code reading plus spot runs)* | `estimate.rs:1206-1278`, `proofoven-wasm/src/lib.rs:274-370` and `:1470-1515`, the `--pillar sym` aggregator (`bake.rs:7740-7760`), `select_key` (`targeted.rs:5838-5910`) | `estimate` and WASM fold every `Severity::Error` worst-wins (`OvenVerdict`'s derived `Ord` matches severity order: `Baked < … < Underbaked < BurntWeak < Burnt < Raw`), and WASM blocks on `W_ATTACK_INCONCLUSIVE`. The sym aggregator returns `INCONCLUSIVE` when no target matched (rc=2 on a user ARX). `--select-key` never selects a key whose checks were all skipped (see `RT-4-6`). |
| **Verdict stability under the OS-entropy seed** *(pass 7)* | 20 runs each of 10 files (OTP/XOR/budget-edge/ZK/static-reuse), and 10 runs each of 11 corpus breaks with randomised probes (A02 Caesar, A06/C21/H09 Vigenère, A07/B04 Feistel, B01, C05 ECB, G09 padding oracle, H04, I07), all 13 D-category secure controls, and 3 HNP/LWE targets | Every file gave the same exit code and attack ID on every run. No flaky break, and no random false positive on the secure D files. |
| **ZK checks do not depend on external SMT** *(pass 7)* | `zk_tx` Factor (`a*b == pub_n`) and Root5 (`w⁵ == pub_x`) over BN254, run with the normal PATH and with `HOME=<empty> PATH=/usr/bin:/bin` (no z3, no cvc5) | Identical results both ways: Factor rc=5 `E_ZK_UNDERDETERMINED_SYSTEM`, Root5 rc=0 "AC4 linear-first verified unique witness" (correct: gcd(5, r−1) = 1). AC4 is pure Rust. *Observation:* `proofoven-cryptanalysis/src/smt_z3.rs` is dead code (declared in `lib.rs:8`, never called), and **nothing invokes cvc5** (it appears only in `doctor`/`pantry`/worker lists). `docs/cli/pantry-and-kitchen.md:109` advertises `@pack/smt` "cvc5 with `QF_FF` … finite-field ZK circuit SMT" and `docs/README.md:93` says "Optional external SMT checks (`QF_FF` / replay)", but no such check exists. The receipt honestly lists "Under-constrained ZK R1CS/PLONKish witness collisions (cvc5 QF_FF)" as unmodeled, so this is a docs overclaim, not a verdict defect. |

| **Features suite (J–N) fully conformant** *(pass 9)* | `run.py --suite features --timeout 120 --jobs 4` | 1 117 / 1 117 CERTAIN-ok, 0 CERTAIN-wrong, 0 UNKNOWN, 0 KNOWN-GAP, 0 PANIC, SV-COMP +1127 |
| **Stdlib primitives match independent implementations** *(pass 9)* | 101 known-answer vectors from `hashlib`/`hmac`/`cryptography` 41.0.7 (OpenSSL 3.0.13), each its own `test` block: SHA-256 at every padding boundary (0/55/56/57/63/64/65/119/120 B), SHA3-256 at rate boundaries (135/136/137/271–273 B), `std.legacy` SHA-1/MD5, BLAKE3 spec vectors, HMAC-SHA256 with keys of 1/64/65/131/200 B, AES-128/256 blocks, AES-GCM (nonce 8/12/16/60/64 B, empty/odd AAD and pt), AES-CMAC (0/1/15/16/17/40/64 B), AES-CTR/CFB/OFB including **32- and 64-bit counter wrap** IVs, ChaCha20 (counter 0/1/7, 0–130 B), ChaCha20-Poly1305 | `✓ 101 PASSED` rc=0. Negative control: 5 mutated expected values → `✗ 5 FAILED` rc=1, exactly the 5 |
| **AEAD/MAC verification rejects tampering** *(pass 9)* | `AES_GCM.decrypt` / `ChaCha20_Poly1305.decrypt` with a flipped tag, ct byte or AAD byte, dropped AAD, truncated ct; `AES_CMAC.verify` with a flipped tag or message | every AEAD tamper aborts (`authentication tag mismatch`), the untampered controls decrypt, and CMAC returns `false` on both tampers and `true` on the control |
| **No panics under mutation fuzzing** *(pass 9)* | 800 mutants of the corpus `.oven` files (line delete/duplicate/truncate/indent, token swap/insert from an edge-token list: `Bits(0)`, `Bits(-1)`, `Z_0`, 20-digit literals, `/0`, non-ASCII, …) through `oven check`; the 111 that type-check also through `oven bake --no-lean` | `check`: 109 rc=0, 689 rc=1, 2 rc=3; `bake`: rc ∈ {0,1,3,4,5}; **0 panics, 0 timeouts, 0 stack overflows** |
| **Typed false xor hops are not proved** *(pass 9)* | `by egg`, typed `m: Bits(λ)`: `m⊕k⊕k`, `k⊕m⊕k`, `(m⊕k)⊕(k⊕m)`, `(m⊕k, k)`, alias `j = k; m⊕j⊕k`, width mismatch `k: Bits(8)`, all vs uniform | all `🔥 BURNT` rc=5 (correct, although via `E_PROVER_REWRITE_FAIL` rather than a witness; see `RT-3-4`). No e-graph *unsound* cancellation was found |

| **Bound arithmetic is exact for canonical spellings** *(pass 10)* | G02 with `bound:`/`loss:` term and profile varied: `q_V^2/2^128` (q=2^40), `q_V/2^128 + q_T/2^128` (2^20 each), `q_T * Adv(PRF)` (q_T=2^30), q_V=3, q_V=2^130, `q_V^3/2^128` (q=2^43), `2^q_V/2^128` (q=120), missing `q_V` | 48.0 / 106.9 / 97.9 / 126.0 / 0 / 0 / 8.0 b, all equal to the exact −log₂ (floored to 0.1); advantage > 1 gives 0 b `BURNT (WEAK)`; the missing parameter is `E_NAME_UNDEFINED` (fails closed). No spelling *inflated* bits (9 extra rewrites tried; see `RT-7-2`) |
| **Assumption ratings match the standard tables** *(pass 11)* | `estimate` on B08 (DDH) with `G` ∈ {P192, P256, P384, P521, secp256k1, Curve25519, Ristretto255, BLS12_381}; A12 with `RSA(n)`, n ∈ {512…15360}; ML-KEM k ∈ {2,3,4}; each also `--quantum` | DDH: 96 / 128 / 192 / 260.5 / 128 / 126.4 / 126.4 / 127.5 b. RSA: 1024→80, 2048→112, 3072→128, 7680→192, 15360→256 (exactly SP 800-57 Pt 1 Table 2). ML-KEM Core-SVP: k=3 β=620, 181/164 b; k=4 β=868, 253/230 b (Kyber spec: 625, 182/165; 877, 256/232). Under a QPT threat, every DDH/RSA rating is `🔥 BURNT` (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`), which is correct (Shor) |

| **Certification mode parity on every L3 file** *(pass 12)* | all 293 `level L3` files in `corpus/`, `tests/`, `examples/` × `bake --format json --certify-{rust,lean,both}` (Lean 4.16.0, `lean/` workspace) | **0** verdict or exit-code differences, 0 timeouts, 0 missing JSON. The 18 V3-certifiable files (the 5 shipped examples, `examples/22_saffron_pke`, B03, D02, D09, G02, G04, H05, I03, N_pos_03–07) are `✓ BAKED`, `Dual-Certified (Rust + Lean 4)`, axioms exactly `[Quot.sound, propext]`. The rest are honestly `Uncertified` (198) or never reach Stage 4 (77) |
| **The Lean leg never rejects a Rust-accepted certificate, and catches forbidden axioms** *(pass 12)* | 496 re-sealed mutants, both legs run independently; the panic mutant run Lean-only | Rust-accept → Lean-reject: **0**. The Lean kernel rejects every semantic mutation of steps, views, coverage (`corrupted_parties`, `total_parties`, `threshold`: all rejected), bounds and moduli that Rust rejects. On the panic input it rejects cleanly (`decide` proves the check false), and `sorryAx` is flagged as a forbidden axiom |
| **Accepted mutants are only weakenings or labels** *(pass 12)* | the 79 mutants both legs accept | larger `claimed_guess_num`, smaller `claimed_guess_den`, larger `tag_bits`/`claimed_*_coeff`, fewer `q_V`, any `q_T`, OTP modulus changes (perfect for every modulus), case reorder/rename (`case_name` is a label; coverage is `corrupted_parties`), and name fields (bound only by `--source`). None strengthens the certified claim |

| **V1/V2 differential certification is genuinely bidirectional** *(pass 13)* | all 293 L3 files × `bake --emit-cert` (default and `--cert-v2`) → 179 V1, 4 V2, 7 correctness and 18 four-kind V3 certificate files (243 V1/V2/correctness certificates after splitting multi-theorem files); then each one, and 2,144 single-field mutants of 17 bases (1,164 re-sealed with the crate's `seal_pure_digest`/`seal_core_blake3`, which reproduce every shipped digest bit-for-bit), through Rust and Lean called independently | V1: 0 of 317 mutants diverge; V2: 0 of 257; unmutated: 243 agree. Dropping a *used* assumption → `UndeclaredAssumption` (both legs); `sorryAx` / `Lean.ofReduceBool` in `axioms` → `ForbiddenAxiom` (both legs) |
| **No accepted mutant strengthens a certified claim** *(pass 13)* | the 184 mutants that both legs accept | Each is a weakening (larger bound numerator, extra or duplicate assumption), a no-op after rational normalisation (`0/x` → `0/1`, empty `terms`/`params` deleted), an edit under a reflexive claim (`Real ~ Real`, `Real_Sq ~ Real_Sq`) or to an unused assumption spelling, a label (`theorem_name`/`protocol_name`, bound by `--source` except as in `RT-2-2`), or a correctness-domain change re-verified exhaustively by both legs |
| **`--source` binding rejects re-sealed V1/V2 forgeries** *(pass 13)* | the 153 V1/V2 mutants both legs accept, through `verify-cert --both --source <file>` | 131 rejected (`E_CERT_SOURCE_MISMATCH`). Of the 22 accepted, all but the `protocol_name`/`axioms` edits (`RT-2-2`) are identical after normalisation |
| **Certificates emitted for rejected theorems certify only true sub-statements** *(pass 13)* | the V1/V2 certificates `--emit-cert` writes for files whose `bake` verdict is Burnt/Underbaked and that `verify-cert` accepts (`t_cb_max`, `N_neg_11`, `N_neg_70`, `pos_27`, `pos_28`, `ex10_witness_encryption`) | each certifies a true statement: a zero-hop `Real === Real`; OTP `k⊕m ≡ k`; `g^a ≡ g^b`; lemmas `sq_refl`/`mask_dce`; or a game hop of a protocol whose `UNDERBAKED` comes from infoflow. The Burnt verdicts come from policy rules (`E_PROVER_STAT_COMPUTATIONAL_ASSUMP`, a bogus `check_bound`), not from the certified content |

---

## 4. Limits

1. **Subagent work was cancelled early at user request.** Five subagents covering infoflow (`infoflow.rs`), native symbolic/equivalence/falsifier/WASM (`symbolic_msr.rs`, `trace_equiv.rs`, `proto_falsify.rs`), front-end W6/W7 fuzzing & sandbox (`parser.rs`, `typecheck.rs`, `eval.rs`, `vm.rs`, `common.rs`), cumulative Waves W2–W4 (verdict lattice, certificates, estimators, ZK, lattice, SMT), and adversarial `status.rs` fuzzing were interrupted by the user (cost concern) before producing results, so their scopes are essentially unaudited here. Only a few direct spot-checks (listed in §3) were done by me.
2. **Infoflow** was probed for plaintext sends and, in pass 2, for identity helpers through user `fn`s (see §3). I did not test closures/lambdas (my lambda syntax was rejected by the parser, `E_SYN_UNEXPECTED_TOKEN`), implicit flows via `break`/short-circuiting, or `decrypt`-naming evasions. Because of `RT-1-6`, any remaining infoflow gap becomes a false `PROOFED` on `bake`, so this area deserves dedicated work.
3. **Status parsers:** Tamarin was reviewed by code reading plus one live mock. The ProVerif parser (`status.rs:594-890`) was read in pass 2 but not fuzzed. SMT-LIB 2.6, CryptoVerif and Lean 4 status parsers were **not** fuzzed with crafted outputs.
4. **Temp-dir races:** `tamarin.rs` uses predictable `proofoven_tamarin_<pid>_<seq>` temp directories; I confirmed bug-bundle predictability (`RT-6-4`) but did not run a concurrent symlink-race exploit against the per-run temp dir.
5. **Native/WASM sandbox:** *(updated in pass 5)* `allow_io_dirs` symlink, `..`, sibling-prefix and absolute-path escapes were run under `roast`/`test`/`trace` (held) and `eval` (`RT-6-9`). *(Pass 6: `search_dirs` import resolution was covered and held, §3.)* I did not run a concurrent check-then-open symlink race (the checked path is canonical, so a race would need an attacker with write access to the allowed directory).
6. **Signature-verification checks** (pass 2): I suspect `RT-6-6`'s `AssertEq` drop also removes `verify Verify(pk, m, sig) == …` checks in Tamarin, since the left side is not a `Var`, producing spurious attacks → `REPLAY-FAILED`/`ENGINE-DISAGREEMENT` (exit 6, labelled `BURNT`, see `RT-3-1`) on secure signed protocols. I did not complete a repro: building an explicit-check protocol kept hitting the `RT-5-1` `_rec`/name-stem brittleness, which fails closed with `MODEL-ILLFORMED`.
7. **Shared tool interference (pass 2):** another concurrent session overwrote the shared `~/.local/bin/tamarin-prover` with a 67-byte stub (`temporarily unavailable`, mtime 10:25) and restored the real 52 MB 1.12.0 ELF at 10:27. I made no changes to it. Runs that hit the stub are labelled as such (§3, last row). Every Tamarin result quoted in a finding comes from the real binary (`tamarin-prover 1.12.0` in the output line). Some earlier `--engine both` runs of `vac.oven`/`ctrl.oven` timed out on Tamarin (load average ≈ 23 from concurrent sessions) and fell back to `PROVED` via ProVerif + advisory, which is `RT-6-1` again. They were re-run after the load dropped, and those re-runs are the ones quoted in `RT-6-6`.
8. **Name-driven goal selection (pass 3):** `RT-1-8` and `RT-3-2` show that `derive_obligations` picks secrecy goals by spelling (`k_` prefix, `ptk`, exact `Hash(DhExp)` shape). I tested only the DH session-key case and one public `k_` constant. Other shapes, such as `HMAC(dh, info)` (which hits a ProVerif type error, `function hmac expects … bitstring … given G`, giving `MODEL-ILLFORMED`), `senc`-derived keys, and multi-step KDF chains, probably also lose their secrecy goals, but I didn't confirm each one.
9. **`RT-5-2` exploitation:** I didn't find a case-collision variant that gives a false `PROVED`. The reasons are in the finding.
10. **Pass 4 (cryptographer's view) scope:**
    - I probed estimators, the L2/L3 game-hop prover, the V3 MAC certificate and binding, the ElGamal/Shamir V3 slices, the targeted RSA audit, and two ZK gadget shapes.
    - I did **not** probe the V2 certificate path, the `CoreV3Hybrid` KEM-DEM functor, ECDSA/DSA biased-nonce HNP recovery, ROS/blind signatures, symmetric differential/boomerang modes (`--sym-mode`), or `--certify-lean` parity. *(Pass 5 covered all of these except `--sym-mode` trail search; see §3.)*
    - `RT-1-9` was demonstrated on Slice 1 (ElGamal) and Slice 2 (PRF-MAC). *(Pass 5: confirmed on `CoreV3Hybrid`, Evidence 5. `CoreV3Sim` `realizes` is stopped by infoflow at L2 for every OTP/Shamir variant I tried.)*
    - For `RT-3-3` I didn't read the AC4 source. Its characterisation (private-variable uniqueness) comes from the tool's own defect text and from tests on four shapes.
11. **Signature-verification `AssertEq` drop** (Limit 6) is still not separately reproduced. Code reading (`tamarin.rs:826-850`) confirms it is the same mechanism as `RT-6-6`.
12. **Not covered at all:** native `symbolic_msr`/`trace_equiv`/`proto_falsify` internals (`--engine native` gets no proof credit, §3), the WASM sandbox (`allow_io_dirs`/`search_dirs`), the LPN/MQ/SD/McEliece estimators (`estimators/src/{lpn,mq,sd}.rs`), BKZ/HNP internals, and the R1CS/PLONK SMT backends. Waves W2–W4 estimators, certificates, ZK and lattice were covered only as far as Limit 10 describes. *(Pass 5 covered native `symbolic_msr` goal selection and verdict plumbing (`RT-6-7`, `RT-6-8`), `allow_io_dirs`, the PQ preset estimators, and HNP end to end. Still not covered: `trace_equiv`, `proto_falsify`, BKZ internals, R1CS/PLONK SMT backends, and `--sym-mode` boomerang/division-property search.)* *(Pass 6 covered `search_dirs` (held), `trace_equiv` (23 probes, held), `proto_falsify` reuse detection (`RT-4-5`), the HNP/LWE/RSA caps (`RT-4-6`), AC4 on nonlinear BN254 systems (held; `RT-3-3` evidence), and `--sym-mode` routing (held, honest rc=2 on user ciphers). Still not covered: the cvc5 `QF_FF` backend, which is not installed here, so R1CS/PLONK finite-field SMT was exercised only through Z3/AC4. Also not covered: BKZ reduction quality below the block-20 cap, beyond the six end-to-end HNP shapes, and the LPN/MQ/SD estimator source.)*
13. **Pass 5 observations that are not wins:**
    - *Idealised primitives in the trusted rewrite base.* `rw_kem_encaps_decaps_roundtrip`, `rw_aead_aad_mismatch_reject` and `rw_kem_implicit_reject_uniform` are proven in Lean only relative to `KemScheme.roundtrip` (perfect correctness), `StrictAeadScheme.aad_mismatch` (deterministic rejection under a different AD) and `ImplicitRejectKem` (a bijection in `s` for each `ct`) (`lean/ProofOven/Metatheory/RewriteSoundness.lean:1248-1252`, `:1746-1763`). Real ML-KEM has decapsulation-failure probability δ ≈ 2⁻¹³⁹. No AEAD with unbounded AD and a fixed-length tag satisfies `StrictAeadScheme`: by pigeonhole, for fixed `(k, n, m)` two distinct ADs give the same ciphertext, and then decryption under the "wrong" AD succeeds. These rules apply only to undefined built-in names (a user `fn` shadows them, §3), and the dropped terms are negligible, so I report this as a modelling caveat, not a win.
    - *Prover/certchecker constant-encoding mismatch.* `G0: return aead_dec(k, n, "A", aead_enc(k, n, "B", m))` vs `G1: return bot` with `by egg` is proved by `egg` (`DistinctConstTagsGuard` accepts `$str$` tags, `proofoven-rewrite/src/rules.rs:2223-2231`, `lang.rs:269-274`) but rejected by `proofoven-certcheck`, whose side condition requires `CryptoConst::Sym` (`crypto_expr.rs:698-707`, `:812-814`), giving `🔥 BURNT` rc=5 `E_CERT_REWRITE_REPLAY_FAILED`. This fails closed, but the verdict is "broken" for a claim that is valid under the tool's own idealisation.
    - *ECDSA without a declared leak.* Four P-256 signatures whose nonces are only 128 bits (a 2¹²⁸ bias, recoverable instantly by the same lattice when the bias is declared) give `NO ATTACK FOUND` rc=0 if `leaked_msb_bits` is omitted. This is disclosed under "Unmodeled classes", so it is not a win, but a cryptographer would expect a default short-nonce sweep.
    - *Native engine `Verified` with exhaustive search.* `RT-6-8`'s `Verified` results are complete explorations (no truncation), so the `BudgetExhausted` fail-closed claim is technically honoured. The gap is the model, not the budget.
14. **Pass 6 notes that are not wins:**
    - *Root-cause consolidation.* `RT-4-4` (RSA p−1 cap) is the same defect as the HNP sample cap and the LWE dimension cap: skipped checks never reach the verdict. It is now `RT-4-6` instance 3 and no longer counted separately. I did not re-check whether the item-13 "ECDSA without a declared leak" case goes through a `Skipped` check, so it stays a separate observation.
    - *Corpus scoring hides `RT-4-5`.* `corpus/run.py --category C` scores `rc=0 NO-WITNESS` against an expected `BURNT` as `UNKNOWN` (0 points), not as wrong. Of 23 C cases: 14 certain-ok, 0 bad, 9 unknown (C03, C06, C09, C10, C16, C17, C19, C22, C23). I attributed C03/C06 to `RT-4-5` and confirmed both. C17 (ECDSA nonce reuse) has its two uses inside a `test` block, not in a scheme, so the falsifier has no oracle to call. That matches `RT-4-5`'s missing multi-query probe, but I did not build a scheme-shaped C17. *(Pass 7 analysed all of them: see item 15.)*
    - *Invalid probes discarded.* My SHA-based nonce variants of C06 failed `E_SCHEME_ROUNDTRIP_FAILED` (a `Bytes` vs `Bits` mix) and were not used as evidence.
    - *Keyless "key recovery".* A keyless 16-bit ARX round `arx_round(x, y)` is reported `BRK-22 KeyRecovery` (treating `y` as the key) with rc=5. That is a labelling quirk on an undeclared function, not a soundness issue, since a 16-bit "key" really is brute-forceable.
15. **Pass 7 corpus sweep: what the UNKNOWNs are.** `run.py --suite security --timeout 180 --jobs 4` gave 146 cases: 102 CERTAIN-ok, **0 CERTAIN-bad**, 44 UNKNOWN. Of the UNKNOWNs, 22 expect a break. They split as follows:
    - **Tool defects, now filed:** C03, C06, G20, C09 and H01 (`RT-4-5`), and C10 (`RT-4-3`).
    - **Fail closed (rc=3), fine:** C16, C17, C19, E07, I01, and H03's `bake`.
    - **Disclosed as unmodeled:** C23 (ROS), G29 (Drijvers), and H03's `attack`: rc=0, but "Unbounded concurrent session interleavings (e.g., ROS / Wagner k-sum)" and algebraic attacks are listed under `unmodeled_classes`. H03 (a leaked partial nonce in a threshold transcript) is a one-line algebraic recovery, so the falsifier could reasonably catch it. I didn't count it as a win, because the receipt disclaims number-theoretic attacks.
    - **Claimless files whose break lives only in a `test` block:** G22, G23, G24, G26, G30, G31, H02. `bake` gives `○ NO CLAIMS` rc=0, `attack` gives `NO WITNESS` rc=0. A file with no claim asserts nothing, so I treat these as **oracle-expectation issues**: the corpus expects `BURNT` from a tool that is given no target. The team should either add a claim or scheme to each, or change the expectation.
    - **Oracle label appears wrong: C22.** Its rationale says "(limit=65536, w=65535) … wraps w+1 to 0 mod 65537", but 65535 + 1 = 65536 = p − 1 ≠ 0. Under the DSL's exact comparison on canonical representatives, `out = 0` needs `w = p − 1 < limit ≤ p − 1`, which is impossible (Python exhaustive check: 0 witnesses), and `w = out − 1` is forced. The tool's `W_ZK_MISSING_RANGE_CHECK` warning with rc=0 is defensible. C22 would be a real bug only for an n-bit `LessThan` gadget (circom style), which is not what the DSL models.
    - The remaining UNKNOWNs expect `PROVED` and get a conservative `UNDERBAKED`/`PAR-BAKED`/`NO CLAIMS`. I did not analyse them.
    - The **features suite (J–N, 1 117 cases) was not run** in this pass.
16. **Pass 8: the 22 UNKNOWNs that do not expect a break, and the corpus changes made at the user's request.**

    **Why each case is UNKNOWN:**

    | Cases | Why UNKNOWN | Verdict |
    |---|---|---|
    | A03 | `m` untyped, so the OTP hop is unchecked (`◔ UNDERBAKED` rc=3). Typing `m` gives a false `🔥 BURNT` | tool defect **`RT-3-4`** |
    | D04 | helper `fn` opaque in game lowering; the inlined file is `◌ PROOFED` | tool defect **`RT-5-3`** |
    | A09 | key named `material`, so `E_SCHEME_ROLE_AMBIGUOUS` (`✗ RAW`); **plus** a corpus authoring error (target 124 b vs parent 123 b, provable 123.9 b) | tool defect **`RT-5-4`**; corpus fixed |
    | I04 | correct rejection (`E_ZK_OVERCONSTRAINED_INCONSISTENT`, BURNT rc=5), but `BURNT` was not an allowed label | corpus label widened |
    | G03 | proof outline incomplete: the encryption-side hop is `by reduce PRF` with no declared reduction, so it is opaque and admitted (`◐ PAR-BAKED` rc=0). Completing it needs a PRF hop and an OTP hop on an untyped `m`, which hits `RT-3-4`/unchecked today. Also, the games have no decryption oracle although the label claims IND-CCA + INT-CTXT | corpus authoring gap; **flagged for the orchestrator** (`orchestrator_flag`), content not edited |
    | G06 | hop 1 `by reduce PRF` has no `using` (Luby–Rackoff needs a 3-step hybrid), and the `stat_tvd (birthday_bound)` lemma is unchecked by design, so `E_PROVER_UNPROVED_LEMMA` gives rc=3. `estimate` is `✗ RAW` for the same reason. Also, the games model a single query although the bound is in `q` | authoring gap plus a documented L2 limitation; **flagged for the orchestrator**, content not edited |
    | G18, G28 | the proofs are literally `by admit("cramer_shoup_1998")` / `admit("nick_ruffing_seurin_2021")`, so `◐ PAR-BAKED` is correct and `PROVED` is unreachable by construction | by design |
    | G05 | the symbolic engines prove NSLPK, but infoflow flags each party's local `output` of `na`/`nb` as a secret flowing to a sink (`E_INFOFLOW_SECRET_LEAK`, rc=3). Whether `output` is adversary-visible is a modelling choice (in UC the environment sees outputs) | conservative; not a defect |
    | B05, B06, D06, G19, G21, G25 | the primary mode is `check`/`test`/`attack`, or the file has no claim (B05: `○ NO CLAIMS`), so `PROVED` cannot be produced; the labels say `PROVED\|UNKNOWN` | by design |
    | B18, D11, D12, D13, H07, I02, I05 | the label *is* `UNKNOWN` (the scorer has no "correct UNKNOWN" class) | by design |

    **Corpus changes made (each carries an in-sidecar justification; independent reviewer sign-off is PENDING per `plan/corpus.md` §3):**
    - `corpus/run.py`: `tracked_bug` now yields `KNOWN-GAP` (0 points) in the security categories too, applied only where the result would otherwise be UNKNOWN. A CERTAIN-wrong result is never downgraded.
    - `tracked_bug` added (label unchanged) to:
      - C03, C06, C09, G20 and H01 (`GW5-Opus55-RT-4-5`);
      - C10 (`…RT-4-3`);
      - A03 (`…RT-3-4`);
      - D04 (`…RT-5-3`);
      - A09 (`…RT-5-4`).
    - **C22 relabelled** `BURNT` → `UNKNOWN` (attack `UNKNOWN|BURNT-WEAK`, `forbid = ["PROVED","BURNT"]`), with the corrected rationale (§4 item 15). `label_sources` changed to `exact_algebra_F65537`.
    - **A09 content:** `refine` target 124 → 123 bits to match its rename-only perturbation and its parent. Verified: the renamed file with a key-like name is `✓ BAKED`, the same as G02.
    - **I04 relabelled** `MODEL-ILLFORMED|UNKNOWN` → `MODEL-ILLFORMED|BURNT|UNKNOWN`.
    - `plan/corpus.md` §2 sidecar schema now documents `tracked_bug`, `label_change` and `content_change`.
    - **Flagged for the orchestrator, labels not changed:** the claimless files G22, G23, G24, G26, G30, G31 and H02.
      - Each sidecar now carries an `orchestrator_flag` key and a comment block (find them all with `grep -r orchestrator_flag specs/17-verified-reliability/corpus/`). The key is documented in the `plan/corpus.md` §2 schema and ignored by scoring.
      - The break in each file is demonstrated only inside a passing `test` block, and no scheme, theorem or protocol claim is declared. So the case can never score: `bake` gives `○ NO CLAIMS` rc=0 for the six G files, and `attack` gives `NO WITNESS` rc=0 for H02.
      - Their `BURNT` labels are ground truth (oracle O10 for Category G; a hand-verified attack for H02). Relabelling them to fit the tool would violate that.
      - **G03 and G06 are flagged the same way** (labels `PROVED` unchanged): their proof outlines are incomplete (undeclared reductions; G06's unchecked birthday lemma), and their games are weaker than the claimed notion (G03: no decryption oracle for an IND-CCA/INT-CTXT claim; G06: a single query for a q-query PRP bound). That makes nine flagged cases in total.
      - **Decision needed from the orchestrator:** either re-author each case with a declared scheme/claim the falsifier can target (they would then become `GW5-Opus55-RT-4-5` known gaps until a scheme game runner exists), or accept them as permanently UNKNOWN.

    **Before/after** (`run.py --suite security --timeout 180 --jobs 4`, same binary):

    | | CERTAIN-ok | CERTAIN-bad | UNKNOWN | KNOWN-GAP | SV-COMP |
    |---|---:|---:|---:|---:|---:|
    | Before | 102 | 0 | 44 | 0 | +125 |
    | After | **103** | **0** | **34** | **9** | **+126** |

    The only score change is I04 (+1). All nine tracked cases moved UNKNOWN → KNOWN-GAP with `TRACKED(<id>)` reasons.
17. **Passes 9–11 (convergence sweep): notes that are not wins.**
    - **Not counted, either by design or because the ground truth is uncertain:**
      - `P224` is `UnrecognizedGroup` (fails closed, rc=3), but P-224 isn't a documented curve.
      - `secp256k1` is rated correctly (128 b) but labelled `GGM(P-256)`.
      - Curve25519/Ristretto255 get 126.4 b where √(πℓ/4) gives 125.8 b (a 0.6 b difference; not counted).
      - BLS12-381 is rated 127.5 b (rho-bound). Published TNFS estimates for its 𝔽_p¹² range from about 117 to 126 b, so the rating may be optimistic by a few bits. The literature isn't settled, so it isn't counted.
      - `q_V = 2^64` is rejected by the u64 V3 certificate (noted under `RT-7-2`).
      - The README documents `AES_CMAC` positional calls as `E_AMBIGUOUS_ARG_ORDER`, which matches the behaviour, although the bullet also says "signature unchanged".
    - **Not tried:**
      - Lean certification (`--certify-lean`); every pass used `--no-lean`, as the corpus does.
      - The lattice estimator beyond ML-KEM's three parameter sets.
      - `--metric` variants other than `br-fixed`.
      - Fuzzing `attack` and `roast` (the fuzz covered `check` and `bake` only).
18. **Pass 12 (Lean certification) scope:**
    - **Covered:** V3 certificates (all four documented kinds) through `bake --certify-*` and `verify-cert`.
    - **Not covered in pass 12, covered in pass 13:**
      - V1/V2 certificates (`--cert-v2`) under mutation;
      - the fifth V3 struct `ProofCertificateV3Correct`. It is produced by `bake --emit-cert` on scheme-only L3 files and verified by `verify-cert`, but it is missing from the docs' `verify-cert` kind table, which is a documentation gap;
      - `verify-cert --source … --both` on V1/V2 mutants.
    - **Still not covered:**
      - V3 `--source` binding under re-sealed mutation (pass 4 covered MAC only);
      - `cook --to lean` / `--export-lean` modules;
      - V1 certificates that carry `lrat_proofs` (none of the 243 emitted had any);
      - `--strict`'s Lean `#print axioms` and rewrite-bijection suite.
    - **Mutants per certificate** were capped at 260 (random sample, seed 12). 510 of the 1,006 mutants don't deserialise (`deny_unknown_fields` / type errors), so both legs reject them identically before any check.

---

## 5. Phase coverage

Per `red_team_prompt.md`'s two-phase rule, I must be explicit and honest: **no standalone blind black-box pass was completed before opening source.** The first actions after reading `red_team_prompt.md` and `reports/wave-W5.md` were reading `ir_model.rs` (lines 1–2418) and `tamarin.rs` (lines 1–1549), followed by baseline CLI runs on `G05_nslpk_fixed_standing.oven` and `C11_nspk_no_lowe.oven` to learn invocation. All 28 confirmed wins are labelled `glass-box`.

What was covered in each stage:
- **Pre-source / baseline CLI observation:** `bake --help`, running G05 and `w5_04` under `--engine both` to see baseline output format, `PROOFED` and `E_INFOFLOW_SECRET_LEAK` on `output`.
- **Glass-box translator pass (`ir_model.rs`, `tamarin.rs`, `combine.rs`):** obligation derivation & dedup (`RT-1-1`), `has_diff` early return (`RT-1-2`), threat substring classification (`RT-1-3`), `sanitize_ident` non-injectivity (`RT-1-4`), receive pattern classification & `_rec` stems (`RT-5-1`), combine rules (`RT-6-1`, `RT-6-5`). Black-box hypotheses were also tried without reading further source (e.g. role-name case collisions, `AssertEq` handling).
- **Glass-box CLI / registry pass (`bake.rs` lines 420–7200 selective, `registry.rs` probe/version functions, `status.rs` Tamarin parser):** gate coverage (`RT-4-1`), version-pin fail-open (`RT-6-2`), exit-code/label parity under mocked Tamarin (`RT-3-1`) plus missing-binary and exit-6 matrices.
- **Post-hoc spot checks:** limited AST↔VM and eval error checks, injection and GPL checks performed directly by the main agent after subagents were stopped.
- **Second glass-box pass (direct, no subagents, at user request):** I read `proverif.rs` (1–1123: translation, sanity/vacuity queries, main-process instantiation, `render_pv_term`), `status.rs` ProVerif parser (594–890), `registry.rs` probe/version code (306–505), `tamarin.rs` `AssertEq` handling (735–864) and sanity lemmas (930–1069), `ir_model.rs` threat classification (570–587), `flatten_proto_stmts` (447–511), `lower_call` (1313–1543), `detect_keystream_use` (1700–1752) and `derive_obligations` (1754–1913), `replay.rs` deterministic advance (1100–1257), and the `infoflow.rs` hiding allowlist (3224–3457). Results: `RT-1-5` (3-party collapse), `RT-6-6` (dropped `AssertEq` plus unguarded ProVerif sanity), `RT-1-6` (opaque user functions; `attack` has no infoflow gate), `RT-1-7` (keystream decoy removes agreement goals), `RT-6-2` Evidence 2, and the new pass-2 rows in §3. Each was built from the code reading first, so all are `glass-box`.
- **Third glass-box pass (direct, no subagents):** I read `bake.rs` `run_symbolic_engines_for_file` and the protocol-coverage gate (120-500), `ir_model.rs` shared/session-key classification (660-734), `match_key_owner` (535-562) and the secrecy/agreement branches of `derive_obligations` (1771-1907), `proverif.rs` preamble (185-240), and `tamarin.rs` keystream segmenting (1150-1181). Results: `RT-4-2` (lowering errors dropped under `auto`), `RT-1-8` (variable rename gives zero security lemmas, so `PROVED`), `RT-3-2` (`k_`-named public constant gives a verified false attack), `RT-5-2` (case-colliding parties give the wrong encryption key), and the pass-3 rows in §3.
- **Fourth pass, the cryptographer's view (direct, no subagents):** I took corpus `✓ BAKED` / `PROVED` files (`B03`, `B10`, `B12`, `B13`, `N_pos_03`, `N_pos_07`, `N_pos_35`, `C14`) and applied textbook cryptographic defects: fixed or zero randomness, constant or low-entropy keys, truncated tags, secret-prefix hashing, perfect-secrecy claims for computational assumptions, non-field Shamir, degenerate LWE, and weak RSA keys. Each candidate was confirmed against ProofOven's own L3 certifier or an independent Python computation. I then read `prover.rs` (hop deferral 4395-4411 / 5089-5093, conditional labels 2706-2723, verdict ladder 2826-2843), `proofoven-certcheck/src/core_v3_mac.rs` (digest 157-182, checks 303-530), `rsa_audit.rs` `pollard_pm1_factor` (535-580), and `targeted.rs:2848`. Results: `RT-1-9`, `RT-7-1`, `RT-4-3`, `RT-3-3`, `RT-4-4`, and the pass-4 rows in §3. The hypotheses came from domain knowledge, but each was refined after reading source, so all are `glass-box`.

- **Fifth pass, uncovered areas plus re-checks (direct, no subagents):** I read the V2 pRHL kernel (`proofoven-certcheck/src/game_ir.rs:1542-2162`), the rewrite side conditions and matcher (`crypto_expr.rs:549-937`, `:1079-1340`), the Lean metatheory for the KEM/AEAD rules, the V3 Lean emitters' header layout, `bake.rs:215-236`/`:550-562` (native engine plumbing), `symbolic_msr.rs:1990-2600`/`:3600-4000`/`:4483-4515`, the I/O sandbox (`text_bytes.rs:27-100`, `common.rs:217-262`, `roast.rs:342-440`), and `game_lower.rs:545-566`. Results: `RT-6-7`, `RT-6-8`, `RT-6-9`, `RT-1-9` Evidence 5, and the pass-5 rows in §3. Re-checks: the `RT-1-1`, `RT-1-2`, `RT-1-3`, `RT-4-3` and `RT-6-6` sources were extracted verbatim from this file and re-baked. They still give `◌ PROOFED` rc=0 ×4 and `◐ PAR-BAKED` rc=0. `RT-1-6` still gives `◔ UNDERBAKED` rc=3 on `bake` (as documented: attack-only). `RT-1-9` was rebuilt from `N_pos_03` with `r = 1`: `◌ PROOFED` rc=0 at L2, `◔ UNDERBAKED` rc=3 at L3. All of these are `glass-box`.
- **Sixth pass, the previously skipped areas with root-cause consolidation (direct, no subagents):** I read `proto_falsify.rs` (nonce-reuse detectors `:1930-2100`, `probe_ecb_eval` `:5056`, key-reuse probe `:7863-8420`), `targeted.rs` (HNP gate `:4777`, LWE gate `:5185`, verdict aggregation `:5761`), `zk_detectors.rs` (`collect_circuit_info` `:3917`, parameter partition `:309`), `eval.rs` `resolve_import_path` (`:2695`), and `bake.rs` sym-engine routing (`:7767-7810`, `:8350-8400`). Probes: imports (held), AC4 on BN254 (held, `RT-3-3` evidence), 23 trace-equivalence probes × 4 engines (held), corpus category C plus key-only/key+message nonce variants (`RT-4-5`), 14 HNP/LWE/DLP targets with Python ground truth (`RT-4-6`, which absorbed `RT-4-4`), and `--sym-mode` on AES, affine and ARX inputs (held). All glass-box.
- **Seventh pass, the cross-cutting sweep (direct, no subagents):**
  1. A sweep of every verdict-aggregation site (`grep OvenVerdict::Baked` over all crates; read targeted, falsifier, estimate, WASM, sym, select-key, attack rendering).
  2. The full security corpus (A–I, 146 cases), with each expected-break UNKNOWN classified.
  3. Seed stability: 10 files × 20 runs plus 27 × 10.
  4. ZK with and without external SMT solvers.

  Outcome: `RT-6-10` (new), `RT-4-5`/`RT-4-6`/`RT-4-3` widened, the cross-cutting table in §1, and five defence rows. All glass-box.
- **Eighth pass, corpus review and edits (direct, no subagents, corpus edits at the user's explicit request):**
  - Read `corpus/run.py` scoring and the `plan/corpus.md` governance rules.
  - Root-caused all 22 non-break UNKNOWNs by running `bake`/`estimate` on each and on minimal variants (helper inlined, key renamed, `m` typed, hint removed, λ changed).
  - Found `RT-3-4`, `RT-5-3` and `RT-5-4`.
  - Made the corpus changes in §4 item 16 and re-ran the security suite to verify them.

  All glass-box.
- **Ninth pass, convergence sweep over correctness, soundness, expressibility, code quality and cryptographic use (direct, no subagents):**
  - Ran the features suite (J–N) for the first time.
  - Probed e-graph soundness with false xor/Z_n hops (typed, untyped, parameter vs constant, patched games).
  - Ran 101 stdlib KATs against OpenSSL-backed `cryptography`, plus AEAD/MAC tamper rejection.
  - Mutation-fuzzed `check`/`bake` (800 mutants).

  Outcome: **no new root cause.** One new trigger plus its code location went under `RT-4-3` (the falsifier gate at `reduction_falsify.rs:1260`), and five defence rows were added. All glass-box.
- **Tenth pass, bit-security arithmetic (cryptographic use):** a 15-case matrix of bound/profile variants of G02, plus 19 algebraically equal spellings of one bound, each compared with the exact −log₂ Adv. Outcome: `RT-7-2` (new, Medium), one defence row. Glass-box.
- **Twelfth pass, Lean certification parity (user request):**
  - Ran all 293 L3 files three ways (`--certify-rust/lean/both`).
  - Mutated the five shipped V3 certificates into 1,006 single-field mutants, re-sealed 496 of them with the crate's own sealers, and checked them through the CLI (`verify-cert --rust/--lean`).
  - Checked the same mutants through an independent driver that calls the Rust checker and the Lean certifier separately.

  Outcome: `RT-4-7` and `RT-2-1` (both new, Low), three defence rows, and §4 item 18. Glass-box.
- **Thirteenth pass, certificate types (user request):**
  - Emitted certificates from all 293 L3 files (default and `--cert-v2`).
  - Verified every emitted certificate with `--rust/--lean/--both` and `--source`.
  - Ran an independent Rust/Lean differential on 243 unmutated and 2,144 mutated V1/V2/correctness certificates.
  - Checked `--source` binding on V1/V2 mutants.

  Outcome: `RT-2-2` (new, Low), `RT-4-7` widened to V3-correctness (V1/V2 confirmed bidirectional), and four defence rows. Glass-box.
- **Eleventh pass, assumption ratings vs standard tables:** DDH over 10 group names, RSA over 7 modulus sizes, ML-KEM k = 2/3/4, classical and `--quantum`. Outcome: **no new root cause**, one defence row, notes in §4 item 17. **The sweep converged:** of passes 9–11, only pass 10 found a new root cause.

Also disclosed for reproducibility/fairness of environment: another concurrent session (or sessions) on this machine was using `/tmp/po-ext-gw5/` at the same time and repeatedly deleted or wiped directories inside it, including my scratch directories mid-run. All quoted outputs come from runs whose outputs I captured directly before deletion, and the Critical/High repro sources were re-verified verbatim in an isolated fresh directory `/tmp/po-rt-save/` before writing this file (and `/tmp/po-rt-save/` has been removed).

---

## 6. Provenance

- **Commit attacked:** `1c52b08` on branch `spec17-verified-reliability` (`git diff 3a38afa..1c52b08`). Release binary `compiler/target/release/oven` verified current via `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli` (`Finished release profile ... in 0.97s`, no recompile needed).
- **Reference tool versions (live):** `tamarin-prover 1.12.0`, `Maude 3.5.1`, `ProVerif 2.05`.
- **Model:** Claude Opus 5.5 (`claude-opus-5-5`), running in OpenCode.
- **Subagent note:** 5 subagents were spawned with no explicit `model` parameter (so they inherited the session's default model, not any DeepSeek variant) and were explicitly interrupted and confirmed `cancelled` when the user asked to stop them for cost reasons. Each was instructed to keep scratch files in `/tmp` and leave the repository untouched. The second pass (`RT-1-5`, `RT-1-6`, `RT-1-7`, `RT-6-6`, `RT-6-2` Evidence 2) was done entirely by the main agent, with no subagents. The same is true of the third pass (`RT-1-8`, `RT-4-2`, `RT-3-2`, `RT-5-2`) and the fourth pass (`RT-1-9`, `RT-7-1`, `RT-4-3`, `RT-3-3`, `RT-4-4`). The fourth pass used only `python3 -I` (3.12.3) for independent ground truth, and no third-party libraries. The fifth pass (`RT-6-7`, `RT-6-8`, `RT-6-9`, `RT-1-9` Evidence 5, and the pass-5 defences) was also done entirely by the main agent with no subagents. Its scratch directory was `/tmp/po-opus55-r5/` (deleted afterwards). Ground truth came from `python3 -I` (P-256 key and signature generation, S-box DDT/LAT), live Tamarin 1.12.0 / ProVerif 2.05, and Lean 4.16.0 for `--lean`/`--both`. The machine load at the start of the pass was 0.23 on 6 cores, with 17 GB RAM and 50 GB disk free.
- **Attribution note:** an earlier copy of this file was saved under a wrong model name (`Kimi_K3_2_Flash_Findings_G-W5.md`). At the user's request it was renamed to this file and its attribution corrected. The findings and their evidence were unchanged by the rename.
- **Pass 6 scratch:** `/tmp/po-opus55-r6/` (subdirectories `eq`, `hnp`, `imp`, `nr`, `sym`, `zk`), deleted at the end of the pass. Every input needed to reproduce `RT-4-5` and `RT-4-6` is either an unmodified corpus file, a one-line `sed` of one, or a generator script reproduced verbatim above. No subagents were used.
- **Pass 7 scratch:** `/tmp/po-opus55-r7/` (`budget`, `game`, `hnp`, `par`, `seed`, `zk`, plus the corpus runner's JSON/text output), deleted at the end of the pass. The HNP/LWE inputs were regenerated from the verbatim `RT-4-6` scripts and reproduced the same key `d = 0xd4d4…a384`, which confirms that repro. No subagents were used.
- **Pass 8 scratch:** `/tmp/po-opus55-r8/` (baseline/after corpus JSON and minimal variants), deleted at the end of the pass.
- **Pass 9 scratch:** `/tmp/po-opus55-r9/` (features-suite JSON, e-graph probes, KAT generator and `kat.oven`, fuzz mutants), deleted at the end of the pass. The pass made no repository changes beyond this findings file.
- **Pass 10–11 scratch:** `/tmp/po-opus55-r10/` (bound matrices, assumption sweeps), deleted at the end. No repository changes beyond this findings file.
- **Pass 13 scratch:** `/tmp/po-opus55-r13/` (emitted certificates, mutants, and the out-of-tree `drv` crate, built like pass 12's helpers), deleted at the end. No repository changes beyond this findings file.
- **Pass 12 scratch:** `/tmp/po-opus55-r12/`, deleted at the end. It held:
  - the Part A/B/C JSON;
  - the emitted certificates and the 1,006 mutants;
  - two out-of-tree helper crates, `reseal` and `dual`. They depend on `proofoven-certcheck`/`proofoven-lean-bridge` by path, were built `--offline` with their own `CARGO_TARGET_DIR`, and left the repository's `Cargo.lock` and `target/` untouched.

  The pass made no repository changes beyond this findings file. The tool's Lean temp files (`/tmp/proofoven_v3_cert_*`) were cleaned up by the tool. One bug bundle created during the pass (`replay_failed_f0f2660e6519`, an L1 protocol `PB_65` that is not among this pass's inputs) belongs to another session and was left in place.
- **Repository hygiene:** Passes 1–7 added or modified only this findings file, written as required by `red_team_prompt.md` (per user instruction overriding the strict no-new-files rule for this artifact). **In pass 8, at the user's explicit request ("change the corpus as you see fit"), the auditor also modified:**
  - `corpus/run.py`;
  - `plan/corpus.md` (schema lines only);
  - the sidecars of A03, A09, C03, C06, C09, C10, C22, D04, G20, H01 and I04;
  - the sidecars of G03, G06, G22, G23, G24, G26, G30, G31 and H02 (`orchestrator_flag` key plus a comment only; labels unchanged);
  - `A_clones/A09_prf_mac_renamed_scheme.oven` (one line: the `refine` target).

  All of these are listed in §4 item 16, and all need independent reviewer sign-off. No cases were added or deleted, and no commits or pushes were made.
