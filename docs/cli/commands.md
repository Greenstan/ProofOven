# CLI Commands Reference (`oven`)

The `oven` binary (optionally invoked through a `proofoven` symlink alias) is the unified command-line workbench for compiling, running, debugging, testing, benchmarking, attacking, proving, and exporting `.oven` projects.

---

## 1. Mental Model: Roast, Bake, Cook, Burn

| Verb | Command | Purpose |
| :--- | :--- | :--- |
| **Roast** | `oven roast` / `eval` / `repl` | **Execute & inspect:** run ciphers, scripts, and multi-party protocols on exact, random, or generated inputs and inspect `PartyView` logs |
| **Resolve** | `oven resolve` | **Synthesize primitives:** resolve property-directed L0 `stub` constraints (`properties`, `view`, `forbid`, `threat`, `min_bits`, `law`) to ranked concrete primitives or exact MUS diagnostics |
| **Bake** | `oven bake` | **Prove security:** run `Owl` info-flow, Adequacy Gates 1–6, bounded falsification, E-graph/hybrid/CEGIS/H-Coeff/indiff/AGM proof search, Lean 4 certification, and concrete bit-security estimation |
| **Cook** | `oven cook --to ...` | **Export deliverables:** produce Overleaf-ready LaTeX (`--to latex`), standalone native CLI binaries (`--to bin`), Lean 4 modules (`--to lean`), or certified Rust (`--to rust`) |
| **Burn** | `oven attack` / `oven burn` | **Break & falsify:** run cryptanalysis pillars (NT/algebraic, MILP/SAT/`QF_BV` trails, protocol/ZK/ROS falsifiers, custom plugins) and emit re-executed witnesses or Epistemic Horizon Receipts |

---

## 2. Core Execution & Playground Commands

### `oven roast` — Deterministic Execution & `PartyView` Inspector

```bash
oven roast <file.oven> \
  [--scenario <name|file.scenario.oven>] \
  [--input <Party.port=val>] \
  [--gen <fn>] \
  [--using <name=impl>] \
  [--auto-resolve] \
  [--random-inputs] \
  [--seed <hex|os>] \
  [--device auto|cpu|gpu] \
  [--max-steps <N>] \
  [--redact-secrets] \
  [--save-trace <path>]
```

Executes standalone scripts, functions, functor scheme instantiations (such as `HybridPKE(MLKEM, AES_GCM)`), ideal `functionality` blocks (`F.init()` + `inst.input(party, msg)` or named-input calls `F(S.Send = msg)` returning delivered outputs and recorded `leakage`), and multi-party protocols (including FIFO `send expr to Party` / `recv(Party)` channels and round arrows), printing side-by-side `PartyView` tables (inputs, outputs, random coins, nonces, sent/received messages, RO queries, state deltas, and cost metrics).

| Flag | Example | What It Does |
| :--- | :--- | :--- |
| `--scenario <name>` | `--scenario psica_replay` | Selects a named `scenario` block (or external `.scenario.oven` file) |
| `--input <Party.port=val>` | `--input S.InitSet={1,2,3}` | Injects or overrides a party input directly from the CLI |
| `--using <name=impl>` | `--using H=SHA256` | Swaps an ideal `stub` (`RandomOracle`/`IdealPRF`) for a concrete primitive without editing source |
| `--auto-resolve` | `--auto-resolve` | Automatically resolves constrained `stub` declarations to their top-ranked concrete primitives before execution |
| `--seed <hex\|os>` | `--seed 0xC0FFEE` or `--seed os` | Fixes deterministic `ChaCha20Rng` seed for replay, or draws 256 bits of live OS entropy (`OsRng`) |
| `--max-steps <N>` | `--max-steps 20000000` | Opt-in VM/evaluator step cap (`0` = unlimited, the default on native CLI; browser `/playground` WASM enforces `5_000_000`) |
| `--redact-secrets` | `--redact-secrets` | Masks `Secret`-labeled values when printing `PartyView` logs in CI or shared terminals |
| `--save-trace <path>` | `--save-trace run.oventrace.jsonl` | Saves a replayable time-travel trace for `oven trace --tui` or `oven trace <trace.oventrace.jsonl>` |

```bash
# Reproducible seeded run with concrete SHA256 swapped in for ideal RO H
oven roast psi_ca.oven --seed 0xC0FFEE --using H=SHA256 --save-trace run.oventrace.jsonl

# Live OS entropy run with secrets masked in output
oven roast psi_ca.oven --seed os --redact-secrets
```

### `oven resolve`: Property-Directed Primitive Resolution

```bash
oven resolve [<file.oven>] \
  [--emit-using] \
  [--write] \
  [--allow-legacy] \
  [--quantum] \
  [--format json]
```

Queries the stdlib capability catalog and curated combinator recipes against every constrained `stub` declaration in `<file.oven>`, runs seeded behavioral `law` checks in `proofoven-eval`, and returns deterministic ranked candidates. When no primitive satisfies all constraints, `oven resolve` distinguishes theoretical impossibilities (`E_RESOLVE_IMPOSSIBLE_SPEC`), legacy-only matches (`E_RESOLVE_LEGACY_ONLY`), and catalog gaps (`E_RESOLVE_NO_MATCH`) with an exact Minimal Unsatisfiable Subset (MUS) and near-miss breakdown.

| Flag | Example | What It Does |
| :--- | :--- | :--- |
| `--emit-using` | `oven resolve app.oven --emit-using` | Prints ready-to-paste `--using Stub=Primitive` flags for top-ranked matches |
| `--write` | `oven resolve app.oven --write` | Materializes rank-1 concrete `import ... as <Stub>` bindings directly into `<file.oven>` |
| `--allow-legacy` | `oven resolve app.oven --allow-legacy` | Includes deprecated/legacy primitives in the search pool (educational/cryptanalysis use only) |
| `--format json` | `oven resolve app.oven --format json` | Emits deterministic JSON byte-identical to `proofoven-wasm::resolve` |
| `--quantum` | `oven resolve app.oven --quantum` | Enforces post-quantum (`QPT`) security across all stub queries in the file |

```bash
# Inspect ranked post-quantum candidates and behavioral law results
oven resolve tests/phase06/p66_resolve/stub_aead_qpt.oven --quantum

# Materialize concrete imports before L3 certification
oven resolve app.oven --write && oven bake app.oven --level L3 --strict
```

### `oven eval` — Direct One-Liner Evaluation

```bash
oven eval <file.oven> '<expr>' [--using <name=impl>] [--seed <hex|os>] [--format rich|plain|json]
```

Evaluates any function, arrow closure, cipher, `zk_tx`, or protocol directly without a `scenario` block:

```bash
oven eval caesar.oven 'Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3))'
oven eval mlkem.oven 'MLKEM.keygen(768)' --seed os --format json
```

### `oven repl` — Interactive Cryptographic Playground

```bash
oven repl [<file.oven>...]
```

Interactive session supporting bindings, arrow functions (`=>`), random draws (`<-$`), direct protocol calls, and meta-commands (`:time`, `:bigo`, `:trace`, `:bake`, `:type`).

### `oven sweep` — Parallel Monte Carlo & Parameter-Grid Sweeps

```bash
oven sweep <file.oven> --runs <N> \
  [--expr <Bool predicate>] [--input <Party.port=val>] [--gen <fn>] \
  [--random-inputs] [--seed <hex|os>] [--device auto|cpu|gpu]
```

Runs parallel `rayon` sweeps (or sequential fallback), reporting passed/failed runs, mean operation count, duration, and throughput (`trials/s`). Provide a Bool predicate via `--expr`; otherwise the file's first declared `scenario` block is used. A sweep with neither target errors, and a non-Bool `--expr` is rejected. Use `--seed os` to draw a fresh 256-bit `OsRng` base seed.

### `oven trace` — Time-Travel Subcomponent Debugger

```bash
oven trace <file.oven | trace.oventrace.jsonl> \
  [--tui] [--using <name=impl>] [--save-trace <path>] \
  [--into-primitives] \
  [--break-on abort|oracle:<H>|nonce_reuse|round:<r>]
```

Step forward (`step_into` down to S-box/NTT/gate level, `step_over`, `step_out`), backward (`step_back`), jump, or fork execution with side-by-side `PartyView` panes. Saved `.oventrace.jsonl` traces (v1 event lines or v2 meta/event/party_view records) can be replayed directly as the input file. `--break-on` reports matching protocol aborts (`abort`), random-oracle queries (`oracle:<H>`), repeated nonces (`nonce_reuse`), or protocol rounds (`round:<r>`); the evaluator completes the run and the matching events are highlighted/filtered in the report. The interactive `--tui` trace debugger is the only debugger transport (no DAP server).

Pass **`--into-primitives`** to enable opt-in step-by-step tracing of built-in stdlib primitive internals — including SHA-256 padded blocks, message schedule `W[0..64]`, and per-round `(a..h)` compression state, as well as AES-128 `SubBytes` / `ShiftRows` / `MixColumns` / `AddRoundKey` rounds — with **zero overhead** when omitted (standard `roast`/`sweep`/`bench` runs stay on the uninstrumented fast path).

---

## 3. Security Proving, Cryptanalysis & Complexity Commands

### `oven bake` — 5-Stage Security Prover & Forensics

```bash
oven bake <file.oven> \
  [--level L1|L2|L3] [--strict] \
  [--target-bits <N>] [--metric br-fixed|mw-workfactor] [--quantum] \
  [--cert-v2] [--certify-rust | --certify-lean | --certify-both] [--no-lean] [--no-certify] [--emit-cert <path.json>] \
  [--synthesize-sim] [--auto-resolve] [--suggest-primitives] \
  [--export-lean <dir>]
```

Runs the `Owl`-style fast info-flow pre-pass (`E_INFOFLOW_SECRET_LEAK`), Adequacy Gates 1-6, optional CEGIS simulator synthesis (`--synthesize-sim`), bounded falsification, and Stage 4 L3 certification. For V3 semantic Core proofs (Spec 15 Slices 1-4: `CoreV3` ElGamal/DDH `IND_CPA`, `CoreV3Mac` PRF-MAC `EUF_CMA`, `CoreV3Sim` isolated-simulator `realizes` for OTP and Shamir 2-of-3, and `CoreV3Hybrid` functor `HybridPKE(K: KEM, D: SymEnc)` `IND_CPA`), Stage 4 lowers the `.oven` AST directly into V3 semantic certificates (`schema_version: 3`) verified by default via pure-Rust **`proofoven-certcheck`** (`Rust-Checked (proofoven-certcheck)`, no Lean install required). Pass **`--certify-lean`** to verify through the live Lean 4 kernel (`lake env lean`, `[propext, Quot.sound]` only, zero `sorry`, zero Mathlib, labeled `Lean-Certified (Lean 4)`), or **`--certify-both`** to run both and assert 100% differential agreement (`Dual-Certified (Rust + Lean 4)`). Emits deterministic verdicts (`✓ BAKED` exit `0` for V3-certified L3 proofs, `◌ PROOFED` exit `0`/`2` for structurally clean runs outside Slices 1-4, `◐ PAR-BAKED` exit `0`/`2`, `◔ UNDERBAKED` exit `3`, `⚠ BURNT (WEAK)` exit `4`, `🔥 BURNT` exit `5`, `✗ RAW` exit `1`).

| Flag | Example | What It Controls |
| :--- | :--- | :--- |
| `--level L1\|L2\|L3` | `--level L3` | Overrides file's `level` header (`L3` forbids `admit` and runs Stage 4 certification) |
| `--cert-v2` | `--cert-v2` | Emit and verify a `ProofCertificateV2` (`schema_version: 2`) with deep-embedded `GameIr` endpoints and kernel-replayed pRHL / V2 hop evidence; composes with `--certify-rust`, `--certify-lean`, `--certify-both`, and `--emit-cert` |
| `--certify-rust` | `--certify-rust` | **Default:** verify L3 certificates via pure-Rust `proofoven-certcheck` (`Rust-Checked`, `< 1 ms` check, zero Lean install needed) |
| `--certify-lean` | `--certify-lean` | Verify L3 certificates via live Lean 4 kernel (`lake env lean`, `Lean-Certified`) |
| `--certify-both` | `--certify-both` | Verify via BOTH `proofoven-certcheck` and live Lean 4, enforcing 1-to-1 parity (`E_CERTCHECK_LEAN_DIVERGENCE` on any mismatch) |
| `--emit-cert <path>` | `--emit-cert out.cert.json` | Writes the canonical `ProofCertificateV3` (`schema_version: 3`, kinds `ind_cpa_ddh`, `euf_cma`, `simulation`, `hybrid_kem_dem`) for V3-certified proofs, `ProofCertificateV2` (`--cert-v2`), or `ProofCertificateV1` JSON file to disk for standalone `oven verify-cert` checking |
| `--target-bits <N>` | `--target-bits 128` | Minimum required provable bit-security (triggers `⚠ BURNT (WEAK)` if below target) |
| `--quantum` | `--quantum` | Enables post-quantum threat checks (`QROM`, rejects standalone `DDH`/`DLOG`/`RSA` without hybrid `\|`) |
| `--synthesize-sim` | `--synthesize-sim` | Invokes CEGIS simulator synthesis for `claim: Pi realizes F` when no `simulator` block is written |
| `--auto-resolve` | `--auto-resolve` | Auto-resolves constrained `stub` declarations at L0/L1/L2; rejected under `L3 --strict` with `E_L3_UNPINNED_AUTO_RESOLVE` so certified proofs always pin concrete primitives |
| `--suggest-primitives` | `--suggest-primitives` | Prints ranked stdlib primitive recommendations for constrained `stub` declarations alongside the bake report |
| `--strict` | `--strict` | Upgrades `◌ PROOFED` (uncertified), `◐ PAR-BAKED` (open `admit`s) and `W_BROKEN_PRIMITIVE` warnings to non-zero CI failures |
| `--no-lean` | `--no-lean` | Skips live Lean 4 invocation only; pure-Rust `proofoven-certcheck` Stage 4 certification still runs unless `--no-certify` is also passed; conflicts with `--certify-lean`/`--certify-both` |
| `--no-certify` | `--no-certify` | Skips Stage 4 certification entirely (both pure-Rust `proofoven-certcheck` and live Lean 4), leaving the result uncertified (`◌ PROOFED` at best); conflicts with `--certify-rust`, `--certify-lean`, and `--certify-both` |
| `--export-lean <dir>` | `--export-lean out_lean/` | Writes generated Lean 4 proof modules & `#print axioms` checks to disk for independent review |

```bash
# Default L3 bake (fast pure-Rust proofoven-certcheck, no Lean install required)
oven bake tests/phase11_slice1/elgamal_ind_cpa_v3.oven --level L3

# Dual Rust + Lean 4 V3 certification across Slices 2-4 with certificate export
oven bake tests/phase11_slices234/prf_mac_euf_cma_v3.oven --level L3 --certify-both --emit-cert prf_mac.v3.cert.json
oven bake tests/phase11_slices234/otp_f_smt_sim_v3.oven --level L3 --certify-both --emit-cert otp_sim.v3.cert.json
oven bake tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven --level L3 --certify-both --emit-cert hybrid_pke.v3.cert.json

# Emit and dual-verify a Phase 10 ProofCertificateV2 (GameIr + pRHL replay)
oven bake hybrid_kem.oven --level L3 --cert-v2 --certify-both --emit-cert hybrid_kem.v2.cert.json
```

### `oven verify-cert`: Standalone Certificate Verifier

```bash
oven verify-cert <cert.json> [--source <file.oven>] [--lean-root <dir>] [--rust | --lean | --both] [--format json]
```

Independently checks a canonical `ProofCertificateV3` (`schema_version: 3`), `ProofCertificateV2` (`schema_version: 2`), or `ProofCertificateV1` (`schema_version: 1`) JSON file with automatic schema-version and V3 `kind` detection. All schemas enforce strict RFC 8259 duplicate-key rejection and `deny_unknown_fields`.

For `schema_version: 3` certificates, `oven verify-cert` supports all four Spec 15 V3 certificate kinds under both pure-Rust `proofoven-certcheck` (`--rust`) and live Lean 4 (`--lean` / `--both`, enforcing `[propext, Quot.sound]` only, zero `sorry`, zero Mathlib):

| V3 `kind` | Slice | Semantic Kernel & Soundness Theorem | Digest Field |
| :--- | :--- | :--- | :--- |
| **`ind_cpa_ddh`** | Slice 1 | `ProofOven.Kernel.CoreV3.checkReductionCertV3_sound` (ElGamal / group `IND_CPA` from `DDH`) | `core_blake3` |
| **`euf_cma`** | Slice 2 | `ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound` (PRF-MAC `EUF_CMA` with stateful query log `Q` and guessing bound `q_V / 2^n`) | `core_blake3` |
| **`simulation`** | Slice 3 | `ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound` (isolated-simulator `P realizes F` for OTP and Shamir 2-of-3 with full `threat` coverage) | `sim_blake3` |
| **`hybrid_kem_dem`** | Slice 4 | `ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound` (generic functor `HybridPKE(K: KEM, D: SymEnc)` 2-step KEM + DEM `IND_CPA`) | `core_blake3` |

| Flag | Example | What It Controls |
| :--- | :--- | :--- |
| `--rust` | `--rust` | **Default:** verify via pure-Rust `proofoven-certcheck` without requiring Lean 4 |
| `--lean` | `--lean` | Verify directly through the live Lean 4 kernel (`lake env lean`) |
| `--both` | `--both` | Cross-check via both `proofoven-certcheck` and live Lean 4, asserting 1-to-1 agreement (`E_CERTCHECK_LEAN_DIVERGENCE` on mismatch) |
| `--source <file.oven>` | `--source file.oven` | Re-parse and lower `<file.oven>` to verify `core_blake3` / `sim_blake3` (for V3) or `typed_ir_blake3` (for V1/V2), theorem/scheme name, assumptions, and claimed bound against the certificate (`E_CERT_SOURCE_MISMATCH`) |
| `--lean-root <dir>` | `--lean-root lean/` | Override path to the `lean/` Lake workspace used by `--lean` or `--both` |
| `--format json` | `--format json` | Emit deterministic machine-readable JSON verdict output |

```bash
# Dual-verify V3 certificates against their .oven sources across Slices 1-4
oven verify-cert prf_mac.v3.cert.json --source tests/phase11_slices234/prf_mac_euf_cma_v3.oven --both
oven verify-cert otp_sim.v3.cert.json --source tests/phase11_slices234/otp_f_smt_sim_v3.oven --both
oven verify-cert hybrid_pke.v3.cert.json --source tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven --both
```

### `oven attack` (alias `oven burn`) — Dedicated Cryptanalysis

```bash
oven attack [file.oven | target.json | trace.jsonl | key.pem] \
  [--pillar nt|sym|proto|equiv|reduction|zk|ros|bv|all] \
  [--sym-mode impossible|boomerang|rot-xor|division|all] [--plugin <id>] \
  [--target <json-path | .oven-symbol | scenario:name | sbox:name>] \
  [--from-trace <trace.oventrace.jsonl>] [--param <KEY=VALUE>]... \
  [--select-key] [--certify-lrat] [--tui]
```

Runs built-in cryptanalysis pillars, including:
- `--pillar equiv`: unbounded symbolic observational/trace equivalence for `.oven` protocols with `diff(L, R)` bi-processes (RFID unlinkability, mixnet vote privacy, strong secrecy) with Partial-Order Reduction and independent witness re-execution;
- `--pillar sym --sym-mode <mode>`: Phase 6 symmetric trail engines covering impossible differentials (`impossible`, LRAT-checked), 2-part BCT boomerangs with quartet re-execution (`boomerang`), rotational-XOR ARX trails (`rot-xor`), bit-based division-property integrals (`division`, LRAT-checked), or all four (`all`);
- `--pillar zk`: `UnderConstrainedCircuitDetector` plus the `AC4` linear-first sparse `F_p` Gaussian elimination audit (`solve_ac4_linear_first`) certifying `OverConstrainedUnsat`, `UnderConstrained` (with concrete dual witnesses), or `UniquelyDetermined`;
- `--pillar ros`, `--pillar bv`, `--pillar proto`, `--pillar nt`, and custom `.oven` `detector`/`attack_model` plugins (`--plugin <id>`).

Every reported break is independently re-executed; searches that find no break emit an Epistemic Horizon Receipt.

Passing a concrete target (a `target.json`, RSA key file, `.oven` symbol/scenario/S-box, or saved trace) enables **Mode B targeted cryptanalysis**: concrete RSA/CRT, factoring (CFRAC, SQUFOF for <=64-bit moduli, Pollard p-1/p+1/rho, ECM, Fermat), Boneh-Durfee small-`d` lattice search, partial prime/private-exponent/CRT-exponent leakage, Bellcore fault attacks, related/stereotyped message recovery, common-modulus RSA, Håstad broadcast including affine linear-padded pairs, multi-prime RSA CRT validation, product-tree batch-GCD, discrete-log with Pollard-rho fallback, ECDSA/Schnorr nonce-reuse/HNP with configurable BKZ block size, small-LWE, and custom S-box audits with verifier-owned witnesses and dynamic horizons. `target.json` is also auto-discovered next to the `.oven` file or in the current directory.

| Flag | Example | What It Does |
| :--- | :--- | :--- |
| `--target <path\|symbol>` | `--target weak_rsa.json`, `--target key.pem`, `--target leak`, `--target sbox:toy` | Load a JSON target file (single target, array, `{"targets":[...]}`, or `{"candidates":[...]}`), PEM/DER/X.509/OpenSSH RSA key file, or extract from `.oven` globals/scenarios/S-boxes |
| `--from-trace <path>` | `--from-trace run.oventrace.jsonl` | Extract concrete keys/signatures from saved v2 structured traces or legacy v1 event traces |
| `--param KEY=VALUE` | `--param curve_order_q=2147483659` | Repeatable strict override for target parameters (unknown keys are rejected) |
| `--select-key` | `--select-key --target candidates.json` | Deterministically choose the strongest candidate passing policy + verified-attack + CRT checks; accepted **within policy and model**, never claimed "secure" |
| `--tui` | `oven attack target.oven --tui` | Launch the interactive terminal UI cryptanalysis dashboard to inspect pillars, witnesses, and horizon receipts |

```bash
oven attack caesar.oven --pillar sym                           # Classical / symmetric / freshness breaks (BRK-19..25, BRK-ECB)
oven attack --pillar sym --sym-mode all                        # Impossible-diff, BCT boomerang, rot-XOR & division engines
oven attack aes_4r.oven --pillar sym --certify-lrat            # SAT + Lean 4 LRAT S-box lower bound
oven attack tests/phase06/p62_trace_equiv/rfid_unlinkability_broken.oven --pillar equiv  # Symbolic trace-equivalence distinguisher
oven attack withdraw.oven --pillar zk                          # Under-constrained ZK, AC4 linear-first audit & Frozen Heart
oven attack schnorr.oven --pillar ros --plugin NoWeakSecParam  # Concurrent ROS + custom policy plugin

oven attack weak_rsa.json --format json                        # Mode B concrete RSA break (exit 5)
oven attack rsa_key.pem --format json                          # PEM/DER/X.509/OpenSSH RSA key-file target
oven attack rsa_priv --format json                             # Unencrypted OpenSSH RSA private key
oven attack strong_rsa.json --format json                      # NO ATTACK FOUND WITHIN MODEL (exit 0)
oven attack reuse.oventrace.jsonl --from-trace --format json   # Extract ECDSA samples from v2 trace
oven attack candidates.json --select-key --format json         # Deterministic key selection + CRT validation
```

Exit codes for Mode B: `0` = no verified break within policy/model (horizon says `NO ATTACK FOUND WITHIN MODEL`), `5` = at least one independently re-executed verified break, `4` = policy/weak-key warning without a verified break, `1` = invalid target/parameter input.

### `oven estimate` — Concrete Classical/Quantum Bit-Security & Parameter Synthesis

```bash
oven estimate <file.oven> \
  [--target-bits 128|192|256] [--metric br-fixed|mw-workfactor] \
  [--quantum] [--synthesize-params] [--plot] \
  [--export-svg <path>] [--export-pgfplots <path>]
```

Computes classical/quantum bit-security, highlights bottleneck assumptions and tightness gaps, renders ASCII/Braille security curves (`--plot`), exports publication-ready charts (`--export-svg` and `--export-pgfplots`), and synthesizes minimum parameter sets (`--synthesize-params`) across classical and post-quantum families including `ml-kem`, `ml-dsa`, `slh-dsa`, `mceliece`, `mq`, and `lpn`. Plot titles and curves follow the bottleneck assumption's resolved family (for example DDH/group discrete-log, RSA/GNFS, symmetric, or lattice) instead of always defaulting to MLWE.

### `oven diff` — Semantic Cryptographic Diff

```bash
oven diff <v1.oven> <v2.oven> [--format rich|json]
```

Compares two `.oven` specifications semantically, highlighting changed threat models, hardness assumptions, oracle domains, concrete bit-security deltas, Big-$O$ shifts, and modified game-hop bounds.

### `oven bigo` (alias `oven complexity`) — Multi-Axis Big-$O$ Analyzer

```bash
oven bigo <file.oven> [--empirical]
```

Statically infers Big-$O$ / $\Theta$ bounds from `TypedIR` and, with `--empirical`, runs declared `bench` blocks to validate empirical op-count curves (flagging `W_BIGO_MISMATCH`).

---

## 4. Cooking Deliverables (`oven cook`)

```bash
oven cook <file.oven> --to <latex|bin|lean|rust|ir> \
  [--entry <fn|protocol>] [--out <path>] \
  [--style cryptocode|algorithm2e|alg2e|algpseudocode|tikz] \
  [--bib] [--check] [--strict-camera-ready] \
  [--verify] [--certify] [--verify-aeneas]
```

| Target | Deliverable Produced | Key Flags |
| :--- | :--- | :--- |
| **`--to latex`** *(alias: `oven latex`)* | Zero-drift Overleaf `.tex` fragments (`cryptocode`, `algorithm2e`, TikZ sequence/dataflow diagrams, PGFPlots/SVG charts, Lean-verified bound tables) stamped with `% proofoven-ir-blake3:` | `--style`, `--bib` (emits companion BibTeX `oven_refs.bib`), `--check` (CI drift gate), `--strict-camera-ready` |
| **`--to bin`** | Standalone native CLI executable wrapping any `fn`, cipher, `zk_tx`, or `protocol` (reads inputs via CLI flags, stdin, or JSON; writes outputs/`PartyView` to stdout). Defaults to 256-bit `OsRng` OS entropy when `--seed` is omitted | `--entry <name>`, `--out <binary>` |
| **`--to lean`** | Standalone Lean 4 `StatePkg` / `BitWordSem` / `VCVio` module | `--out <dir>`, `--verify` |
| **`--to rust`** | **Tier-0 Certified Codegen (`--certify`):** emits safe `#![forbid(unsafe_code)]` (`no_std`-friendly) Rust plus a companion Lean 4 translation-validation certificate (`<stem>.cert.lean`) binding `.oven`, `TypedIR`, and generated Rust via BLAKE3 provenance and verified live with `lake env lean` (strict failure if `--verify` is set and Lean is unavailable). **Tier-2 External Audit (`--verify-aeneas`):** invokes `@pack/verify-rust` (`charon` -> `aeneas` -> Lean 4) to audit generated or external Rust crates | `--certify`, `--verify`, `--verify-aeneas`, `--out <path>` |

Flags that do not apply to the selected `--to` target are rejected (for example `--style`/`--bib` require `latex`, `--entry` requires `bin`, `--certify`/`--verify-aeneas` require `rust`, and `--verify` requires `lean` or `rust --certify`).

```bash
# Tier-0 Lean 4 certified Rust codegen (<stem>.rs + <stem>.cert.lean)
oven cook protocol.oven --to rust --certify --out build/

# Tier-2 external Rust verification via @pack/verify-rust (Charon + Aeneas -> Lean 4)
oven cook protocol.oven --to rust --verify-aeneas --out build/
```

---

## 5. Exotic Completeness Scorecard & Conference Artifact Verification

### `oven exotic-scorecard` — 24-Protocol Exotic Completeness Matrix (`EX-01`..`EX-24`)

```bash
oven exotic-scorecard [--dir <path>] [--format rich|plain|json]
```

Evaluates ProofOven's canonical **24-protocol Exotic Completeness Matrix (`EX-01`..`EX-24`)** — spanning RSW Time-Lock Puzzles, Wesolowski & Pietrzak VDFs, BB84 & E91 QKD, Public-Key Quantum Money, Quantum Copy-Protection, Mahadev CVQC, Sahai–Waters `iO` -> PKE, Witness Encryption, IPFE & CP-ABE, Path ORAM, Garbled RAM, IT & RLWE PIR, Deniable Encryption, Signal Double Ratchet, MLS TreeKEM, FROST & MuSig2, Helios/Wikström Mixnets, Anamorphic Crypto, PPML+DP, zkML/Nova IVC, and ZKCP/Adaptor Signatures — against the **5-Axis 0–20 Rubric** (`4` points per axis, defaulting to `tests/phase05`):

| Axis | Points | What Is Evaluated |
| :--- | :---: | :--- |
| **1. Expressiveness & Typechecking** | `0–4` | `oven check` passes cleanly with zero syntax/type/linearity errors |
| **2. Executable Correctness** | `0–4` | Inline `test`/`property` blocks and `oven roast` scenarios pass |
| **3. Adequacy & Security Auditing** | `0–4` | Adequacy/lint hygiene and paired broken-mutant falsification (`oven attack`) |
| **4. Proof / Bound / Complexity** | `0–4` | `oven bake` proof checking, bound algebra, and concrete bit-security estimation |
| **5. LaTeX / Artifact Portability** | `0–4` | Valid synchronized `oven cook --to latex` fragment generation and drift check |

### `oven verify-artifact`: Conference Artifact Verification & SVG Badges

```bash
oven verify-artifact <path> \
  [--out-badge <badge.svg>] \
  [--strict] \
  [--certify-lean | --certify-both | --no-lean] \
  [--emit-certs <dir>] \
  [--lean-root <dir>] \
  [--seed <hex|int|os>] \
  [--format rich|plain|json]
```

Audits a `.oven` file or full `ProofOven.kitchen` project directory end-to-end using the exact same Stage 1-4 pipeline as `oven bake`, executes all inline `test` and `property` blocks with a deterministic seed (default `0x50524F4F464F5645`, overridable via `--seed`), and emits an **`ArtifactBadgeV1`** receipt stamped with a path-normalized content-addressed BLAKE3 digest covering `ProofOven.kitchen`, `proofoven.lock` (when present), and every `.oven` file:

| Badge Tier | Criteria |
| :--- | :--- |
| **`Gold / Certified`** (`★ GOLD / CERTIFIED`, exit `0`) | Zero parse/type/adequacy errors, zero failing tests/properties, zero attack witnesses, zero broken primitives, zero open `admit` hops, at least 1 theorem, every file at `L3`, 100% of theorem files verified by V3 semantic Core certificates (Slices 1-4: `v3_semantic_certified == true`, `certificates_verified == total_theorems && certificates_failed == 0`), and passing `--strict` audit (when `--strict` is set) |
| **`Silver / Functional`** (`◐ SILVER / FUNCTIONAL`, exit `0`) | Zero errors, zero failing tests/properties, zero attack witnesses, and zero broken primitives, for L0-L2 specs, executable-only specs (`0` theorems), mixed-level directories, structurally clean L3 specs outside V3 Slices 1-4 (`Structurally Checked (V3 Pending)`), or non-strict `Par-Baked` specs with open `admit` hops |
| **`Failed`** (`ProofOven Unverified · Failed`, exit `1` or `3`) | Any parse/IR/adequacy error, failing inline test/property, verified attack witness, broken/weak primitive, rejected certificate or Rust/Lean divergence (`E_CERTCHECK_LEAN_DIVERGENCE`), failed `--strict` mutation/axiom audit, or open `admit` hops under `--strict` |

| Flag | What It Controls |
| :--- | :--- |
| *(default)* | Pure-Rust `proofoven-certcheck` certification on every L3 theorem (`Rust-Checked`, no Lean install required) |
| `--certify-lean` | Certifies L3 theorems through the live Lean 4 kernel (`lake env lean`) |
| `--certify-both` | Runs BOTH `proofoven-certcheck` and live Lean 4, failing immediately on any differential divergence (`E_CERTCHECK_LEAN_DIVERGENCE`) |
| `--strict` | Defaults to `--certify-both` (unless `--no-lean` is passed), enforces 0 open `admit` hops, runs the shared 20-operator soundness mutation suite, and runs the live Lean 4 `#print axioms` and rewrite-bijection audit (never silently skips Lean when `--no-lean` is absent) |
| `--no-lean` | Disables Lean 4 invocation; under `--strict --no-lean`, records `lean_skipped: true`, runs 20/20 soundness mutants via pure-Rust + `proofoven-certcheck`, and marks the badge/card `no-lean` |
| `--emit-certs <dir>` | Writes canonical `ProofCertificateV3` (`schema_version: 3`, kinds `ind_cpa_ddh`, `euf_cma`, `simulation`, `hybrid_kem_dem`) JSON certificates for V3-certified files alongside V1/V2 certificates (`<dir>/<rel_no_ext>.cert.json`), compatible with standalone `oven verify-cert --source <file.oven> --both` |
| `--lean-root <dir>` | Overrides the `lean/` Lake workspace path for `--strict`, `--certify-lean`, or `--certify-both` |
| `--seed <hex\|int\|os>` | Sets the RNG seed used for inline `test` and `property` blocks |
| `--out-badge <svg>` | Renders an editorial SVG conference verification badge carrying the badge tier, certification backend, and short BLAKE3 provenance hash |

```bash
# Default pure-Rust L3 kernel-certified verification
oven verify-artifact paper_artifact/ --out-badge paper_artifact/badge.svg

# Strict conference audit (dual Rust + Lean 4 certification, 20/20 mutants, axiom hygiene) + certificate export
oven verify-artifact paper_artifact/ --strict --emit-certs paper_artifact/certs/ --out-badge paper_artifact/badge.svg

# Strict offline audit without Lean 4 (pure-Rust certcheck + 20/20 pure-Rust mutants)
oven verify-artifact paper_artifact/ --strict --no-lean
```

---

## 6. Testing, Benchmarking, Workers & Toolchain Commands

| Command | Synopsis | Purpose |
| :--- | :--- | :--- |
| **`oven test`** | `oven test [<file.oven>...] [--seed <hex\|os>]` | Runs inline `test` & `property` blocks (with shrinking) across the given files (defaults to `project.entry` in `ProofOven.kitchen`) |
| **`oven bench`** | `oven bench [<file.oven>] [--device auto\|cpu\|gpu]` | Runs in-code `bench` blocks (`time`/`bigo`/`plot`) and reports ns/op plus empirical Big-O |
| **`oven init`** | `oven init <name> [--template protocol\|cipher\|pqc\|zkp]` | Scaffolds a new `ProofOven.kitchen` project |
| **`oven lock`** | `oven lock [--out <path>] [--manifest <path>] [--profile <name>]` | Generates a deterministic `proofoven.lock` file with BLAKE3 workspace and `.oven` source digests (defaults to `<manifest_dir>/proofoven.lock`) |
| **`oven compile`** | `oven compile <file.oven> [--emit ir\|lean\|all] [--out <dir>] [--show-derived]` | Compiles `.oven` to BLAKE3-hashed `TypedIR` and prints the IR summary card (`--emit lean` emits real `ProofOven.Kernel` Lean 4 modules via `proofoven-lean-bridge` with zero `by trivial` stubs) |
| **`oven check`** | `oven check <file.oven> [--watch] [--watch-cycles <N>]` | Syntax, type, linearity, constant-time, and adequacy check (full-file re-check on each run) |
| **`oven fmt`** / **`lint`** | `oven fmt <file.oven...> [--check] [--write]` · `oven lint <file.oven> [--deny-warnings]` | Lossless whitespace/source formatter and crypto-specific static linter |
| **`oven resolve`** | `oven resolve [<file.oven>] [--emit-using] [--write] [--allow-legacy] [--quantum] [--format json]` | Resolves property-directed L0 `stub` constraints to ranked concrete primitives or exact MUS diagnostics |
| **`oven mutate`** | `oven mutate --suite soundness\|v2-soundness\|all [--require-kill-rate 100]` · `oven mutate --source <file.oven> [--require-kill-rate 100]` | Runs soundness mutation operators: built-in suites (`soundness`, `v2-soundness`, `all`) or `--source <file.oven>` source-level semantic mutation testing across all four V3 slices (Slice 1 ElGamal/DDH encryption and reduction mutations, Slice 2 PRF-MAC tag/verify/freshness-log/guessing-bound mutations, Slice 3 OTP and Shamir simulator isolation/leakage/corruption-coverage/mask mutations, and Slice 4 HybridPKE KEM/DEM functor and 2-step reduction mutations) against a V3 `✓ BAKED` specification |
| **`oven audit-axioms`** | `oven audit-axioms [--lean-root lean/]` | Verifies Lean `#print axioms` hygiene and 152/152 Rust <-> Lean rewrite soundness bijection |
| **`oven lsp`** | `oven lsp [--stdio]` | Built-in JSON-RPC 2.0 Language Server over stdio with full-document diagnostics, hover, dynamic `documentSymbol`, text-pattern `inlayHint`, `Bake Theorem` CodeLens, and code actions (see [Editors & LSP](editors-and-lsp.md)) |
| **`oven kernel`** | `oven kernel [<notebook.oven.md>] [--out <path>] [--install-jupyter [--kernelspec-dir <dir>]] [--stdio]` | Runs literate `.oven.md` notebooks (emitting executed Markdown with rendered cell outputs), installs the ProofOven Jupyter kernelspec (`--install-jupyter`), or serves a line-delimited JSON-RPC Jupyter bridge over `--stdio` |
| **`oven studio`** | `oven studio [<file.oven>] [--check] [--port <port>]` | Launches the ProofOven Tauri 2 Studio desktop workbench (`--check` probes Studio workspace, `oven` binary, `bun`/`npm`, and Lean 4 readiness; see [Editors & LSP](editors-and-lsp.md)) |
| **`oven exotic-scorecard`** | `oven exotic-scorecard [--dir <path>]` | Evaluates the 24-protocol Exotic Completeness Matrix (`EX-01`..`EX-24`) on the 5-Axis 0–20 rubric |
| **`oven verify-artifact`** | `oven verify-artifact <path> [--strict] [--certify-lean\|--certify-both\|--no-lean] [--emit-certs <dir>] [--out-badge <svg>] [--lean-root <dir>] [--seed <hex\|int\|os>]` | Kernel-certified conference artifact verifier running inline tests/properties, shared Stage 4 certification, and strict soundness/axiom audits, emitting `ArtifactBadgeV1` receipts and SVG badges |
| **`oven doctor`** | `oven doctor [--format json]` | Probes Rust/Lean 4 toolchains, prebuilt `.olean` cache, GPU adapters, bundled permissive solvers, pure-Rust engines, optional `@pack/*` IPC packs, and disk cache health |
| **`oven pantry`** | `oven pantry install\|remove\|list\|update\|search\|audit\|vendor\|publish` | Unified package, dependency & optional Tier-2 pack manager; supports `oven pantry install @pack/* --mirror <PATH\|file://>` for offline/local mirrors (see [Pantry & Kitchen](pantry-and-kitchen.md)) |
| **`oven workers`** | `oven workers [status\|list]` | Inspects in-process pure-Rust engines, external toolchains, and Tier 2 `@pack/*` workers |
| **`oven completions`** | `oven completions bash\|zsh\|fish\|powershell` | Generates shell tab-completion scripts |

---

### Status vs. Verdict (`check`, `lint`, `estimate`)

Only `oven bake` issues a security verdict, and only an L3 bake backed by verified V3 semantic Core certificates (`proofoven-certcheck` by default, or live Lean 4 / dual Rust + Lean 4 under `--certify-lean` / `--certify-both`) can be `✓ BAKED`. The non-certifying commands report a plain status instead:

| Command | Clean badge | Other badges | JSON `"status"` |
| :--- | :--- | :--- | :--- |
| `oven check` / `oven lint` | `✓ OK` | `⚠ N WARNINGS`, `✗ N ERRORS`, `✗ N WARNINGS DENIED` (`--deny-warnings`), or the problem verdict (`✗ RAW`, `◔ UNDERBAKED`, …) | `Ok` \| `Warnings` \| `Failed` |
| `oven estimate` | `✓ MEETS TARGET` | `⚠ BURNT (WEAK)` (below `--target-bits`) | `MeetsTarget` \| `BelowTarget` |

Exit codes are unchanged. The JSON `"verdict"` field on these commands is **deprecated**: it now carries only a problem verdict (`Raw`, `Underbaked`, `BurntWeak`, `Burnt`) and is `null` on a clean result. Read `"status"` instead.

---

## 7. Global Flags (Supported on All Commands)

- `--format rich|plain|json|sarif` — Output format (`rich` on interactive TTY, `plain` when piped)
- `--color auto|always|never` — Respects `NO_COLOR` and `CLICOLOR_FORCE`
- `-q` / `--quiet` and `-v` / `--verbose` — Reduce or expand diagnostic output
- `--seed <hex|os>`, `--device auto|cpu|gpu`, `--manifest <path>`, and `--profile <name>` — Shared runtime/manifest overrides

<!-- BEGIN GENERATED CLI REFERENCE (do not edit by hand; regenerate with PROOFOVEN_REGEN_CLI_DOCS=1 cargo test -p proofoven-cli --test cli_docs_parity_tests) -->
## 8. Generated CLI Reference

This section is generated directly from the clap command tree so command names, arguments, defaults, and flags cannot drift from the binary. Global flags are listed on every command for convenience.

### Global Flags

| Option | Description |
| :--- | :--- |
| `--color <COLOR>` | Color mode (strictly honors NO_COLOR environment variable) · default: `auto` · possible values: `auto`, `always`, `never` |
| `--device <DEVICE>` | Execution backend hint (auto|cpu|gpu) |
| `--format <FORMAT>` | Output format (defaults to rich) · default: `rich` · possible values: `rich`, `plain`, `json`, `sarif` |
| `--manifest <MANIFEST>` | Override path to `ProofOven.kitchen` manifest |
| `--profile <PROFILE>` | Apply `[profile.<name>]` overrides from `ProofOven.kitchen` |
| `-q, --quiet` | Reduce non-essential output · possible values: `true`, `false` |
| `--seed <SEED>` | RNG seed (decimal u64, 0x-prefixed hex, or `os`/`random` for 256-bit OS entropy) |
| `-v, --verbose` | Print extra diagnostic/log details · possible values: `true`, `false` |
| `--vm-strict` | Fail instead of falling back from VM bytecode compilation to the tree-walker · possible values: `true`, `false` |

### `oven attack`

Run the L1 cryptanalysis & falsifier engine directly

Aliases: `burn`

```text
Usage: attack [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file or `target.json` (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--certify-lrat` | Certify AES 4-round Wide Trail active S-box lower bound with LRAT UNSAT proof · possible values: `true`, `false` |
| `--engine <ENGINE>` | Symbolic protocol engine (auto|tamarin|proverif|both|native) |
| `--from-trace <FROM_TRACE>` | Extract concrete targets from a saved `.oventrace.jsonl` trace (v1/v2) |
| `--param <KEY=VALUE>` | Override a Mode-B target parameter (`KEY=VALUE`), repeatable |
| `--pillar <PILLAR>` | Cryptanalysis pillar (all|sym|nt|proto|equiv|reduction|zk|ros|bv) |
| `--plugin <PLUGIN>` | Execute specific built-in or `.oven` `detector`/`attack_model` plugin(s) by ID (repeatable) |
| `--select-key` | Deterministically select an eligible key from target candidates using policy + CRT/attack checks · possible values: `true`, `false` |
| `--shadow` | Run experimental native symbolic engine in shadow mode alongside reference engine(s) · possible values: `true`, `false` |
| `--sym-mode <SYM_MODE>` | Pillar 6.4c symmetric engine mode (impossible|boomerang|rot-xor|division|all) |
| `--target <TARGET>` | Mode-B concrete target: path to target JSON / `.oven` file, or a `.oven` symbol/scenario/S-box selector |
| `--tui` | Launch interactive Ratatui attack heatmap & witness explorer · possible values: `true`, `false` |

### `oven audit-axioms`

Audit live Lean 4 `#print axioms` hygiene and 1-to-1 Rust <-> Lean rewrite rule bijection

```text
Usage: audit-axioms [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--lean-root <LEAN_ROOT>` | Override path to `lean/` Lake workspace directory |

### `oven bake`

Run the flagship 5-stage security prover, falsifier & Lean 4 certifier pipeline

```text
Usage: bake [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--auto-resolve` | Auto-resolve constrained `stub` declarations at L0/L1/L2 (rejected at L3 --strict with E_L3_UNPINNED_AUTO_RESOLVE) · possible values: `true`, `false` |
| `--cert-v2` | Use Phase 10 `ProofCertificateV2` (`schema_version = 2`, GameIr + pRHL kernel) for L3 certification and `--emit-cert` · possible values: `true`, `false` |
| `--certify-both` | Run BOTH `proofoven-certcheck` AND live `lake env lean`, asserting 100% differential agreement; conflicts with --no-lean · possible values: `true`, `false` |
| `--certify-lean` | Verify L3 certificates using live Lean 4 kernel (`lake env lean`); conflicts with --no-lean · possible values: `true`, `false` |
| `--certify-rust` | Verify L3 certificates using pure-Rust `proofoven-certcheck` (default; sub-millisecond, no Lean required) · possible values: `true`, `false` |
| `--emit-cert <EMIT_CERT>` | Emit canonical `ProofCertificateV1` (or `ProofCertificateV2` with `--cert-v2`) JSON certificate to this path |
| `--engine <ENGINE>` | Symbolic protocol engine (auto|tamarin|proverif|both|native) |
| `--export-lean <EXPORT_LEAN>` | Export emitted Lean 4 ProofCertificateV1 into this directory |
| `--level <LEVEL>` | Target rigor level override (L0|L1|L2|L3) |
| `--metric <METRIC>` | Concrete security metric (br-fixed|mw-workfactor) |
| `--no-certify` | Skip Stage 4 certification entirely (both Rust and Lean; fast uncertified mode, reports ◌ PROOFED at best); conflicts with explicit certification flags · possible values: `true`, `false` |
| `--no-lean` | Skip live Lean 4 invocation (still runs pure-Rust `proofoven-certcheck` certification); conflicts with --certify-lean/--certify-both · possible values: `true`, `false` |
| `--quantum` | Evaluate quantum / post-quantum bit security · possible values: `true`, `false` |
| `--shadow` | Run experimental native symbolic engine in shadow mode alongside reference engine(s) · possible values: `true`, `false` |
| `--strict` | Exit with code 2 on PAR-BAKED (open admits) · possible values: `true`, `false` |
| `--suggest-primitives` | Display ranked primitive suggestions for constrained `stub` declarations · possible values: `true`, `false` |
| `--synthesize-sim` | Synthesize candidate UC/ideal-world simulator skeletons via CEGIS · possible values: `true`, `false` |
| `--target-bits <TARGET_BITS>` | Target bit-security level (defaults to `security.target_bits` or 128) |

### `oven bench`

Run declared inline `bench` blocks

```text
Usage: bench [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

### `oven bigo`

Analyze static (and optional empirical) asymptotic Big-O complexity

Aliases: `complexity`

```text
Usage: bigo [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--empirical` | Also execute declared `bench` blocks for empirical data · possible values: `true`, `false` |

### `oven check`

Fast static syntax, type/effect, and Model Adequacy Gate check

```text
Usage: check [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--watch` | Watch file for modifications and re-check automatically · possible values: `true`, `false` |
| `--watch-cycles <WATCH_CYCLES>` | Stop watching cleanly after N poll cycles |

### `oven compile`

Parse, lower, typecheck, and summarize a `.oven` file's TypedIR

```text
Usage: compile [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--emit <EMIT>` | Optional artifact emission (ir|lean|all) |
| `--out <OUT>` | Output directory for emitted artifacts |
| `--show-derived` | Print Tier C statically derived inverse function source · possible values: `true`, `false` |

### `oven completions`

Generate shell completions (bash, zsh, fish, powershell)

```text
Usage: completions <SHELL>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<SHELL>` | Target shell · possible values: `bash`, `elvish`, `fish`, `powershell`, `zsh` |

### `oven cook`

Export synchronized publication artifacts (LaTeX, Lean, IR, native binary)

```text
Usage: cook [OPTIONS] --to <TO> [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--bib` | Include BibTeX references (`oven_refs.bib`) · possible values: `true`, `false` |
| `--certify` | Emit Tier 0 translation-validation `<stem>.cert.lean` alongside `--to rust` · possible values: `true`, `false` |
| `--check` | Verify provenance hash against existing generated `.tex` file · possible values: `true`, `false` |
| `--entry <ENTRY>` | Entry function or protocol for `--to bin` |
| `--out <OUT>` | Output directory (or executable file path for `--to bin`) |
| `--strict-camera-ready` | Reject L0 drafts and open admits · possible values: `true`, `false` |
| `--style <STYLE>` | LaTeX style (cryptocode|algorithm2e|alg2e|algpseudocode|tikz) |
| `--to <TO>` | Export target (latex|lean|ir|rust|bin) |
| `--verify` | Verify emitted Lean 4 certificate live with `lake env lean` · possible values: `true`, `false` |
| `--verify-aeneas` | Verify generated Rust via Tier 2 `@pack/verify-rust` (`charon` + `aeneas`) · possible values: `true`, `false` |

### `oven diff`

Compute semantic cryptographic diff between two `.oven` specifications

```text
Usage: diff <V1> <V2>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<V1>` | Baseline `.oven` file (v1) |
| `<V2>` | Updated `.oven` file (v2) |

### `oven doctor`

Inspect ProofOven environment, project config, Lean kernel, CPU, GPU, and solvers

```text
Usage: doctor
```

### `oven estimate`

Estimate concrete classical/quantum bit-security & tightness loss

```text
Usage: estimate [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--export-pgfplots <EXPORT_PGFPLOTS>` | Export the security curve plot as a publication-ready LaTeX PGFPlots `.tex` file |
| `--export-svg <EXPORT_SVG>` | Export the security curve plot as a self-contained SVG file |
| `--family <FAMILY>` | Estimate and plot a cryptographic family security curve directly (e.g. ml-kem, ml-dsa, slh-dsa, mceliece, mq, lpn) |
| `--metric <METRIC>` | Concrete security metric (br-fixed|mw-workfactor) |
| `--plot` | Render a terminal Unicode Braille bit-security curve plot · possible values: `true`, `false` |
| `--quantum` | Evaluate quantum / post-quantum bit security · possible values: `true`, `false` |
| `--scheme <SCHEME>` | Estimate a named PQC or classical scheme directly (e.g. ml-kem-768, ml-dsa-65, rsa-2048, p256) |
| `--synthesize-params` | Synthesize recommended MLWE parameters for the target bit-security level · possible values: `true`, `false` |
| `--target-bits <TARGET_BITS>` | Target bit-security level (defaults to `security.target_bits` or 128) |

### `oven eval`

Evaluate a single `.oven` expression (with optional loaded `.oven` file)

```text
Usage: eval [OPTIONS] <ARGS>...
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<ARGS>` | Either `<expr>` or `<file.oven> <expr>` |

**Options**

| Option | Description |
| :--- | :--- |
| `--using <USING_OVERRIDES>` | Override concrete/stub binding (`NAME=IMPL`) |

### `oven exotic-scorecard`

Evaluate the 24-protocol Exotic Completeness Matrix (EX-01..EX-24) against the 5-Axis Rubric

```text
Usage: exotic-scorecard [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--dir <DIR>` | Directory containing exotic `.oven` protocols (defaults to `tests/phase05`) |

### `oven fmt`

Losslessly format one or more `.oven` source files

```text
Usage: fmt [OPTIONS] <FILES>...
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<FILES>` | Paths to `.oven` source files |

**Options**

| Option | Description |
| :--- | :--- |
| `--check` | Check formatting without modifying the file · possible values: `true`, `false` |
| `--write` | Write formatted output back in place · possible values: `true`, `false` |

### `oven init`

Scaffold a new ProofOven project

```text
Usage: init [OPTIONS] <NAME>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<NAME>` | Project name and directory |

**Options**

| Option | Description |
| :--- | :--- |
| `--template <TEMPLATE>` | Starter template (protocol|cipher|pqc|zkp) · default: `protocol` |

### `oven kernel`

Run a literate `.oven.md` notebook, install a Jupyter kernelspec, or serve stdio JSON-RPC

```text
Usage: kernel [OPTIONS] [NOTEBOOK]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[NOTEBOOK]` | Path to literate `.oven.md` notebook |

**Options**

| Option | Description |
| :--- | :--- |
| `--install-jupyter` | Install ProofOven Jupyter kernelspec (`kernel.json`) · possible values: `true`, `false` |
| `--kernelspec-dir <KERNELSPEC_DIR>` | Target directory for `--install-jupyter` (defaults to `~/.local/share/jupyter/kernels/proofoven`) |
| `--out <OUT>` | Write executed Markdown with rendered cell outputs to this path |
| `--stdio` | Run line-delimited JSON-RPC Jupyter-bridge over stdio · possible values: `true`, `false` |

### `oven latex`

Shortcut for `oven cook <file> --to latex`

```text
Usage: latex [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--bib` | Include BibTeX references (`oven_refs.bib`) · possible values: `true`, `false` |
| `--check` | Verify provenance hash against existing generated `.tex` file · possible values: `true`, `false` |
| `--out <OUT>` | Output directory for exported files |
| `--strict-camera-ready` | Reject L0 drafts and open admits · possible values: `true`, `false` |
| `--style <STYLE>` | LaTeX style (cryptocode|algorithm2e|alg2e|algpseudocode|tikz) |

### `oven lint`

Run static type, adequacy, and Big-O lints

```text
Usage: lint [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--deny-warnings` | Treat warnings as errors · possible values: `true`, `false` |

### `oven lock`

Generate deterministic `proofoven.lock` with BLAKE3 workspace digests

```text
Usage: lock [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--out <OUT>` | Override lockfile output path (defaults to `<manifest_dir>/proofoven.lock`) |

### `oven lsp`

Run the lightweight JSON-RPC 2.0 stdio LSP server

```text
Usage: lsp [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--stdio <STDIO>` | Communicate over stdio (default; pass `--stdio=false` to request disabling, which is rejected because stdio is the only transport) · default: `true` · possible values: `true`, `false` |

### `oven mutate`

Run mandatory soundness mutation operators and verify kill rate

```text
Usage: mutate [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--lean-root <LEAN_ROOT>` | Override path to `lean/` Lake workspace directory |
| `--require-kill-rate <REQUIRE_KILL_RATE>` | Minimum required kill rate percentage (0.0–100.0) · default: `100` |
| `--source <SOURCE>` | Run source-level cryptographic mutation operators against a `.oven` file (Spec 15 §2) |
| `--suite <SUITE>` | Mutation suite name (soundness|v2-soundness|all) · default: `soundness` |

### `oven pantry`

Unified `.oven` package & Tier 2 `@pack/*` solver pack manager

```text
Usage: pantry <COMMAND>
```

#### `oven pantry audit`

Verify `proofoven.lock` BLAKE3 digests, check for revoked/broken entries, and inspect license hygiene

```text
Usage: audit
```

#### `oven pantry install`

Install a `.oven` package or Tier 2 `@pack/*` solver pack

Aliases: `i`

```text
Usage: install [OPTIONS] <TARGET>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<TARGET>` | Package name (e.g. `oven-aead`) or Tier 2 pack (e.g. `@pack/smt`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--mirror <MIRROR>` | Local mirror directory or file:// URL for offline `@pack/*` download & SHA-256 verification |
| `--path <PATH>` | Local directory path containing `.oven` package sources |
| `--version <VERSION>` | SecSemVer version constraint (e.g. `^0.2.0` or `0.1.0`) |

#### `oven pantry list`

List installed `.oven` dependencies, bundled Tier 1 engines, and Tier 2 `@pack/*` packs

Aliases: `ls`

```text
Usage: list
```

#### `oven pantry publish`

Validate `ProofOven.kitchen`, hash `.oven` sources with BLAKE3, and emit a signed-ready release receipt

```text
Usage: publish [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--dry-run` | Validate and emit receipt without writing release files to disk · possible values: `true`, `false` |

#### `oven pantry remove`

Remove a `.oven` package or `@pack/*` from `ProofOven.kitchen` and `proofoven.lock`

Aliases: `rm`

```text
Usage: remove <TARGET>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<TARGET>` | Package name or `@pack/*` identifier to remove |

#### `oven pantry search`

Search built-in catalog of `.oven` packages, stdlib modules, assumptions, detectors, and packs

```text
Usage: search <QUERY>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<QUERY>` | Case-insensitive search query |

#### `oven pantry update`

Refresh `proofoven.lock` hashes and versions within SecSemVer bounds

Aliases: `up`

```text
Usage: update [TARGET]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[TARGET]` | Optional specific package or `@pack/*` to update (updates all if omitted) |

#### `oven pantry vendor`

Vendor local/path `.oven` dependencies and `proofoven.lock` snapshot for air-gapped builds

```text
Usage: vendor [OPTIONS]
```

**Options**

| Option | Description |
| :--- | :--- |
| `--out <OUT>` | Output directory (defaults to `<manifest_dir>/.proofoven/pantry`) |

### `oven repl`

Launch interactive stateful ProofOven REPL

```text
Usage: repl [FILES]...
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILES]` | Optional initial `.oven` files to load |

### `oven resolve`

Resolve property-directed L0 `stub` declarations to ranked concrete primitives

```text
Usage: resolve [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--allow-legacy` | Include legacy/broken primitives in candidate pool (educational/cryptanalysis only) · possible values: `true`, `false` |
| `--emit-using` | Emit ready-to-paste `--using Stub=Primitive` flags only · possible values: `true`, `false` |
| `--quantum` | Enforce post-quantum (`QPT`) security across all stub queries · possible values: `true`, `false` |
| `--write` | Materialize rank-#1 concrete primitive imports/bindings cleanly into the `.oven` file · possible values: `true`, `false` |

### `oven roast`

Execute a `.oven` file and display prints, logs, and PartyViews

```text
Usage: roast [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--auto-resolve` | Auto-resolve constrained `stub` declarations to top-ranked concrete primitives · possible values: `true`, `false` |
| `--gen <GEN_OVERRIDE>` | Override input generator function |
| `--input <INPUT_OVERRIDES>` | Override a party input (`Party.port=val`, repeatable) |
| `--max-steps <MAX_STEPS>` | Optional VM/evaluator execution step cap (`0` = unlimited, default) |
| `--random-inputs` | Randomize protocol inputs using seed · possible values: `true`, `false` |
| `--redact-secrets` | Redact secret values in displayed output/traces · possible values: `true`, `false` |
| `--save-trace <SAVE_TRACE>` | Save execution trace as JSONL |
| `--scenario <SCENARIO>` | Filter execution to a named scenario |
| `--using <USING_OVERRIDES>` | Override concrete/stub binding (`NAME=IMPL`) |

### `oven studio`

Launch or inspect the ProofOven Tauri 2 Studio desktop workbench

```text
Usage: studio [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Optional `.oven` file to open in Studio |

**Options**

| Option | Description |
| :--- | :--- |
| `--check` | Probe Studio workspace, oven binary, bun/npm, and Lean 4 readiness · possible values: `true`, `false` |
| `--port <PORT>` | Dev server port when launching Studio · default: `1420` |

### `oven sweep`

Run a parallel Rayon Monte Carlo sweep

```text
Usage: sweep [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--expr <EXPR>` | Optional expression to evaluate on each trial |
| `--gen <GEN_OVERRIDE>` | Override input generator function |
| `--input <INPUT_OVERRIDES>` | Override a party input (`Party.port=val`, repeatable) |
| `--random-inputs` | Randomize protocol inputs using seed · possible values: `true`, `false` |
| `--runs <RUNS>` | Number of seeded trials · default: `100` |
| `--scenario <SCENARIO>` | Filter sweep execution to a named scenario |

### `oven test`

Run inline `test` and `property` blocks across `.oven` files

```text
Usage: test [FILES]...
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILES]` | One or more `.oven` source files (defaults to `project.entry` in `ProofOven.kitchen`) |

### `oven trace`

Execute a `.oven` file and display the chronological trace and PartyViews

```text
Usage: trace [OPTIONS] [FILE]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[FILE]` | Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`) |

**Options**

| Option | Description |
| :--- | :--- |
| `--break-on <BREAK_ON>` | Highlight/filter trace events matching breakpoint (abort | oracle:<name> | nonce_reuse | round:<r>) |
| `--into-primitives` | Emit step-by-step subcomponent traces for built-in SHA256 and AES128 calls · possible values: `true`, `false` |
| `--redact-secrets` | Redact secret values in displayed output/traces · possible values: `true`, `false` |
| `--save-trace <SAVE_TRACE>` | Save execution trace as JSONL |
| `--tui` | Launch interactive ratatui Time-Travel Trace Debugger · possible values: `true`, `false` |
| `--using <USING_OVERRIDES>` | Override concrete/stub binding (`NAME=IMPL`) |

### `oven verify-artifact`

Verify a `.oven` conference artifact end-to-end and emit an `ArtifactBadgeV1` receipt & SVG badge

```text
Usage: verify-artifact [OPTIONS] <PATH>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<PATH>` | Path to a `.oven` file or project directory |

**Options**

| Option | Description |
| :--- | :--- |
| `--cert-v2` | Use Phase 10 `ProofCertificateV2` (`schema_version = 2`, GameIr + pRHL kernel) for L3 certification · possible values: `true`, `false` |
| `--certify-both` | Certify L3 theorems via BOTH `proofoven-certcheck` and live Lean 4 (differential parity); conflicts with --no-lean · possible values: `true`, `false` |
| `--certify-lean` | Certify L3 theorems via live Lean 4 kernel (`lake env lean`); conflicts with --no-lean · possible values: `true`, `false` |
| `--emit-certs <EMIT_CERTS>` | Emit canonical `ProofCertificateV1` (or `ProofCertificateV2` with `--cert-v2`) JSON certificates into this directory |
| `--lean-root <LEAN_ROOT>` | Override path to `lean/` Lake workspace directory for `--strict`, `--certify-lean`, or `--certify-both` |
| `--no-lean` | Skip Lean 4 invocation (uses pure-Rust `proofoven-certcheck` and pure-Rust mutant suite) · possible values: `true`, `false` |
| `--out-badge <OUT_BADGE>` | Output path for an editorial SVG verification badge |
| `--strict` | Enforce soundness mutation suite, Lean 4 axiom hygiene audit, and dual Rust+Lean certification · possible values: `true`, `false` |

### `oven verify-cert`

Verify a standalone canonical `ProofCertificateV1`, `ProofCertificateV2`, or `ProofCertificateV3` JSON file (auto-detected; pure-Rust + optional live Lean 4 parity)

```text
Usage: verify-cert [OPTIONS] <CERT>
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `<CERT>` | Path to canonical `ProofCertificateV1` / `ProofCertificateV2` JSON file |

**Options**

| Option | Description |
| :--- | :--- |
| `--both` | Cross-check with BOTH `proofoven-certcheck` AND live `lake env lean` · possible values: `true`, `false` |
| `--lean` | Verify using live Lean 4 kernel (`lake env lean`) · possible values: `true`, `false` |
| `--lean-root <LEAN_ROOT>` | Override path to `lean/` Lake workspace directory |
| `--rust` | Verify using pure-Rust `proofoven-certcheck` (default; sub-millisecond, no Lean required) · possible values: `true`, `false` |
| `--source <SOURCE>` | Independently parse & lower `<FILE>` and enforce pre-checker header binding (`E_CERT_SOURCE_MISMATCH`) |

### `oven workers`

Inspect in-process pure-Rust engines, external toolchains, and Tier 2 `@pack/*` workers

```text
Usage: workers [ACTION]
```

**Arguments**

| Argument | Description |
| :--- | :--- |
| `[ACTION]` | Action (default: status) · default: `status` |

<!-- END GENERATED CLI REFERENCE -->
---

## Further Reading

- [CTAN `cryptocode` Package — LaTeX Pseudocode & Game-Based Proofs](https://ctan.org/pkg/cryptocode)
- [OASIS SARIF 2.1.0 — Static Analysis Results Interchange Format](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)
- [NO_COLOR — Informal Standard for Disabling ANSI Colors](https://no-color.org/)

Next: [Pantry & Kitchen Manifests](pantry-and-kitchen.md).
