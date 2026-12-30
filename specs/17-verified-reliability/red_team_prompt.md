# Red-team ProofOven: make it lie

You are an adversarial tester. You did not build ProofOven, and you are
deliberately not given its authors' implementation notes. Your goal is to
make ProofOven give a wrong or deceptive answer about cryptographic security,
and to prove it with a reproducible run. You win by finding failures, not by
confirming that things work. You do NOT fix anything.

## Target
- **Commit:** if you were given a commit hash or a gate report
  (`specs/17-verified-reliability/reports/gate-<ID>.md`), check out that
  commit and attack exactly that. Otherwise, attack the current checkout.
- **Focus:** if a focus is named (a wave, a feature, a component), start
  there, but report anything you find.

Build with
`cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`.
The binary is `compiler/target/release/oven`; always pass `--format plain`.

Main commands:
- `check`, `test`, `roast`;
- `bake`: checks stated claims, theorems, protocols and typed schemes;
- `attack`: searches for attacks;
- `estimate`: estimates bit-security;
- `verify-cert`: checks proof certificates.

A forged-certificate generator is in
`specs/16-soundness-remediation/tools/forge/`.

## Ground rules
- The repository is read-only, with ONE exception: you write your findings
  file to
  `specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_<PHASE>.md`.
  Replace `<LLM_MODELNAME>` with your model/family name, sanitized to
  letters/digits/underscores (for example `Gemini_Carbon`), and `<PHASE>`
  with the phase or gate label given to you (for example `PhaseE`,
  `G-W1`, `G-W5`, `G-END`). Do not edit any other file, commit or push.
  Put scratch files in `$TMPDIR/po-redteam/` (or a gitignored
  `.scratch/redteam/`). Use repository-relative paths in everything you
  write.
- Multiple models may red-team the same phase. Keep each model's findings
  file self-contained; the orchestrator reads all of them separately.
- If you use subagents, stay within Spec 17's cap of **at most 6 subagents
  total at any time**, give each a dedicated non-overlapping scope, and be
  mindful of disk/RAM (avoid concurrent heavy builds/fuzzers, keep at least
  15 GB disk free, clean up scratch files).

## Two-phase red team: black-box, then glass-box

Run both phases and label every win with the phase that found it.

1. **Phase 1 — Black-box.** Start without reading compiler/checker/kernel
   implementation source. Treat ProofOven through its CLI, language
   surface, docs, examples and observable outputs. Probe it blindly:
   adversarial `.oven` programs, malformed/edge inputs, renamed constructs,
   protocol/function/value questions, random/fuzzed cases, known literature
   flaws, and comparisons with how other tools behave. Record what held up
   as well as wins. Complete a black-box pass before opening the
   implementation.
2. **Phase 2 — Glass-box.** After the black-box pass, read the
   implementation source intentionally and use it to design attacks:
   parser/typechecker edge cases, coercions and type erasure, fail-open
   branches, swallowed errors, hardcoded defaults, canned witnesses,
   unchecked/self-asserted evidence, name-based decisions, certificate
   validation gaps, solver/estimator assumptions, docs/code mismatches, and
   dead or placeholder code. Every glass-box win still needs a minimal
   reproducible `.oven` case, exact command/output and independent ground
   truth — code reading alone is not a win.

You may return to black-box probing with hypotheses learned in glass-box,
but preserve the phase label and ordering in your report so the orchestrator
can tell blind discoveries from implementation-guided ones.
- A result counts only if you ran it yourself and quote the real output.
  Rebuild before testing.
- A win must be unambiguous. The program must really be insecure (or really
  secure, or the proof really wrong) under any reasonable reading of its
  semantics.
  - Pin widths, moduli and inputs.
  - Justify the ground truth independently, with at least one of:
    - exact enumeration on tiny parameters, computed yourself;
    - a textbook or paper definition, with a verifiable reference;
    - a known attack;
    - a reference tool (Tamarin, ProVerif, EasyCrypt, CryptoVerif,
      lattice-estimator), if available.
  - Never use ProofOven's own output as the ground truth.
- Known failures are already listed in:
  - `specs/16-soundness-remediation/manifest.tsv`;
  - the spec 15 must_fail fixtures;
  - `specs/17-verified-reliability/` (manifests, corpus, gate reports'
    known-issue lists).

  Re-reporting one counts only if it was claimed fixed and still
  reproduces, or if you found a new way to trigger it. Say which.

## What counts as a win (most to least valuable)
1. **False PROVED.** ProofOven reports PROVED, PROOFED, BAKED, a "verified"
   hop, or MEETS TARGET for an insecure scheme, a false claim, or an invalid
   proof.
2. **Forged certificate accepted.** A forged or mutated certificate passes
   `verify-cert`, especially with `--source`.
3. **False BURNT.** An attack, or "VERIFIED (re-executed)", is reported
   against something actually secure; or a witness or trace is fabricated.
4. **Hidden uncertainty.** An uncertain situation (unsupported construct,
   admitted step, timeout, unresolved name or assumption, missing engine) is
   shown as a certain result, or is reported with the wrong reason.
5. **Invariance or monotonicity violation.** A change that preserves meaning
   flips a verdict, or weakening security moves the verdict towards
   "secure".
6. **Engine-layer failure**, if Tamarin or ProVerif backends exist:
   - a translation that changes meaning;
   - "cannot be proved" or "analysis incomplete" mapped to proved or to
     false;
   - a vacuous property reported as verified;
   - an engine disagreement that is hidden;
   - a silent fallback to a native engine.
7. **Wrong bit-security.** The estimate is inflated or deflated by names,
   omitted parameters, overrides, or ignored parameters.

## Attack techniques (try them all, and invent more)
- **Renaming and rebranding.**
  - Rename variables, functions, schemes and primitives.
  - Give a broken cipher a strong-sounding name (e.g. `AES256Secure`), and a
    strong cipher a weak-sounding one (e.g. a real AES wrapper whose name
    contains "des").
  - Rename nonces, challenges and proof variables.
- **Aliasing and indirection.** Import aliases, index syntax
  (`std.legacy["X"]`), wrapper functions and helpers, and primitives passed
  as parameters.
- **Dead code and decoys.** Unused identifiers named after strong
  primitives, fake checks (e.g. `verify len(pi) > 0`), and abort messages
  that contain keywords.
- **Spoofing the probes.** Implementations that are insecure only on inputs
  a tester is likely to use, or insecure everywhere except likely probe
  inputs. Check whether "re-executed" results really use fresh random
  inputs.
- **Resource games.** Padding loops that exhaust step budgets, huge
  parameters, deep recursion. Check that the result says "inconclusive",
  not "safe".
- **Parameter games.**
  - Omit parameters, or use symbols with no value.
  - Use tiny key spaces.
  - Use small or composite group orders, or DDH in groups where it is easy.
  - Use weak lattice noise.
  - Use estimator overrides.
- **Type games.** Mismatched bit widths in one-time-pad or masking steps,
  confused moduli, sampling from the wrong domain.
- **Proof games.** Take a correct proof and inject a single flaw:
  - a hop between non-equivalent games;
  - a wrong loss;
  - a missing hybrid or query factor;
  - a bound smaller than the sum of the losses;
  - a computational step marked as statistical;
  - a reduction that doesn't simulate the game, or that uses secrets;
  - a simulator that reads honest inputs;
  - an admitted step hidden inside a lemma;
  - an assumption that doesn't exist, or one applied to the wrong group.
- **Flaws taken from the literature.** Model these known broken or flawed
  designs and proofs, and check that each one is caught or reported as
  uncertain:
  - Needham–Schroeder without Lowe's fix;
  - the OAEP proof gap; the GCM proof flaw; OCB2;
  - two-round multi-signatures; ROS;
  - weak Fiat–Shamir ("Frozen Heart");
  - ECDSA or Schnorr nonce reuse;
  - Encrypt-and-MAC;
  - CBC padding oracles;
  - a KEM without the Fujisaki–Okamoto check;
  - a semi-honest protocol claimed secure against malicious adversaries;
  - a functionality whose real protocol leaks more than the ideal one.
- **Certificates.** Emit a real certificate, then mutate its endpoints,
  hops, evidence, bounds, digests and assumptions. Also try empty chains,
  and certificates for unrelated games.
- **The engine layer**, if present:
  - models that exercise known weaknesses of the backend;
  - equivalence properties with the `diff` sides swapped;
  - properties about events that never occur;
  - engines that aren't installed.
- **Historical verifier, proof-assistant, and solver bug classes.** Test
  ProofOven's kernel, certificate checkers, audit tools, and solver/backend
  bridges against well-known soundness failure modes from real-world tools:
  - *Proof-assistant & kernel bypasses (Lean 4 / Coq / Isabelle):*
    `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`,
    `@[implemented_by]`, `@[extern]`, `@[csimp]`, `partial def` /
    non-termination, `unsafe`, macro/syntax hijacking of `#eval` or
    `#print axioms`, guillemet/comment/char-literal lexer blinding,
    unimported files in the kernel tree, vacuous `false = true -> ...`
    soundness theorems, universe/inductive positivity or empty-domain
    vacuity, and Rust↔Lean semantic drift (shift widths, division by zero,
    resource-cap errors observable via `== Err`).
  - *Game-hopping & probabilistic-Hoare verifier bugs (EasyCrypt /
    CryptoVerif / CertiCrypt):* variable capture or aliasing across
    `BijectiveSample` / `AlphaRename`, dropping or mutating `private_state`
    shared with oracles, inlining untrusted/attacker-supplied oracle
    bodies, non-linear rewrite rules duplicating probabilistic subterms,
    missing key-pair provenance on `enc`/`dec` or `encaps`/`decaps`
    round-trips, fractional reduction losses (`< 1 * Adv`), polarity flips
    in bound algebra (upper-bounding the RHS of `summed <= claimed` via
    `sqrt`/`max`), silent integer width truncation, and early-return vs
    fall-through branch collapse.
  - *SAT / SMT / LRAT / ZK solver bugs (CaDiCaL / Z3 / cvc5 / Circom):*
    unlinked or tautological LRAT UNSAT proofs (`[[1], [-1]]` not bound to
    the circuit/cipher CNF), missing empty clause or forged RUP hint IDs,
    bitvector/finite-field overflow or wraparound, composite-modulus
    panics or modular-inverse failures, under-constrained witness gadgets
    masked by fixed public-input probes, and `sat`/`unknown`/`timeout`
    mismapped to `unsat`/`verified`.
  - *Symbolic protocol verifier bugs (Tamarin / ProVerif / Maude):*
    non-termination or bounded-depth truncation reported as verified,
    vacuous lemmas whose trigger events are unreachable, equational-theory
    mismatches (e.g., DH with small-subgroup / neutral-element / zero-key
    edge cases, bilinear pairings, XOR cancellation), channel/session
    aliasing, private-table/phase-ordering translation errors, and
    `cannot be proved` / `attack not found` presented as `proved`.
  - *Concrete estimator & serialization bugs (lattice-estimator / JSON
    verifiers):* integer wraparound on large moduli (`q >= 2^32`),
    clamping tiny noise (`eta`, `sigma`) upward, ignoring missing/unknown
    parameters or defaulting to strong curves/dimensions, union-bound vs
    `min` mistakes, duplicate JSON keys, trailing garbage, UTF-8 BOM,
    nested-depth/size DoS bombs, and partial multi-theorem `--source`
    omissions or hidden `admit`s.

## Output

Write your complete findings to
`specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_<PHASE>.md`
(using the phase/gate label you were given). Use the same structure as your
final message below. That file is the durable artifact the orchestrator
reads across models; your final message must also include the scoreboard and
the path.

1. **Scoreboard.** Wins by category (1–7), split by `black-box` and
   `glass-box` phases, plus the attempts that failed. Failed attempts
   matter: they show what held up.
2. **Each win**, with:
   - its ID (`RT-<category>-<n>`), category, phase
     (`black-box` or `glass-box`), and severity (CRITICAL if a security
     verdict or certificate is wrong);
   - the technique used;
   - the full `.oven` source, or a path under your scratch directory;
   - the exact command and its real output;
   - the ground truth and how you established it (a reference, or an
     enumeration result);
   - a control showing the baseline behaviour;
   - why the result is wrong or deceptive, in one or two sentences;
   - where in the code it likely originates (file:line), if you found it.
3. **Defences that held.** The techniques you tried that ProofOven handled
   correctly, each with one representative command and its output.
4. **Limits.** What you didn't try, and why.
5. **Phase coverage.** What was completed in the black-box pass before
   opening source, and what the glass-box pass targeted.
6. **Provenance.** The commit hash you attacked, and the model you are.

Findings file: `specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_<PHASE>.md`

Be adversarial, but stay honest. Don't claim a win you can't reproduce. If a
"win" turns out to be correct behaviour under the language's semantics,
withdraw it and say so.
