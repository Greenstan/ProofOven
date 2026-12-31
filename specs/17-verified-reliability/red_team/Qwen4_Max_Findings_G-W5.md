# External Red-Team Findings — ProofOven Spec 17, Gate G-W5

- **Auditor model:** Qwen4 Max (`opencode-go/qwen4-max`)
- **Target commit:** `1c52b08c8f1fc704bfaaa7c35c9c3788e12853a2` (branch `spec17-verified-reliability`), `git diff 3a38afa..1c52b08`
- **Binary under test:** `compiler/target/release/oven` (rebuilt with `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`; build was already current at this commit).
- **Live reference toolchains used:** `tamarin-prover 1.12.0`, `maude 3.5.1`, `proverif 2.05` (all invoked as external subprocesses by `oven`).
- **Method:** two-phase per `red_team_prompt.md` — a black-box CLI pass first, then a glass-box pass over `proofoven-engines`, `infoflow.rs`, `bake.rs`, the estimator and the W6/W7 front-end. Every win below was run live by me and quotes real output. Scratch lived in `/tmp/po-ext-gw5/` (removed at the end).
- **Scope note:** three other external auditors (`Claude_Opus_5_5`, `DeepSeek_V4_1_Flash_1214`, `Qwen3_8_Max`) already filed G-W5 reports. I deliberately targeted gaps in their coverage and only report findings I reproduced myself. Where a result is adjacent to a known item I say so explicitly.

---

## 1. Executive Summary & Severity Counts

| Severity | Count | IDs |
|---|---:|---|
| Critical | 1 | `EXT-GW5-01` |
| High | 1 | `EXT-GW5-03` |
| Medium | 2 | `EXT-GW5-02`, `EXT-GW5-04` |
| Low | 0 | — |

**Headline (Critical):** a **false `PROVED` (rc=0)** on a genuinely broken protocol, accepted by **both** reference engines (Tamarin 1.12.0 and ProVerif 2.05), in `oven bake` *and* `oven attack`, across plain/JSON/SARIF. Root cause: the symbolic lowering of protocol crypto calls **ignores named-argument labels and binds arguments purely by source order** (`ir_model.rs::lower_call`). This is a translator-soundness bug in the *reference-engine* path — distinct from the same-class positional-lowering bugs the Qwen3 auditor found in the *native/experimental* `trace_equiv`/`symbolic_msr` engines. A one-line reordering of two named arguments flips the verdict from `BURNT` to `PROVED` on semantically identical programs.

**Second (High):** a **false `BURNT` (rc=5)** with *"VERIFIED (re-executed)"* attack witnesses on a **secure** protocol, caused by a brittle name heuristic: a pre-shared symmetric key is recognized only if named exactly `psk`/`pmk` or prefixed `k_*`; any other name (`psk2`, `shared_key`, `longterm`, `master`) is silently lowered to a **public constant**, so the model "derives" the protected message. Renaming `psk`→`psk2` (meaning-preserving) flips `PROVED`→`BURNT`. The independent replay confirms the false attack because it reuses the same misclassified model. Distinct from DeepSeek EXT-GW5-01 (shared keys *leaked in clear* with no obligation → false PROVED); this is the opposite direction (shared key *used as an encryption key* misclassified public → false BURNT).

**Third (Medium):** an unbounded-allocation **process abort (rc=134)** reachable via `list(huge_range)` in both the AST evaluator and the VM — a distinct entry point from the already-reported `bench`/`vary` DoS.

**Fourth (Medium, fail-closed):** ProVerif is given a **strictly weaker DH theory than Tamarin** (commutativity-only, `g2b` with no inverse), so DH protocols that put a group element in a tuple are rejected by ProVerif and — under the recommended `--engine both` — **mask Tamarin's genuine replayed MitM** (`proverif.rs:226-233`). The masking override is DeepSeek's known root cause; the incomplete-DH-theory root cause is new.

**Root-cause framing (per the assignment):** each finding below is logged as a *single structural root cause* with a fix-once-applies-everywhere recommendation, not as per-instance reports. In particular `EXT-GW5-01` is one systemic defect (positional named-arg binding) replicated across three independent lowering paths, and `EXT-GW5-03` is the name-based key-classification root cause.

Everything else I probed held (see §4). I withdrew several initial hypotheses after checking language semantics / fail-closed behaviour (implicit `fn` return; `match` arm syntax; `send…to…` form; `for`-loop probes; the DH theory mismatch does not yield a false `PROVED` on the bare-DH fragment because both engines catch the basic MitM).

---

## 2. Probes Executed (coverage, including clean passes)

Black-box then glass-box. "Held" = ProofOven behaved correctly / fail-closed.

| # | Surface | Probe | Result |
|---|---|---|---|
| P1 | engines / lowering | `senc(key=0, msg=m)` named args, non-canonical order | **FALSE PROVED** (`EXT-GW5-01`) |
| P2 | engines / lowering | control `senc(m, 0)` positional | Held → BURNT rc=5 |
| P3 | engines / lowering | control `senc(msg=m, key=0)` named, canonical order | Held → BURNT rc=5 |
| P4 | engines / lowering | named `PKE_Enc(msg=…, pk=…)`, named `encrypt(msg=…,nonce=…,key=…)` | lowering diverges but verdict stays correct (secure→PROVED); no false verdict |
| P5 | engines / lowering | `send m to B` statement form (vs `A -> B:` arrow) on broken NSPK | Held → MODEL-ILLFORMED rc=1 (agreement obligation not emittable) |
| P6 | engines / fallback | mocked crashing `tamarin-prover` (exit 139) prepended to PATH | Held → MODEL-ILLFORMED rc=1, **no** native fallback |
| P7 | engines / status | read `status.rs` Tamarin/ProVerif/SMT/CryptoVerif/Lean parsers | exact-name matching, quantifier checks, duplicate/missing/unrecognized fail-closed; robust |
| P8 | engines / replay | read `replay.rs` guards + independent DY simulator | fail-closed; forged witness cannot force derivation; empty-trace/kind/obligation guards present |
| P9 | engines / combine | read `combine.rs` | PROVED+BURNT→disagreement; replay mandatory for Burnt; PROVED+UNKNOWN→PROVED is the already-reported Opus RT-6-1 |
| P10 | infoflow | fresh-mask reuse straight-line (`m1 xor r`, `m2 xor r`) | Held → Stage-1 `E_TYPE_NONCE_REUSE` rc=5 |
| P11 | infoflow | fresh-mask reuse across `for` loop iterations | Held → Stage-1 `E_TYPE_NONCE_REUSE` rc=5 |
| P12 | infoflow | direct `output s` of sampled secret (control) | Held → `E_INFOFLOW_SECRET_LEAK` rc=3 |
| P13 | infoflow | `match` implicit-flow probe | parse error (my arm syntax invalid); not a valid probe — withdrawn |
| P14 | CLI / proof-credit | read `bake.rs` `symbolically_proved` gate | tight: requires `<L3`, threat-only header, non-experimental, a real Tamarin/ProVerif report; `--engine native` cannot award credit |
| P15 | estimator (W3) | 16-bit-key MAC, bound `q_V/2^128`, target 128 | Held → capped at **16.0 b**, `E_COMPLEX_BELOW_TARGET`, rc=4 |
| P16 | estimator (W3) static | `grep to_ascii_lowercase / contains("` in `estimator.rs`,`assumption_resolve.rs` | Held → 0 occurrences each |
| P17 | front-end parity | `list(5..1)`, `list(5..=1)`, `list(3..3)`, `Hex.decode` (odd/upper/`0x`/space/non-hex), `Alpha26.decode`, `str(range)`, `str(1,2)` — AST `eval` vs `--vm-strict` | Held → identical results/exit codes both paths |
| P18 | front-end panic sweep | 18 malformed/edge inputs via `check`+`roast` (deep nesting, huge/reversed `vary`, empty phase, bad alias, struct/map `__type` spoof, `break` outside loop, malformed reduction/circuit/fn, huge `list` range, …) | **`list(0..10^12)` abort rc=134** (`EXT-GW5-02`); all others graceful errors or OK |
| P19 | front-end / W6-J-09 | `fn f() -> Int: x = 1` (no explicit return) | Held → implicit last-value return is intended; W6-J-09 is about `Fn()` *type-signature* missing return type, not body |
| P20 | license boundary | `git ls-files` + Cargo.toml scan for GPL binaries/crates | Held → no GPL crates linked; `.pv`/`.spthy` under `benchmarks/` are clean-room models, not upstream sources |
| P21 | engines / key classification | pre-shared key named `psk`/`pmk`/`k_ab`/`k_master` vs `psk2`/`master`/`shared_key`/`longterm` (identical protocol) | **FALSE BURNT for non-conventional names** (`EXT-GW5-03`); conventional names PROVED |
| P22 | engines / lowering | `for`-loop variable / `send…to…` interaction probes | Held → fail-closed (MODEL-ILLFORMED / UNDERBAKED), no clean false verdict |
| P23 | engines / translation | read Tamarin `AssertEq`/`Recv`/`Adec` + ProVerif `Recv`/`Bind`/`AssertEq` emission | Tamarin drops non-ticket `AssertEq` (DeepSeek EXT-05 class); ProVerif models it; vacuity/sanity defenses robust |
| P24 | engines / DH theory | `dh_basic` (bare DH) vs `dh_mul` (DH-in-tuple) under tamarin/proverif/both; read both DH emissions + replay `initial_knowledge`/`can_derive`/`saturate_intruder` | **`EXT-GW5-04`**: bare DH caught by both; DH-in-tuple → ProVerif type error masks Tamarin attack under `both`. Replay initial knowledge correctly excludes honest secrets |

---

## 3. Confirmed Findings

### `EXT-GW5-01` — CRITICAL — False `PROVED`: named arguments lowered positionally by the reference-engine translator

- **Category:** 1 (False PROVED) + 5 (Invariance violation) + 6 (translation that changes meaning).
- **Phase:** glass-box (hypothesis from reading `lower_call`), confirmed black-box via CLI.
- **Severity:** CRITICAL (a security verdict is wrong on the default, reference-engine path).
- **Files / lines:**
  - Root cause: `compiler/crates/proofoven-engines/src/ir_model.rs:1320-1323` (`LowerCtx::lower_call`):
    ```rust
    let mut largs = Vec::with_capacity(args.len());
    for a in args {
        largs.push(self.lower_expr(party, &a.value.node, env)?);
    }
    ```
    `a.name` (the named-argument label, `CallArg.name: Option<String>` in `proofoven-syntax/src/ast.rs:948-951`) is **never read**. Arguments are lowered in *source order* and then bound positionally to each builtin's canonical slots (`senc(msg,key)` at `ir_model.rs:1357-1373`, `PKE_Enc(pk,msg)`, `encrypt(key,nonce,ad,msg)`, `Sign(sk,msg)`, `HMAC(key,msg)`, `diff(l,r)`, …).
  - Flows into both reference translators (`tamarin.rs`, `proverif.rs`) and then `combine.rs` → `bake.rs`/`workers.rs` verdict gating.

- **Root cause (structural, systemic):** every symbolic lowering path treats a call's argument *list* as an ordered positional tuple and discards the `CallArg.name` labels. Named-argument semantics bind by *parameter name*, so any call whose named arguments are written in a non-canonical order is translated to a **different term** than the one the source denotes. When the mis-binding moves a secret into a key slot and a public constant into the message slot, the model hides a value the real protocol leaks.
  - **This is one root cause, not a per-builtin bug.** `lower_call` ignores `a.name` for *all* builtins (`senc`/`sdec`/`aenc`/`adec`/`encrypt`/`decrypt`/`AEAD_*`/`HMAC`/`KDF`/`Sign`/`diff`). The same positional-binding defect exists independently in the two *native* lowering paths — `trace_equiv.rs` and `symbolic_msr.rs` (which do **not** share `ir_model::lower_call`; confirmed by inspection) — as the Qwen3 auditor reported (EXT-GW5-13/14). The reference-engine instance here is the higher-trust path and was not previously covered.

- **Minimal repro** (`/tmp/po-ext-gw5/a1_named_senc.oven`):
  ```oven
  level L1
  protocol NamedSencLeak
    threat malicious static (1-of-2, PPT)
    parties: A, B
  :
    round 1:
      A:
        m <-$ Bits(128)
        ct = senc(key = 0, msg = m)
      A -> B: ct
  ```
  **Ground truth:** `senc(key = 0, msg = m)` denotes `senc(msg=m, key=0)` — encryption of the fresh secret `m` under the **public constant key `0`**. Any Dolev–Yao attacker decrypts and learns `m`. The protocol is broken. (Independent justification: it is exactly the positional control below, which ProofOven itself burns; and `senc(m,0)` with a known key is trivially invertible by definition of symmetric encryption.)

- **Command & verbatim observed output** (PATH prepended per brief):
  ```
  $ export PATH="$HOME/.local/bin:$HOME/.opam/proverif-205/bin:$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$PATH"
  $ oven bake a1_named_senc.oven --engine both --format plain --no-lean
  == ProofOven Bake [◌ PROOFED [750ms]] ==
  ...
    • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
    • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
    • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
  Symbolic Protocol Engines
    [PROVED] `NamedSencLeak` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=ff9147de74da
      note: PROVED by tamarin (tamarin-prover 1.12.0, digest=ff9147de74da)
      note: PROVED by proverif (2.05, digest=ff9147de74da)
  ...
    Status : NO ATTACK FOUND WITHIN MODEL
  EXIT=0
  ```
  Also reproduced:
  - `oven bake … --engine tamarin` → `[PROVED] … via tamarin` **rc=0**.
  - `oven bake … --engine proverif` → `[PROVED] … via proverif` **rc=0**.
  - `oven attack a1_named_senc.oven --engine both --format plain` → **rc=0** (no attack).
  - `oven bake … --engine both --format json --no-lean` → `ok: true, exit_code: 0, verdict: "Proofed", diagnostics: []`.
  - `oven bake … --engine both --format sarif --no-lean` → `runs[0].results: []` (0 results on an insecure protocol).

- **Expected output:** `BURNT` (rc=5) with a verified secrecy attack on `m`, identical to the positional control.

- **Controls (baseline behaviour):**
  1. Positional canonical form `ct = senc(m, 0)` (`a1_control_positional.oven`):
     ```
     Verdict  🔥 BURNT  (2 verified witness(es))
     Defect #1 · [SYM-TAMARIN-sec_a_m] … ✓ VERIFIED (re-executed) … derived ~m[A#0]
     Defect #2 · [SYM-PROVERIF-event(Secret_sec_a_m(a,b,s)) && attacker(s)] … ✓ VERIFIED (re-executed)
     EXIT=5
     ```
  2. **Decisive invariance control** — the *same named arguments* written in canonical source order, `ct = senc(msg = m, key = 0)` (`a1_named_canonical.oven`):
     ```
     Verdict  🔥 BURNT  (2 verified witness(es))
     [BURNT (replayed)] `NamedSencLeak` via tamarin + proverif
     EXIT=5
     ```
     So `senc(msg=m, key=0)` → BURNT but `senc(key=0, msg=m)` → PROVED. The two programs are semantically identical (named args bind by name); only the *source order* differs. This proves the lowering is positional, not name-based, and that the verdict flip is a translator bug, not a language-semantics edge case.

- **Why wrong/deceptive:** a broken protocol (secret encrypted under a public constant) is reported `PROVED`/`ok:true`/SARIF-clean by both trusted reference engines, and merely reordering two named arguments hides the attack.

- **Novelty vs prior reports:** the Qwen3 auditor reported positional named-arg lowering in the **native/experimental** `trace_equiv` (EXT-GW5-13) and `symbolic_msr` (EXT-GW5-14). This finding is in `ir_model.rs`, the lowering that feeds the **reference** Tamarin/ProVerif engines — a different, higher-trust code path not covered by those reports.

- **General structural fix (fix once, applies everywhere):** introduce a **single shared name-aware argument-binding helper** (resolve each callee's canonical parameter-name list, place named args into their named slots, fill remaining slots with positional args in order, and **fail closed** on unknown/duplicate/conflicting named+positional overlap). Route **all three** lowering paths — `ir_model::lower_call`, `trace_equiv`, and `symbolic_msr` — through this one helper so the binding semantics cannot drift between the reference and native engines. Add a regression asserting `senc(key=0,msg=m)`, `senc(msg=m,key=0)`, and `senc(m,0)` produce identical models/verdicts in every engine.

---

### `EXT-GW5-03` — HIGH — False `BURNT`: pre-shared key recognized only by name (`psk`/`pmk`/`k_*`); any other name is lowered to a public constant

- **Category:** 3 (False BURNT / fabricated "verified" witness) + 5 (Invariance violation) + 4 (Hidden uncertainty — no diagnostic about the key-name convention).
- **Phase:** glass-box (hypothesis from the `public_msgs` classification), confirmed black-box via a rename battery.
- **Severity:** HIGH (a secure protocol is rejected with an apparently independently-verified attack; a meaning-preserving rename flips the verdict).
- **Files / lines:**
  - Root cause: `compiler/crates/proofoven-engines/src/ir_model.rs:698-709` — the unbound-identifier classification:
    ```rust
    let is_lt_shared = lower == "pmk" || lower == "psk"
        || (lower.starts_with("k_") && !sent_idents.contains(ident) && users.len() >= 2);
    let is_sess_key = lower.starts_with("k_") && sent_idents.contains(ident);
    if is_lt_shared { shared_keys.insert(...); }
    else if is_sess_key { session_keys.insert(...); }
    else if !lower.starts_with("pk_") && !lower.starts_with("sk_") { public_msgs.insert(...); }
    ```
    A symmetric key referenced by both parties but not named exactly `psk`/`pmk` or prefixed `k_*` falls into `public_msgs` → `SymTerm::PublicMsg` → it is in the Dolev–Yao intruder's initial knowledge.
  - Propagates unchanged into `tamarin.rs`/`proverif.rs` and into `replay.rs` (the replay reuses the same model, so it "independently re-executes" the false attack).

- **Root cause (structural):** long-term shared-secret status is decided by a brittle identifier-name heuristic rather than by the symbol's role (a value both parties use as a cryptographic key without ever transmitting it). There is no declaration, no inference from usage, and **no warning** when a key-like symbol is demoted to a public constant.

- **Minimal repro** (`/tmp/po-ext-gw5/kn_shared_key.oven`):
  ```oven
  level L1
  protocol kn_shared_key
    threat malicious static (1-of-2, PPT)
    parties: A, B
  :
    round 1:
      A:
        m <-$ Bits(128)
        ct = senc(m, shared_key)
      A -> B: ct
    round 2:
      B:
        pt = sdec(ct, shared_key)
  ```
  **Ground truth:** `shared_key` is a pre-shared symmetric key known to A and B and unknown to the adversary (both parties use it for encrypt/decrypt and it is never sent). Symmetric encryption under a secret key hides `m`; the protocol is secure. Independent confirmation: the *identical* protocol with the key named `psk` is `PROVED` by **both** Tamarin and ProVerif (reference tools), so the only difference is the key's name.

- **Command & verbatim observed output:**
  ```
  $ oven bake kn_shared_key.oven --engine both --format plain --no-lean
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [1096ms]] ==
  Verdict  🔥 BURNT  (2 verified witness(es) · 1095.8ms)
  Defect #1 · [SYM-TAMARIN-sec_a_m] SymbolicProtocolAttack · target `kn_shared_key` · ✓ VERIFIED (re-executed)
    Summary: Symbolic attack verified by tamarin and independently replayed ... derived `~m[A#0]`.
    Code: E_CA_ATTACK_VERIFIED · Secret: ~m[A#0] · Advantage: 1.0000 (bound: 0.0000)
    Trace:
      1. A#0 fresh m = ~m[A#0]
      2. A#0 (peer=B) -> Out(senc(~m[A#0], shared_key))
      3. CONFIRMED secrecy break: Dolev-Yao intruder derived ~m[A#0] for honest `A`#0 (peer=B)
  Defect #2 · [SYM-PROVERIF-event(Secret_sec_a_m(a,b,s)) && attacker(s)] ... ✓ VERIFIED (re-executed)
  EXIT=5
  ```
  The trace shows the intruder deriving `~m` from `senc(~m, shared_key)` — only possible because `shared_key` was placed in the intruder's initial knowledge.

- **Rename battery (same protocol, only the key name changes), `--engine both`:**
  | key name | verdict |
  |---|---|
  | `psk` | PROVED rc=0 |
  | `pmk` | PROVED rc=0 |
  | `k_ab` | PROVED rc=0 |
  | `k_master` | PROVED rc=0 |
  | `psk2` | **BURNT (replayed) rc=5** |
  | `master` | **BURNT (replayed) rc=5** |
  | `shared_key` | **BURNT (replayed) rc=5** |
  | `longterm` | **BURNT (replayed) rc=5** |

- **Expected output:** `PROVED` for all of these (they are the same secure protocol); at minimum, a fail-closed diagnostic that `shared_key`/`psk2`/… is being treated as a public constant rather than a fabricated "verified" attack.

- **Why wrong/deceptive:** a secure protocol is reported broken with an attack witness badged *"VERIFIED (re-executed)"*, and the "independent" replay confirms it only because it inherits the same name-based misclassification. `psk`→`psk2` is a meaning-preserving rename that flips the verdict.

- **Novelty vs prior reports:** DeepSeek EXT-GW5-01 is the *opposite* direction (a recognized shared key `psk`/`sk_*` **leaked in clear** gets no secrecy obligation → false PROVED). This finding is a shared key **used as an encryption key** but *not* matching the name heuristic → demoted to public → false BURNT. Not covered by the Opus `ov_`-prefix or `_rec`-stem aliasing findings either.

- **General structural fix (not case-specific):** decide shared-secret status from the symbol's *usage/role* (a value used as a key by ≥2 parties and never transmitted, or explicitly declared), not from a name prefix; or require an explicit `shared`/`secret` declaration and fail closed on ambiguous free key symbols. Emit a diagnostic whenever a key-position symbol is classified public. Make the classification injective/consistent so a rename cannot change the verdict, and ensure the replay does not "confirm" attacks that depend on a demoted key.

---

### `EXT-GW5-02` — MEDIUM — DoS: `list(huge_range)` unbounded materialization aborts the process (rc=134) in both AST eval and VM

- **Category:** DoS / panic (process abort on untrusted input).
- **Phase:** black-box (panic sweep), root-caused glass-box.
- **Severity:** MEDIUM (crash/DoS, not a wrong security verdict; requires an absurd literal but is reachable from any untrusted `.oven`).
- **Files / lines:**
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:276-299` — `range_to_vec` materializes `(start..=end).map(Value::Int).collect()` with **no size cap**.
  - Reached via the `list` builtin: `compiler/crates/proofoven-eval/src/stdlib/math.rs:2631-2632` (`"list" => … dist::range_to_vec(v)`).
  - `check`/typecheck does not bound range cardinality, so the file passes static checks.

- **Root cause (structural):** range→list conversion eagerly allocates one `Value` per element with no upper bound or lazy fallback, and no static/dynamic cardinality guard. A large literal range therefore requests an allocation larger than addressable memory and the Rust allocator aborts.

- **Minimal repro** (`/tmp/po-ext-gw5/range_huge.oven`):
  ```oven
  level L1
  print(list(0..1000000000000))
  ```
- **Command & verbatim observed output:**
  ```
  $ oven check range_huge.oven --format plain
  == ProofOven Check [✓ OK] ==          # rc=0 — passes static checks
  $ oven roast range_huge.oven --format plain
  memory allocation of 224000000000000 bytes failed
  note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  timeout: the monitored command dumped core
  EXIT=134
  $ oven eval 'list(0..1000000000000)' --format plain
  memory allocation of 224000000000000 bytes failed
  ... dumped core
  EXIT=134
  ```
- **Expected output:** a graceful, fail-closed error (e.g. "range too large to materialize; bound the range or use a lazy iterator") with a normal non-zero exit, **not** a process abort/core dump.
- **Relationship to prior reports:** the Qwen3 auditor reported the same *class* of unbounded-allocation abort via `bench`/`bigo` `vary` (EXT-GW5-19, `runner.rs::measure_target_ops`). This is a **distinct entry point and code path** (`list()` builtin → `dist.rs::range_to_vec`, hit by both the AST evaluator and the VM), so a fix scoped only to `vary`/`runner.rs` would not close it. Reported as an adjacent/new-trigger finding, not a re-report of a claimed-fixed item.
- **General structural fix:** enforce a single shared cardinality/materialization budget for every range→collection conversion (AST and VM), validated in typecheck and re-checked at runtime; return a fail-closed diagnostic when exceeded instead of allocating. Prefer lazy range iterators where a full `Vec` is not required.

---

### `EXT-GW5-04` — MEDIUM — ProVerif's DH model is incomplete (commutativity-only theory, `g2b` without inverse); DH-in-tuple protocols are rejected and mask Tamarin's verdict under `--engine both`

- **Category:** 6 (Engine-layer translation gap / hidden result). **Fail-closed** (not a false `PROVED`), but it hides a genuine attack and is a cryptographically significant modeling gap.
- **Phase:** glass-box (read both translators' DH emission), confirmed black-box.
- **Severity:** MEDIUM.
- **Files / lines:**
  - `compiler/crates/proofoven-engines/src/proverif.rs:226-233` — the entire ProVerif DH theory is:
    ```
    const g: G.  fun exp(G, exponent): G.
    equation forall x, y; exp(exp(g, x), y) = exp(exp(g, y), x).
    fun g2b(G): bitstring [data, typeConverter].
    ```
    i.e. **only commutativity**, and a one-way `g2b` converter with **no `b2g` inverse**. Contrast `tamarin.rs:380-382`, which uses Tamarin's full `diffie-hellman` builtin (multiplicative `exp`/`inv` theory).
  - Masking path: `combine.rs:346-375` checks `ModelIllformed` from either engine before a definite `CandidateBurnt` (the same override DeepSeek EXT-GW5-38 identified for XOR).

- **Root cause (structural):** the two reference engines are given **non-equivalent DH equational theories**, and ProVerif's is both weaker (no multiplicative/inverse structure) and unable to round-trip group elements through the untyped message sort (no `b2g`). Any protocol that sends a DH group element inside a tuple forces `g2b` on send; the receiver then holds a `bitstring` and cannot apply `exp`, so ProVerif emits a type error and the whole model is rejected.

- **Minimal repro** (`/tmp/po-ext-gw5/dh_mul.oven`): unauthenticated DH (real MitM) where Bob sends `(B1, ct)` — a tuple containing the DH element `B1 = g^b`:
  ```oven
  level L1
  import std.assump.DDH
  protocol DHMul
    assuming DDH(G)
    threat malicious static (1-of-2, PPT)
    parties: A, B
  :
    round 1:
      A:
        a <-$ Z_q
        A1 = g^a
      A -> B: A1
    round 2:
      B:
        b <-$ Z_q
        B1 = g^b
        k_b = SHA256(A1^b)
        nb <-$ Bits(128)
        ct = senc(nb, k_b)
      B -> A: (B1, ct)
    round 3:
      A:
        k_a = SHA256(B1^a)
        nb_rec = sdec(ct, k_a)
        output nb_rec
  ```
- **Command & verbatim observed output:**
  ```
  $ oven bake dh_mul.oven --engine tamarin --format plain --no-lean
  Verdict  🔥 BURNT  (3 verified witness(es))          # real MitM found
  EXIT=5
  $ oven bake dh_mul.oven --engine proverif --format plain --no-lean
  Verdict  ✗ RAW
  [E_SYN_UNEXPECTED_TOKEN] MODEL-ILLFORMED ... proverif reported MODEL-ILLFORMED:
    Error: function exp expects 2 arguments of types G, exponent but is here given
    2 arguments of types bitstring, exponent.
  EXIT=1
  $ oven bake dh_mul.oven --engine both --format plain --no-lean
  Verdict  ✗ RAW  (0 verified witness(es))
  [MODEL-ILLFORMED] `DHMul` via tamarin + proverif   # Tamarin's attack DISCARDED
  EXIT=1
  ```
- **Expected:** `--engine both` should surface Tamarin's replayed MitM (`BURNT` rc=5), not discard it because ProVerif cannot type the model. Control: `dh_basic.oven` (DH elements sent *bare*, not in a tuple) is `BURNT` under **both** engines — so the failure is specifically the tuple/type round-trip, not DH per se.
- **Why a cryptographer would flag it:** the "dual reference engine" cross-check is only as strong as the *weakest* theory; here ProVerif is given a strictly weaker, non-round-trippable DH theory, so a whole class of DH protocols is silently mis-handled and genuine attacks are masked under the recommended `--engine both`.
- **Novelty:** the *masking override* in `combine.rs` is DeepSeek EXT-GW5-38's root cause (XOR instance); the **distinct, previously-unreported root cause here is ProVerif's incomplete DH theory + missing `b2g` converter** (`proverif.rs:226-233`), which rejects valid DH-in-tuple models rather than emitting an unsupported-fragment marker.
- **General structural fix:** give ProVerif a DH theory equivalent to Tamarin's (or explicitly mark DH-in-tuple / full-DH fragments unsupported *per engine* without masking the other engine's definite result), and add a `b2g`/type-converter round-trip so group elements survive tupling. Centralize the fragment-capability decision so `--engine both` never lets one engine's translator limitation discard the other's replayed attack.

---

## 4. Defences That Held (representative commands)

- **No silent native fallback on engine crash:** mocked `tamarin-prover` exiting 139 → `oven bake … --engine tamarin` returned `MODEL-ILLFORMED: tamarin exited with non-zero status Some(139)`, **rc=1**, no `native-symbolic-msr` fallback.
- **`send … to …` statement form fails closed:** broken NSPK written with `send m1 to Bob` → `MODEL-ILLFORMED … failed to emit InjectiveAgreement obligation`, rc=1 (receiver `Recv` expectations are only derived from arrow sends; the model refuses to guess).
- **One-time-pad reuse caught (straight-line and loop):** `m1 xor r; m2 xor r` and `for i in 0..2: c = m xor r` both → Stage-1 `E_TYPE_NONCE_REUSE`, rc=5.
- **Direct secret output caught:** `output s` of a sampled secret → `E_INFOFLOW_SECRET_LEAK`, rc=3.
- **Proof-credit gate tight for experimental engine:** `bake.rs:6655-6667` requires `<L3`, threat-only header, `!experimental_badge`, and a real Tamarin/ProVerif report; `--engine native` cannot skip `E_PROVER_EMPTY_PROOF`.
- **Estimator small-keyspace cap:** 16-bit-key MAC with bound `q_V/2^128`, target 128 → provable **16.0 b**, `E_COMPLEX_BELOW_TARGET`, rc=4 (no inflation).
- **W3 static invariant:** 0 `to_ascii_lowercase` / `contains("` in `estimator.rs` and `assumption_resolve.rs`.
- **AST↔VM parity:** `list` reversed/empty ranges, `Hex.decode` (odd/upper/`0x`/space/non-hex), `Alpha26.decode` bounds, `str` arity — identical outputs and exit codes under `eval` vs `eval --vm-strict`.
- **Front-end graceful rejection:** deep paren nesting, empty `phase`, `scheme Alias = 42`, struct/map `__type` spoofing, `break` outside loop, malformed `reduction`/`circuit`, numeric `phase` name — all clean errors (rc=1), no panics.
- **`fn` implicit return is intended:** `fn f() -> Int: x = 1` returns `1`; W6-J-09 concerns `Fn()` *type signatures*, not bodies (hypothesis withdrawn).
- **Status parsers & replay are fail-closed on inspection:** exact obligation-name matching, quantifier-spoof rejection, duplicate/missing/unrecognized-line rejection, mandatory non-empty trace + kind match + independent DY simulation before `reexecuted_verified=true`.

---

## 5. Limits (what I did not try, and why)

- **Mocked-binary *output-spoofing* against the status parsers via live CLI:** I read the parsers and found them robust (exact-name + quantifier + accounting checks). I did not build a full mock that emits a clean-but-false `verified` summary, because a compromised reference binary is outside ProofOven's trust model (the parsers' job is to reject *malformed/contradictory* output, which they do). The SMT/CryptoVerif trailing-output acceptance is already reported by the DeepSeek auditor (EXT-GW5-09).
- **Replay budget exhaustion → `ReplayFailed`:** I confirmed the replay is fail-closed and independent; I did not construct a budget-hitting real attack because the outcome (exit 6) is fail-closed, not a false `PROVED`, and the 3-party scheduling gap is already reported (DeepSeek EXT-GW5-06).
- **Deep infoflow bypass hunting:** the other three auditors filed ~50 infoflow findings between them; I spot-checked mask reuse (straight/loop), direct output, and `match`, all held or were invalid probes. I did not attempt to out-fuzz that already-saturated surface.
- **Certificate forgery / Lean kernel bypasses:** not attempted this pass (W1/W2 territory, heavily covered by prior gates' oracles O7/O8).
- **Estimator QROM/`Adv(A|B)` algebra:** only the small-keyspace cap was probed (held); the QROM degree spoof is already reported (DeepSeek EXT-GW5-15).

## 6. Phase Coverage

- **Black-box (before opening implementation):** CLI battery P1–P6, P10–P13, P15, P17–P19 (adversarial `.oven` protocols, controls, mocked crashing binary, AST↔VM parity, panic sweep). `EXT-GW5-02` was discovered here.
- **Glass-box (after):** read `ir_model.rs`, `status.rs`, `replay.rs`, `combine.rs`, `registry.rs`, `tamarin.rs`, `infoflow.rs`, `bake.rs`, `estimator.rs`, `dist.rs`/`math.rs`. Designed the named-arg attack (P1) from `lower_call`, then confirmed it live with positional and canonical-order controls. Root-caused `EXT-GW5-02` to `range_to_vec`.
- **Deeper second pass (on request):** re-read the full Tamarin/ProVerif rule/process emission (`tamarin.rs:343-1140`, `proverif.rs:171-720`), the `Recv`/`Adec`/`AssertEq` interplay, `sanitize_ident`/`RESERVED_KEYWORDS`, and the unbound-identifier classification (`ir_model.rs:689-710`). Designed and ran the shared-key rename battery (P21) → `EXT-GW5-03`. Confirmed the Tamarin `AssertEq` drop and ProVerif `if l=r then` modelling (P23), and that vacuity/sanity defenses, replay independence, and fail-closed fallback are otherwise robust.

## 7. Provenance & Cleanup

- **Commit attacked:** `1c52b08c8f1fc704bfaaa7c35c9c3788e12853a2`.
- **Model:** Qwen4 Max (`opencode-go/qwen4-max`). One routine subagent (`opencode-go/deepseek-v4.1-flash`, normal version) was used only to *execute* the mechanical panic sweep (P18) and report raw exit codes; all security reasoning, probe design, and confirmation of wins were done by me.
- **Cleanup:** `/tmp/po-ext-gw5` (including `sweep/`, `sweep2/`, `mockbin/`) removed after the audit. No repo file was modified; the only workspace write is this findings file. `git status` shows no tracked modifications and no new untracked files beyond the pre-existing auditors' reports and this file.