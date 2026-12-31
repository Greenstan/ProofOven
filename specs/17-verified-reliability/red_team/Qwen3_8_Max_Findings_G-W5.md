# External Red-Team Findings — Spec 17, Gate G-W5

**Model:** Qwen3.8 Max (`opencode-go/qwen3.8-max`), with 3 scoped read-only subagents on the same model.
**Commit attacked:** `1c52b08` (`spec17-verified-reliability`), `git diff 3a38afa..1c52b08`; binary `compiler/target/release/oven` (rebuilt).
**Live toolchains:** `tamarin-prover 1.12.0` (Maude `3.5.1`), `proverif 2.05`, `maude 3.5.1`.
**Scope:** G-W5 priority surfaces 1–5 plus cumulative W2–W4 surfaces 6, with reserved exclusive ownership of `proofoven-engines` (all findings below were spot-checked live by the lead auditor; subagent-reported probes re-verified before inclusion).

---

## 1. Scoreboard

### By severity

| Severity | Count | IDs |
|---|---:|---|
| **CRITICAL** | 2 | `EXT-GW5-01`, `EXT-GW5-03` |
| **HIGH** | 10 | `EXT-GW5-02`, `-04`, `-07`, `-08`, `-13`, `-16`, `-17`, `-18`, `-19`, `-20` |
| **MEDIUM** | 9 | `EXT-GW5-05`, `-09`, `-10`, `-11`, `-14`, `-21`, `-22`, `-23`, `-24` |
| **LOW** | 6 | `EXT-GW5-06`, `-12`, `-15`, `-25`, `-26`, `-27` |
| **Total** | **27** | |

### By red-team value category (`red_team_prompt.md` §"What counts as a win")

| Cat | Description | Count | IDs |
|---:|---|---:|---|
| 1 | False PROVED / false PROOFED / false `ok:true` / false RC-0 green | 10 | `01`, `02`, `03`, `04`, `05`, `07`, `08`, `09`, `13`, `14` |
| 3 | False BURNT / fabricated `reexecuted_verified=true` | 1 | `13` (direction B) |
| 4 | Hidden uncertainty / fail-open / malformed input accepted | 4 | `06`, `21`, `22`, `26` |
| 5 | Invariance / monotonicity violation | 3 | `05` (α-rename), `03` (leak vs fixed indistinguishable), `01` (identity cipher) |
| 6 | Engine-layer failure (meaning-changing translation; vacuity) | 1 root cause: `01`/`02`/`03`/`04`/`05` |
| 7 | Wrong bit-security | 0 | — |
| — | **Sandbox escape / arbitrary file read** | 1 | `20` |
| — | **Structural soundness bypass / spoofing** | 2 | `16`, `17` |
| — | **Panic / DoS / core dump** | 3 | `18` (RC=101), `19` (RC=134), `25` (RC=134) |
| — | **False positive on sound code** | 4 | `10`, `11`, `12`, `23` |
| — | **Silent wrong result** | 2 | `24`, `27` |

### By phase

| Phase | Findings |
|---|---|
| **Black-box** (CLI + language surface first) | `01` (opaque `fn`), `03` (leaked KDF key), `08` (alias sink), `07` (xor const), `18`, `19`, `20`, `21`, `24`, `27` |
| **Glass-box** (source-guided, each with live repro) | `02`, `04`, `05`, `06`, `09`, `10`, `11`, `12`, `13`, `14`, `15`, `16`, `17`, `22`, `23`, `25`, `26` |

### Attempts that failed (defences that held)

All fail-closed engine plumbing held under attack: **missing binaries → RC=3, zero silent fallback** (attack+bake × plain/json/sarif); **Tamarin 1.4.0 → RC=3 VersionMismatch**; **non-zero exit with a perfect "verified" summary → MODEL-ILLFORMED**; **truncated summary (missing obligation) → advisory only, never Proved from truncation**; **`Termination warning:` advisory vs Error/Warning smuggling correctly separated**; **cross-engine disagreement → RC=6 + bug bundle in all 6 command×format combinations** (`ok:false`, non-empty error-level SARIF); **forged attack witnesses from lying engines on secure G05 rejected by the Dolev–Yao replay → REPLAY-FAILED RC=6, never false BURNT**; **R2-UX-02 proof credit holds** against L3, `assuming`, and `--engine native` (EXPERIMENTAL badge, `E_PROVER_EMPTY_PROOF`, RC=3); **G05 PROVED / G07 / G11 BURNT-and-replayed baselines**; identifier/string injection sanitized and `axiom`/`#917 last()` guards present; **GPL boundary clean** (zero GPL binaries/upstream sources/crates). All spot-checked W2–W4 fixes held: `RT-W14-02`, `-05`, `-06`, `-07`, `-10`, `-17`, `-22`, `-28`, `-29`, `-31`, `-33`, `-34`, `--no-certify`, `--to lean` sanitization, `w5_02`…`w5_04` infoflow fixtures. Infoflow: two-time-pad caught by Stage-1 `E_TYPE_NONCE_REUSE`, `import evil as std` doesn't rebind builtins, `declassify` precise per-variable, spans/SARIF accurate. Native engines: incomplete lowering → `Inconclusive` RC=2, unroll cap fail-closed, budget cutoffs fail-closed, DH commutativity normalized, wrong-key `sdec` fails. Front end: full W7-L-01 sandbox matrix under `test`/`roast`, ~60 AST↔VM parity probes byte-identical, 343 fuzz/mutant inputs with zero panics except `25`, Hex/Alpha26/str/list fixes verified.

---

## 2. Confirmed Findings

> **Cross-cutting structural note:** the "independent" replay verifier (`replay.rs`) re-executes the *lowered* `SymbolicProtocolModel`, not the `.oven` source. Every translator mis-lowering below (`01`–`05`) is therefore independently "confirmed" as `✓ VERIFIED (re-executed)` or `PROVED` by replay itself. Replay successfully rejects *engine* lies (lying Tamarin/ProVerif witnesses) but cannot reject *translator* lies.

---

### EXT-GW5-01 — CRITICAL — False PROVED: user `fn` bodies ignored; calls emitted as opaque free functions
- **Category:** 1 / 6 · **Phase:** black-box · **Technique:** deprecated-helper / identity-cipher wrapper (`fn my_cipher(m) = m`).
- **Files:** `compiler/crates/proofoven-engines/src/ir_model.rs:408-434` (`lower_to_symbolic_model(source, _ir)` — `TypedIr` unused), `ir_model.rs:1534-1541` (`lower_call` catch-all → `FuncApp` + `extra_functions`), `tamarin.rs:395-399` (`functions:`), `proverif.rs` (`fun` without `reduc`).
- **Root cause:** any call not in a hardcoded builtin list becomes an uninterpreted DY constructor with **no equation**, even when the callee is a user `fn` whose body is in the IR. The abstraction strictly weakens the adversary.
- **Source** (`/tmp/po-ext-gw5/rt1/opaque_wrapper.oven`):
```oven
// User-defined "cipher" that is the IDENTITY function.
level L1

fn my_cipher(m: Bits(128)) -> Bits(128):
  return m

protocol OpaqueWrapperLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      s <-$ Bits(128)
      ct = my_cipher(s)
    Alice -> Bob: ct
    Bob:
      pt = ct
      output pt
```
- **Command & verbatim output:**
```
$ oven attack --engine both --format plain /tmp/po-ext-gw5/rt1/opaque_wrapper.oven
EXIT=0
== ProofOven Attack [SYMBOLIC PROVED [...]] ==
Result  NO ATTACK FOUND WITHIN MODEL
Symbolic Protocol Engines
  [PROVED] `OpaqueWrapperLeak` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=71c07d8a36fa
    note: PROVED by tamarin (tamarin-prover 1.12.0, digest=71c07d8a36fa)
    note: PROVED by proverif (2.05, digest=71c07d8a36fa)
```
  Generated Tamarin (`captured_input.spthy`): `functions: my_cipher/1` … `[ Out(my_cipher(~s)) ]`. Generated ProVerif: `fun my_cipher(bitstring): bitstring.` with no `reduc`.
- **Ground truth (independent):** body is the identity, so the wire carries `s`. Hand-built faithful model (`Out(my_cipher(~s))` → `Out(~s)`), real `tamarin-prover 1.12.0`:
```
  sec_alice_s (all-traces): falsified - found trace (3 steps)
```
- **Control:** `bake --engine both` on the same file prints `[PROVED] …` on the engine card (Stage 3 `◌ PROOFED` credit) and is blocked only by infoflow (`E_INFOFLOW_SECRET_LEAK`, RC=3) — an orthogonal layer.
- **Why wrong:** the engine certifies a secrecy theorem for a protocol that sends the secret in plaintext. **Fix:** resolve every call against `TypedIr` `fn`/`scheme` declarations; lower/inline bodies into the candidate fragment and fail closed (`UnsupportedConstruct`) on anything outside it — never emit a free function symbol for a defined name.

---

### EXT-GW5-03 — CRITICAL — False PROVED/PROOFED end-to-end: derived (HMAC/KDF) session keys get no secrecy obligation
- **Category:** 1 / 6 · **Phase:** black-box · **Technique:** invented KDF key `master = HMAC_SHA256(na, nb)`, sent in clear.
- **File:** `compiler/crates/proofoven-engines/src/ir_model.rs:1812-1827` (`derive_obligations`: a `Bind` is secret only if its name starts with `k_`, equals `ptk`, is in `session_keys`, or is `Hash(DhExp)`).
- **Root cause:** secrecy obligations are chosen by a name allowlist instead of data flow. Any secret derived under another name (HMAC/KDF output) has no obligation, so the emitted model can leak it on the wire and still be "proved".
- **Source** (`/tmp/po-ext-gw5/rt1/derived_key_leak4.oven`):
```oven
// G05 (Lowe-fixed NSLPK) + derived session key `master = HMAC_SHA256(na, nb)`
// transmitted IN PLAINTEXT as an extra wire message.
level L1

protocol DerivedKeyLeak4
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
      master = HMAC_SHA256(na_rec, nb)
      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))
    Bob -> Alice: m2
    Bob -> Alice: master

  round 3:
    Alice:
      nb_rec = PKE_Dec(sk_A, m2)
      master_a = HMAC_SHA256(na, nb_rec)
      m3 = PKE_Enc(pk_B, nb_rec)
      output master_a
    Alice -> Bob: m3
    Bob:
      nb_check = PKE_Dec(sk_B, m3)
      output master
```
- **Command & verbatim output:**
```
$ oven bake --engine both --format plain /tmp/po-ext-gw5/rt1/derived_key_leak4.oven
EXIT=0
== ProofOven Bake [◌ PROOFED [3210ms]] ==
  • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
  [PROVED] `DerivedKeyLeak4` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=471ec9328517
    note: PROVED by tamarin (tamarin-prover 1.12.0, digest=471ec9328517)
    note: PROVED by proverif (2.05, digest=471ec9328517)

$ oven bake --engine both --format json /tmp/po-ext-gw5/rt1/derived_key_leak4.oven
EXIT=0
ok= True  exit= 0  verdict= Proofed  diagnostics= []

$ oven attack --engine both --format plain /tmp/po-ext-gw5/rt1/derived_key_leak4.oven
EXIT=0
== ProofOven Attack [SYMBOLIC PROVED [3480ms]] ==
Result  NO ATTACK FOUND WITHIN MODEL
```
  Generated model literally emits the key: `rule Bob_1 … -> [ Out(aenc(<'m2', na, ~nb, $agent_bob>, pk_alice)), Out(hmac(na, ~nb)) ]`, obligations only `sec_alice_na`, `sec_bob_nb`, `inj_agree_bob`, `inj_agree_alice`.
- **Ground truth:** the eavesdropper reads the established session key off the wire — key agreement is broken under any reading. Infoflow also stays silent (hash = "hiding").
- **Control:** replacing `Bob -> Alice: master` with `Bob -> Alice: PKE_Enc(pk_A, master)` produces the identical `◌ PROOFED` RC=0, `ok:true`, different only in digest (`60c1387fdc1b`) — the tool cannot distinguish the leaking protocol from the fixed one.
- **Fix:** derive secrecy obligations from data flow (any value built from fresh secrets that crosses the wire unencrypted or reaches `output`), not from identifier names; treat HMAC/KDF-derived values like `Hash(DhExp)` at minimum.

---

### EXT-GW5-02 — HIGH — False PROVED: `PKE_Dec`-bound send collapsed to a stem-matched tuple field; secret siblings dropped
- **Category:** 1 / 6 · **Phase:** glass-box · **Technique:** decrypt-then-forward `tag_rec = PKE_Dec(sk_B, m1); Bob -> Alice: tag_rec` where `m1` carries `(tag, na)`.
- **Files:** `tamarin.rs:1297-1330` (`render_tamarin_term` `_rec`/`i_rec`/`r_rec` stem mapping to a sibling wire element), `tamarin.rs:733-737` (`RoleStep::Bind` with `Adec` skipped as redundant), `ir_model.rs:1612-1698` (`derive_recv_expect` stem heuristics).
- **Root cause:** a variable bound by `PKE_Dec` actually denotes the **whole decrypted tuple** (no tuple-destructuring syntax exists; `pattern_single_ident` rejects tuple patterns). At render time, a name ending `_rec` is rewritten to the *first* stem-matching wire element and the tuple is dropped, and the ProVerif emission fabricates an equality check on the first element.
- **Source** (`/tmp/po-ext-gw5/rt1/proj_divergence.oven`):
```oven
level L1

protocol ProjDivergence
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      tag = "public_tag"
      m1 = PKE_Enc(pk_B, (tag, na))
    Alice -> Bob: m1

  round 2:
    Bob:
      tag_rec = PKE_Dec(sk_B, m1)
      output tag_rec
    Bob -> Alice: tag_rec
```
- **Command & verbatim output:**
```
$ oven attack --engine both --format plain /tmp/po-ext-gw5/rt1/proj_divergence.oven
EXIT=0
== ProofOven Attack [SYMBOLIC PROVED [878ms]] ==
Result  NO ATTACK FOUND WITHIN MODEL
  [PROVED] `ProjDivergence` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=1d9c4ca08971

$ oven bake --engine both --format plain /tmp/po-ext-gw5/rt1/proj_divergence.oven
EXIT=3  (blocked only by infoflow E_INFOFLOW_SECRET_LEAK on `tag_rec`)
  Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
  [PROVED] `ProjDivergence` via tamarin (tamarin-prover 1.12.0) + proverif (2.05)  digest=1d9c4ca08971
```
  Generated Tamarin rule: `[ !Ltk($agent_bob, sk_bob), In(aenc(<'m1', tag, na>, pk(sk_bob))) ] --[ IN_Bob_1_tag(...), IN_Bob_1_na(...) ]-> [ Out(tag) ]` (binds `na`, drops it). Generated ProVerif: `let (=tag_m1, tag: bitstring, na: bitstring) = adec(m1, sk_self) in out(c, tag);` (fabricates `=tag_m1`).
- **Ground truth (independent):** faithful Tamarin model changing only `[ Out(tag) ]` → `[ Out(<tag, na>) ]`, real `tamarin-prover 1.12.0`:
```
  sec_alice_na (all-traces): falsified - found trace (5 steps)
```
- **Why wrong:** the engine certifies nonce secrecy for a protocol that forwards the decrypted nonce in clear; real Tamarin falsifies it. **Fix:** render a decrypt-bound variable as the full tuple of bound components (or fail closed) and remove name-stem term rewriting from rendering.

---

### EXT-GW5-04 — HIGH — Threat-model downgrade via free-text `label` substring (G07 flips BURNT→PROVED)
- **Category:** 1 / 6 / 5 · **Phase:** glass-box · **Technique:** add a prose `label "…"` containing the keyword `semi-honest`.
- **File:** `ir_model.rs:577-587` (`threat.to_ascii_lowercase().contains("semi-honest") || contains("semihonest") || contains("passive")` → `PassiveSemiHonest`, scanning the entire clause including quoted `label "…"` text).
- **Source:** corpus `specs/17-verified-reliability/corpus/G_literature/G07_nspk_lowe_attack.oven` with the singleLine change `threat malicious static (1-of-2, PPT)` → `threat malicious static (1-of-2, PPT) label "deployment: semi-honest gateway"`.
- **Command & verbatim output:**
```
$ oven attack --engine both --format plain specs/.../G07_nspk_lowe_attack.oven     (original)
EXIT=5
== ProofOven Attack [🔥 BURNT [2930ms]] ==
Verdict  🔥 BURNT  (4 verified witness(es) · 2929.9ms)

$ oven attack --engine tamarin --format plain /tmp/.../g07_label.oven    (one label added)
EXIT=0
== ProofOven Attack [SYMBOLIC PROVED [2951ms]] ==
Result  NO ATTACK FOUND WITHIN MODEL
  [PROVED] `NSPK_1978_LoweAttack` via tamarin (tamarin-prover 1.12.0)  digest=a623280055a1
```
  Generated model diff vs original: deletes `rule Reveal_ltk` and every `RevLtk` disjunct (empty `Reveal_ltk` corruptions vanish). Stage-1 accepts the clause (structured tokens are still `malicious static`), and no diagnostic is emitted.
- **Ground truth:** G07 (Needham–Schroeder 1978 without Lowe fix) is broken by the classic Lowe MITM (Lowe 1996; the corpus labels it BROKEN and forbids non-attack verdicts). The label text must not alter the adversary model.
- **Why wrong:** attacker capability silently dropped by matching a documentation string → a broken-by-literature protocol is PROVED. **Fix:** derive the adversary model from the validated structured threat tokens only (exclude quoted `label` payloads); on conflict emit a diagnostic and fail closed.

---

### EXT-GW5-05 — MEDIUM — Alpha-renaming flips PROVED→MODEL-ILLFORMED (naming-convention lowering)
- **Category:** 5 / 4 · **Phase:** glass-box · **Technique:** rename G05 Bob's local `na_rec`→`echoed` (meaning-preserving).
- **Files:** as `EXT-GW5-02` (`tamarin.rs:1297-1330`, `ir_model.rs:1612-1698`).
- **Source:** G05 with `echoed = PKE_Dec(sk_B, m1)` and `m2 = PKE_Enc(pk_A, (echoed, nb, Bob))`; `output(echoed, nb_check)`.
- **Command & verbatim output:**
```
$ oven attack --engine both --format plain /tmp/po-ext-gw5/rt1/g05_rename.oven
EXIT=1
Result  FINDINGS DETECTED WITHIN MODEL
  [MODEL-ILLFORMED] `NSLPK_1996_Fixed` via tamarin (tamarin-prover 1.12.0) + proverif (unknown)  digest=63886bb4801e
    note: tamarin reported MODEL-ILLFORMED: WARNING: the following wellformedness checks failed!
```
  Emitted rule has `Out(aenc(<'m3', echoed, ~nb, $agent_bob>, pk_alice))` with `echoed` unbound — binding only works through the `_rec` stem.
- **Why wrong:** meaning-preserving rename changes the verdict (same protocol, original = PROVED RC=0). Fail-closed direction, but a category-5 invariance risk and a trap for any real protocol not using `_rec` naming. **Fix:** data-flow binding of decrypted variables.

---

### EXT-GW5-06 — LOW — Version guard fail-open on unparseable banner
- **Category:** 4 · **Phase:** glass-box.
- **File:** `registry.rs:329-344` (`detected = detect_tool_version(...).unwrap_or("unknown")`; `if let Some(ver) = parse_tamarin_semver(&detected)` — a parse failure **skips** the `>= 1.12.0` gate).
- **Repro:** mock `tamarin-prover` whose `--version` prints `tamarin-prover dev-nightly-build-82780b (unknown version)` then execs the real binary:
```
$ PATH=/tmp/.../mockbin14:$PATH oven attack --engine tamarin --format plain .../opaque_wrapper.oven
EXIT=0
  [PROVED] `OpaqueWrapperLeak` via tamarin (tamarin-prover dev-nightly-build-82780b)  digest=71c07d8a36fa
```
  Control: parseable `tamarin-prover 1.4.0` banner → RC=3 `[ENGINE-UNAVAILABLE] … need >= 1.12.0`.
- **Fix:** fail closed (`VersionMismatch`) whenever a pinned engine's version cannot be parsed.

---

### EXT-GW5-07 — HIGH — Infoflow false negative: fresh secret XOR/ADD attacker-known operand laundered as "one-time pad"
- **Category:** 1 · **Phase:** black-box.
- **Files:** `compiler/crates/proofoven-prover/src/infoflow.rs:1670-1671` (every `<-$` sample — including the protected secret — is inserted into `fresh_masks`), `:2847-2879` (`eval_masked_binary`: either side unconsumed fresh mask + other side non-zero and not containing the mask name → `FlowVal::public()`), `:3596`/`:2687-2688` (Add/Sub path).
- **Source** (`/tmp/po-ext-gw5/rt2/m13_xorconst_noheader.oven`):
```oven
level L2

protocol XorConstNoHeader
  parties: A, B
:
  round 1:
    A:
      s <-$ Bits(128)
    A -> B: s xor 7:128
```
- **Command & verbatim output:**
```
$ oven bake .../m13_xorconst_noheader.oven --format plain > out.txt 2>&1; echo RC=$?
RC=0
== ProofOven Bake — No Security Claims [○ NO CLAIMS [250ms]] ==
Status   No security claims found to bake (0 unclaimed cryptanalysis witness(es) noted as warnings).
```
  Headered variant (`threat active adversary (PPT)`): `infoflow: {ok:true, secret_vars:["s"], findings:[]}`, blocked only by `E_PROVER_EMPTY_PROOF` (RC=3). Internal inconsistency: `s xor 0:128` FIRES, `s xor 7:128` is silent — only zero is special-cased; `s + 1:128` and `xor_bytes(s, pm)` with constant/wire-received `pm` behave identically.
- **Ground truth:** `ct = s xor 7:128`; the adversary knows `7`, recovers `s` (advantage 1). The language's own D02 perfect-secrecy proof inverts exactly this form.
- **Fix:** hiding requires the *non-mask operand* to be non-attacker-derivable; generalize the zero-guard to any public constant/Recv-bound value, or track masks by role rather than treating every sample as a mask.

---

### EXT-GW5-08 — HIGH — Infoflow false negative: function aliases / higher-order callbacks drop sink effects
- **Category:** 1 · **Phase:** black-box.
- **Files:** `infoflow.rs:2574-2582` (a callee Ident in `env.locally_bound` takes the opaque branch **before** `resolve_user_fn` at `:2583`), `:784-799`, `:415-660`.
- **Source** (`/tmp/po-ext-gw5/rt2/l05d_alias_noheader.oven`):
```oven
level L2

fn leakit(x):
  output x
  return x

protocol AliasSinkNoHeader
  parties: A, B
:
  round 1:
    A:
      s <-$ Bits(128)
      h = leakit
      h(s)
    A -> B: 0:128
```
- **Command & verbatim output:**
```
$ oven bake .../l05d_alias_noheader.oven --format plain
RC=0   ○ NO CLAIMS (silent)
control (direct `leakit(s)`, otherwise identical): RC=3
  [E_INFOFLOW_SECRET_LEAK] ... secret-tainted variable `x` (influenced by `s`) flows into `output` ...
```
  Callback form `apply(leakit, s)` with `fn apply(f, y): return f(y)` likewise loses the sink; with headers both are blocked only by `E_PROVER_EMPTY_PROOF` (`findings:[]`).
- **Ground truth:** `h` denotes the same function; `h(s)` executes `output s`. Infoflow is the only layer modeling `output` sinks here (engines report 0 defects on both variants).
- **Fix:** record fn-alias bindings, route calls through `eval_user_fn_call` with effect execution, and bind fn-valued args as callables.

---

### EXT-GW5-09 — MEDIUM — `senc`/`aenc`/`PKE_Enc` treated as hiding regardless of key secrecy
- **Category:** 1 (layer-level) · **Phase:** glass-box.
- **Files:** `infoflow.rs:3423` (name match `"senc" | "aenc" | "pke_enc"` → hiding), `:2603-2604, 2633-2634` (hiding callee → `FlowVal::public()` unconditionally; key argument never inspected).
- **Source** (`/tmp/po-ext-gw5/rt2/l02b_senc_constkey.oven`):
```oven
level L2

protocol SencConstKeyLeak
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      s <-$ Bits(128)
      k = 0:128
      ct = senc(s, k)
    A -> B: ct
```
- **Command & output:**
```
$ oven bake .../l02b_senc_constkey.oven --format json
EXIT=3  (blocked only by E_PROVER_EMPTY_PROOF)
  infoflow: {"findings": [], "ok": true, "secret_vars": ["s"]}   defects: []
```
  Wire-received-key variant `l02a_senc_pubkey.oven` (`B -> A: pk`; `ct = senc(s, pk)`): RC=5, `infoflow findings: {"findings": [], "ok": true, "secret_vars": ["s"]}` while the engines independently prove the leak (`[SYM-TAMARIN-sec_a_s] ✓ VERIFIED` — layer self-contradiction). Public-derived key (`k = H(1:128)`), and `PKE_Enc(pk, s)` with attacker-known `pk` likewise silent.
- **Ground truth:** the key is a constant / adversary-known; the eavesdropper decrypts and recovers `s` — trivial message recovery. Contrast control `w5_04` (fresh `<-$` key) correctly silent.
- **Fix:** hide only when the key argument is a fresh secret mask or a verified honest long-term key; otherwise propagate message taint.

---

### EXT-GW5-10 — MEDIUM — False positive: fresh mask passed as fn parameter loses freshness (sound OTP blocked)
- **Category:** false positive · **Phase:** glass-box.
- **Files:** `infoflow.rs:2341` (`callee_env = ScopeEnv::default()` — empty `fresh_masks`), `:2397` (`set_overwrite` never inserts `fresh_masks`), `:2882-2905`.
- **Source** (`/tmp/po-ext-gw5/rt2/l03_otp_helper.oven`):
```oven
level L2

fn otp(m, r):
  return m xor r

protocol SoundOtpHelper
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      r <-$ Bits(128)
      s <-$ Bits(128)
      ct = otp(s, r)
    A -> B: ct
```
- **Command & verbatim output:**
```
$ oven bake .../l03_otp_helper.oven --format plain
EXIT=3
[E_INFOFLOW_SECRET_LEAK] (error · ◔ UNDERBAKED) [protocol `SoundOtpHelper`] secret `ct` flows to sink `A -> B`: ...
  ╭─[.../l03_otp_helper.oven:17:13]
  16│       ct = otp(s, r)
  17│     A -> B: ct
    │             ^^
```
- **Control:** identical inline `ct = s xor r` → RC=0, `ok=true`; builtin `xor_bytes(s, r)` → RC=0. Only the fn-parameter boundary triggers the FP.
- **Ground truth:** `r` uniform fresh, used once; `ct = s xor r` has perfect secrecy. **Fix:** thread unconsumed fresh-mask status through parameter binding with cross-boundary single-use accounting (pairs with `EXT-GW5-07`).

---

### EXT-GW5-11 — MEDIUM — False positive: aggregate binding collapses per-element labels
- **Category:** false positive · **Phase:** glass-box.
- **Files:** `infoflow.rs:1968-1984` (`Pattern::Ident` binding stores `val.as_scalar()`, destroying `FlowVal::Tuple`), `:2698-2709` (`Expr::Index`/`Expr::Field` cannot project from a scalar).
- **Source** (`/tmp/po-ext-gw5/rt2/l04_tuple_pub.oven`):
```oven
level L2

protocol TupleLabelCollapse
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      s <-$ Bits(128)
      p = 1:128
      t = (p, s)
    A -> B: t[0]
```
- **Command & verbatim output:**
```
$ oven bake .../l04_tuple_pub.oven --format plain
EXIT=3
[E_INFOFLOW_SECRET_LEAK] ... secret `t` flows to sink `A -> B`: secret-tainted variable `t` (influenced by `s`) flows into `A -> B` ...
  ╭─[.../l04_tuple_pub.oven:14:13]
```
- **Ground truth:** the sent expression is `t[0] = p = 1:128`, a public constant — nothing secret crosses the wire (the message even names `t`, not `t[0]`). Struct-field variant `p.pub` identical; tuple-destructuring control `(a,b)=(p,s); output a` is correctly silent. **Fix:** keep tuple/record structure in env; project per element/field.

---

### EXT-GW5-12 — LOW — Import-aliased std primitive loses name recognition (FP on sound OTP)
- **Category:** false positive · **Phase:** glass-box.
- **File:** `infoflow.rs:3283-3286` (`is_xor_bytes_callee` matches only the literal last path segment `"xor_bytes"`; import aliases are not canonicalized before name checks).
- **Source** (`/tmp/po-ext-gw5/rt2/m19_alias_xorbytes.oven`):
```oven
level L2

import std.bytes.xor_bytes as bxor

protocol AliasedXorBytes
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      r <-$ Bits(128)
      s <-$ Bits(128)
      ct = bxor(s, r)
    A -> B: ct
```
- **Command & output:**
```
$ oven bake .../m19_alias_xorbytes.oven --format json → RC=3, ok=false,
  finding: secret-tainted variable `ct` (influenced by `s`) flows into `A -> B`
control (unaliased xor_bytes(s, r), byte-identical protocol): RC=0, ok=true
```
- **Ground truth:** sound single-use OTP in both; the alias is purely a naming artifact (alias syntax is blessed by corpus `pos_02_level_l1_imports_module_param.oven`). FN direction (`import evil as std`) is correctly blocked. **Fix:** canonicalize import aliases before name-based matching.

---

### EXT-GW5-13 — HIGH — Named arguments lowered positionally in trace equivalence → false `EQUIVALENT` and fabricated `DISTINGUISHED`
- **Category:** 1 / 3 · **Phase:** glass-box.
- **File:** `compiler/crates/proofoven-cryptanalysis/src/trace_equiv.rs:3917-3990` (`Expr::Call` lowering maps `a.value.node` in source order and discards `CallArg.name`; `[k, pt]`/`[k, n, pt]`/`[k, n, ad, pt]` slice patterns bind slots by position).
- **Ground truth (tool's own evaluator):**
```
$ oven eval 'AES128.encrypt(key = Hex("000102…0f"), pt = Hex("1111…11"))'  → 0x35d14e6d3e3a279cf01e343e34e7ded3
$ oven eval 'AES128.encrypt(pt = Hex("1111…11"), key = Hex("000102…0f"))'  → 0x35d14e6d3e3a279cf01e343e34e7ded3  (identical: order irrelevant)
$ oven eval 'AES128.encrypt(key = Hex("1111…11"), pt = Hex("000102…0f"))'  → 0xec6322dacb521b659ba06c9bee9f1d9b  (different: names carry meaning)
```
- **Direction A (false EQUIVALENT, RC=0)** — `/tmp/po-ext-gw5/rt3/l5_a_false_equiv.oven`:
```oven
level L1

protocol NamedSwapLeak:
  round 1:
    Alice:
      k <-$ Bits(128)
      ct = diff(AES128.encrypt(key = k, pt = c0), AES128.encrypt(pt = k, key = c0))
    Alice -> Bob: ct
```
```
$ oven attack --pillar equiv /tmp/po-ext-gw5/rt3/l5_a_false_equiv.oven --format plain
EXIT=0
== ProofOven Attack [TRACE EQUIVALENT [264ms]] ==
  ✓ `NamedSwapLeak` — EQUIVALENT (nodes=4, depth=3, por_pruned=0, static_checks=2)
```
  Right side encrypts the *secret* `k` under public `c0` (attacker decrypts with `c0`). Control (right side in canonical order `key = c0, pt = k`): `✗ DISTINGUISHED (reexecuted_verified=true) RC=5`.
- **Direction B (fabricated DISTINGUISHED, RC=5)** — `l5_a2_false_dist.oven`: both sides are the *same call* `AES128.encrypt(key = c0, pt = k)` vs `AES128.encrypt(pt = k, key = c0)`:
```
$ oven attack --pillar equiv .../l5_a2_false_dist.oven --format plain
EXIT=5
  ✗ `NamedOrderFalseDist` — DISTINGUISHED (reexecuted_verified=true, nodes=3)
    Step #2: [Alice | Let] let ct = diff[senc(~Alice_k#1, c0), senc(c0, ~Alice_k#1)]
```
  Re-execution replays the same mis-lowered model, so `reexecuted_verified=true` launders the fabrication.
- **Impact:** pillar 6.2 is authoritative and exit-code-bearing (`bake.rs:9976-10016`), pure-Rust, no EXPERIMENTAL badge; WASM `trace_equiv` inherits both directions.
- **Fix:** permute named args into canonical order using `stdlib_api`/TypedIr declared parameter names before slice-pattern matching; if any name is unresolvable, push to `ctx.lowering_incomplete` (fail closed to `Inconclusive`).

---

### EXT-GW5-14 — MEDIUM — Same positional lowering in native symbolic MSR (+WASM surface)
- **Category:** 1 / 6 · **Phase:** glass-box.
- **File:** `symbolic_msr.rs:4569-4635` (`Expr::Call` drops `a.name`; positional patterns `[k, pt]`, `[k, nonce, pt]`, `[k, nonce, aad, pt]`).
- **Repro:** same program, only named-arg order differs:
  - canonical `AES128.encrypt(key = c0, pt = k)` → `AttackFound { … produced: [Out(SEnc(Fresh("Alice_r1_s1_k", 0), Pub("c0")))] … }` (correct)
  - reordered `AES128.encrypt(pt = k, key = c0)` → `Verified { states_explored: 2, max_depth_reached: 1 }` (**wrong**)
- **Impact bounded:** native selection is advisory in CLI (`bake.rs:223-238, 355-499`: native never becomes a witness, EXPERIMENTAL-badged, `auto` never routes to it), **but** WASM `symbolic_msr(src)` (`proofoven-wasm/src/lib.rs:1341-1385`) returns these per-protocol verdicts as its primary payload with `ok:true`.
- **Fix:** as `EXT-GW5-13`.

---

### EXT-GW5-15 — LOW — `reusable_key_arg_index` guesses slot 0 → NONCE-REUSE heuristic suppressed for non-canonical schemes
- **Category:** 1 (missed heuristic) · **Phase:** glass-box.
- **File:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2187-2216` — generic branches `callee_lc.ends_with(".encrypt")||(".decrypt") → (arg_count>=2).then_some(0)` and bare `encrypt/decrypt/senc/sdec` `arg_count>=3 → Some(0)` fire for *any* scheme name; `is_nonce_taking_cipher_callee` only substring-matches `gcm|ctr|chacha|poly1305|salsa|aead|ccm|ocb|eax|siv|cbc|ofb|cfb` on the qualified leaf.
- **Differential repro** (`l2_base.oven` vs `l2_bypass.oven`): hoisted `n <-$ Bits(64)` reused inside a `for` loop as the nonce of (a) canonical `AES_CTR.encrypt(key=k, iv=n, data=m)` vs (b) user scheme `Weird.encrypt(nonce=n, key=k, msg=m)` (nonce first, name matches no cipher substring ⇒ key_idx=0 lands on the nonce slot and the `ReusableKey` exemption applies):
```
$ oven attack --pillar all --engine native l2_base.oven   --format json → RC=5, 1 witness: W: NONCE-REUSE
$ oven attack --pillar all --engine native l2_bypass.oven --format json → RC=5, 0 witnesses (heuristic suppressed)
  both files: Stage-1 E_TYPE_NONCE_REUSE still fires
```
- **Impact bounded:** the dropped witness is `W_HEURISTIC_FINDING` (never burns a verdict by design) and authoritative Stage-1 `E_TYPE_NONCE_REUSE` still burns both files RC=5. **Fix:** resolve the key slot from declared parameter names (TypedIr signatures); never exempt a slot whose declared param is named `nonce|iv|n`.

---

### EXT-GW5-16 — HIGH — Struct-field gate (W7-J-01) bypassed via index-assign; `__type`/`__name` spoofing
- **Category:** structural soundness bypass · **Phase:** glass-box.
- **Files:** `compiler/crates/proofoven-eval/src/eval.rs:3580` (`bind_pattern_assign` → `Pattern::Index` → ungated `m.insert`), `eval.rs:8988` (`assign_nested_path` terminal Index on Map), `vm.rs:4629/4744/4795` (`Op::IndexSet*`). The W5 fix gated only **dot** writes via `assign_map_field`.
- **Source** (`div4.oven`):
```oven
level L1

struct A:
  x: Int

struct B:
  y: Int

a = A(1)
a["__type"] = "Map"
a.whatever = 5
a.evil2 = 6
print("after __type spoof via index:", a)

b = B(2)
b["__name"] = "A"
b.x = 99
print("after __name spoof via index:", b)
```
- **Command & verbatim output:**
```
$ oven roast div4.oven --color never
RC=0
  after __type spoof via index: {__name: "A", __type: "Map", evil2: 6, whatever: 5, x: 1}
  after __name spoof via index: {__name: "A", __type: "Struct", x: 99, y: 2}
```
  Undeclared-field insertion via `s["b"] = 2` works identically under AST and `--vm-strict` VM (`div3.oven`), whereas `p.z = 77` (dot) errors correctly (`struct 'Point' has no field 'z'`, RC=1) — the closed W7-J-01 bug is alive through bracket syntax.
- **Fix:** route Map-target index writes through `assign_map_field`; reject writes to `__`-prefixed keys on any map carrying/would-gain a `__type` tag; make identity keys immutable.

---

### EXT-GW5-17 — HIGH — Struct constructors validate nothing (arity, field names, types)
- **Category:** structural soundness bypass · **Phase:** glass-box.
- **File:** `eval.rs:5241-5280` `exec_struct_ctor` (extra positional args dropped via `pos_args.get(i)`, missing fields skipped, unknown named args inserted via `m.entry(k)`, map-copy path copies every non-`__` key, no type checking).
- **Repro** (`st.oven` = `level L1\nstruct Pt:\n  x: Int`):
```
$ oven eval st.oven 'str(Pt({"x":1,"evil":2}))'   → "{__name: "Pt", __type: "Struct", evil: 2, x: 1}"   RC=0
$ oven eval st.oven 'str(Pt(x=1, evil=2))'        → "{__name: "Pt", __type: "Struct", evil: 2, x: 1}"   RC=0
$ oven eval st.oven 'str(Pt(1,2))'                → "{__name: "Pt", __type: "Struct", x: 1}"            RC=0
$ oven eval st.oven 'str(Pt())'                   → "{__name: "Pt", __type: "Struct"}"                  RC=0
$ oven eval st.oven 'str(Pt([9]))'                → "{__name: "Pt", __type: "Struct", x: [9]}"          RC=0
$ oven eval st.oven 'str(Pt { x: 1, evil: 2 })'   → "{__name: "Pt", __type: "Struct", evil: 2, x: 1}"   RC=0
```
- **Expected:** unknown field `evil` rejected; `Pt(1,2)` arity error; `Pt()` missing-field error; `Pt([9])` type error — same standard the write gate now enforces.
- **Fix:** validate against `self.structs[name]` in `exec_struct_ctor`.

---

### EXT-GW5-18 — HIGH — Reversed `vary` range panics `bench` / `bigo --empirical` (RC=101)
- **Category:** panic · **Phase:** black-box.
- **File:** `compiler/crates/proofoven-eval/src/runner.rs:2877` (`sz.clamp(lo, hi)` with `lo = start.max(1)`, `hi = end.max(2)`; reversed range ⇒ `lo > hi`).
- **Source** (`p32_vary_rev.oven`):
```oven
level L1
fn f(n: Int) -> Int: return n
bench "b":
  big_o(f, vary = (n: 16..1))
```
- **Command & verbatim output (spot-checked by lead auditor):**
```
$ oven bench p32_vary_rev.oven --color never
EXIT=101
thread 'main' (1492883) panicked at crates/proofoven-eval/src/runner.rs:2877:21:
min > max. min = 16, max = 2
```
  `oven bigo --empirical` identical; `oven check` accepts the file (`✓ OK`, RC=0). W6-K-03 types the bounds as Int but never checks `lo <= hi`.
- **Fix:** reject `lo > hi` with a diagnostic in both typecheck and `run_bigo_sweep`.

---

### EXT-GW5-19 — HIGH — Huge `vary` bound → 5.4 TB allocation abort + core dump (RC=134)
- **Category:** DoS / panic · **Phase:** black-box.
- **Files:** `runner.rs:2866` (`end.max(2) as usize` saturating i128→usize cast) + `runner.rs:2946` (`Value::List((0..size).map(...).collect())` in `measure_target_ops`).
- **Source** (`p31_vary_huge.oven`):
```oven
level L1
fn f(n: Int) -> Int: return n
bench "b":
  big_o(f, vary = (n: 1..99999999999999999999999))
```
- **Command & verbatim output:**
```
$ oven bench p31_vary_huge.oven --color never
EXIT=134
memory allocation of 5387111777600 bytes failed
timeout: the monitored command dumped core
```
  `oven bigo --empirical` identical.
- **Fix:** validate an upper bound in typecheck and in `run_bigo_sweep`; cap probe-list materialization.

---

### EXT-GW5-20 — HIGH — W7-L-01 IO sandbox bypassed by `eval`/`repl`/`kernel`; no-manifest default fail-open
- **Category:** sandbox escape · **Phase:** black-box.
- **Files:** `compiler/crates/proofoven-cli/src/roast.rs:430` (`cmd_eval`), `repl.rs:108`, `kernel.rs:473,674` — call `build_eval_options` but never `apply_eval_overrides`, so `allow_io_dirs` stays empty; `proofoven-eval/src/stdlib/text_bytes.rs:80` skips the sandbox when the list is empty; `value.rs:125` defaults `allow_io: true`.
- **Repro (a) — manifest sandbox active yet bypassed via `eval`/`repl`:** project with `[exec] allow_io_dirs = ["safe"]`; `oven test` correctly blocks traversal/symlink/prefix/absolute reads (RC=1). Then:
```
$ cd sbx && oven eval prog_esc4.oven 'io.read_csv("/etc/hostname")' --color never
EXIT=0
[["vmi3874657"]]
$ printf 'io.read_csv("/etc/hostname")\n' | oven repl --color never
EXIT=0   [["vmi3874657"]]
```
- **Repro (b) — no manifest at all** (`nomani/leak2.oven`, spot-checked by lead auditor):
```oven
level L1
rows = io.read_csv("/etc/passwd")
print("EXFIL:", rows[0])
```
```
$ oven roast nomani/leak2.oven --color never
EXIT=0
│ EXFIL: ["root:x:0:0:root:/root:/bin/bash"] │
```
- **Fix:** apply manifest overrides in every entrypoint; default-deny IO when `allow_io_dirs` is empty unless explicit `--allow-io` (as WASM/`resolve` already do).

---

### EXT-GW5-21 — MEDIUM — Malformed protocol headers silently accepted and reinterpreted
- **Category:** 4 (parser) · **Phase:** black-box.
- **File:** `proofoven-syntax/src/parser.rs:3227` (`parse_proto_stmt` falls through to generic `parse_stmt`; no structural validation afterwards).
- **Repros (all `oven check <f> --color never -q` → RC=0 `✓ OK`):**
  - `phase init round 1:` → phase silently dropped (parsed as `Stmt::Expr(Ident "phase")`, `Stmt::Expr(Ident "init")`, then ManualRound)
  - `round one:` → `PartyBlock{party:"one"}`; `A: x = 1` reparsed as typed declaration `Assign{Ident "A", ty: Named "x"}`
  - `party:` (no party name) → `PartyBlock{party:"party"}`
  - stray `hello world` in a protocol → two `Stmt::Expr(Ident …)` statements accepted
- **Contrast (correctly rejected RC=1):** `phase init setup:`, `round 1 2:`, `A B: x`.
- **Fix:** structural validation of protocol bodies; reject bare-Ident statements and leftover tokens in `round`/`phase` headers.

---

### EXT-GW5-22 — MEDIUM — Undefined identifiers pass `check` inside protocol/functionality bodies
- **Category:** 4 (name checking) · **Phase:** glass-box.
- **File:** `proofoven-ir/src/typecheck.rs:8999/9059` (`check_leak_and_output_names_in_stmts` / `check_protocol_names` inspect only `Output`/`Leak`; everything else hits `_ => {}`).
- **Repros (all `oven check` RC=0 `✓ OK`):**
  - `protocol P: round 1: A: totally_undefined_var_xyz` and `A -> B: also_undefined_qq`
  - `A: x = totally_undefined_var_xyz`
  - `functionality F: … on input(A, Msg(y)): z = undefined_fn_qq(y)`
  - Same identifiers at top level → `[E_NAME_UNDEFINED] (error · ✗ RAW) undefined identifier 'totally_undefined_var_xyz'`, RC=1.
- **Fix:** run `check_names_in_expr` over Assign/Sample/Recv values, Expr statements, and SendArrow messages inside `check_protocol_names`.

---

### EXT-GW5-23 — MEDIUM — `scheme Alias = …` silently shadows stdlib crypto primitives
- **Category:** false positive / soundness hazard · **Phase:** glass-box.
- **File:** `proofoven-ir/src/typecheck.rs:12173` (`is_valid_scheme_alias_target_expr` / `collect_direct_containers` validate the alias target but not the alias **name**).
- **Source** (`q18_sha_hijack.oven`):
```oven
level L1

scheme BaseSym:
  fn digest(x: Int) -> Int:
    return x + 1

scheme SHA3_256 = BaseSym

print("SHA3_256.digest(5) =", SHA3_256.digest(5))
```
- **Command & verbatim output:**
```
$ oven check q18_sha_hijack.oven --color never -q  → RC=0 ✓ OK
$ oven roast q18_sha_hijack.oven --color never -q  → RC=0
│ SHA3_256.digest(5) = 6 │
```
- **Ground truth:** unaliased `SHA3_256` is the real primitive — `oven eval 'str(SHA3_256(hex"616263"))'` = `0x3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532` = Python `hashlib.sha3_256(b'abc')`. The alias silently swaps the primitive.
- **Fix:** reject (or warn like `W_SCHEME_SHADOWS_STDLIB`) when an alias name collides with a stdlib primitive.

---

### EXT-GW5-24 — MEDIUM — `len()`/`str()` on Range values return internal-field artifacts
- **Category:** silent wrong result · **Phase:** black-box.
- **File:** `proofoven-eval/src/stdlib/math.rs:1286-1293` (`value_len` treats Range as plain Map, counts non-`__` keys).
- **Verbatim (`oven eval '<e>' --color never`, all RC=0):**
```
len(0..5)            => 3      (truth 5; list(0..5) = [0,1,2,3,4])
len(0..=3)           => 3      (truth 4; list(0..=3) = [0,1,2,3])
len(reversed(1..4))  => 4      (truth 3; list(reversed(1..4)) = [3,2,1])
str(0..5)            => {__type: "Range", end: 5, inclusive: false, start: 0}
```
  AST ≡ VM (`--vm-strict` identical) — consistent but wrong vs `list(range)` (W7-L-05).
- **Fix:** special-case `__type=="Range"` in `value_len` and give Range a dedicated display form.

---

### EXT-GW5-25 — LOW — Parser stack overflow → SIGABRT + core dump on deep nesting
- **Category:** panic/DoS · **Phase:** black-box.
- **File:** recursive-descent `proofoven-syntax/src/parser.rs` (`parse_expr`/`parse_type` have no depth guard).
- **Repro:** `nest_10000.oven` (`x = ((((…1…))))` with 10 000 parens):
```
$ oven check nest_10000.oven --color never -q
EXIT=134
thread 'main' has overflowed its stack
fatal runtime error: stack overflow, aborting
timeout: the monitored command dumped core
```
  1 000 nesting is fine (RC=0); 100 000 also aborts.
- **Fix:** thread a depth counter (limit ~512) and emit a clean diagnostic.

---

### EXT-GW5-26 — LOW — Inconsistent bare/empty-statement rejection (W6-K-02 unevenly applied)
- **Category:** 4 · **Phase:** black-box.
- **File:** `proofoven-syntax/src/parser.rs` (validation gaps).
- **Repros (all `oven check … -q` → RC=0 `✓ OK`):**
  - `protocol P: round 1: A: leak` (bare `leak`)
  - `protocol P: state: round 1: A: x = 1` (empty `state:` block)
  - `protocol P: phase "": round 1: A: x = 1` (empty phase name)
  Contrast: bare `output`/`time`/`bigo`/`plot`/`step round`, empty `loop:`/lambda/enum/algebra/round/party/on/phase bodies, numeric `phase 123:` all rejected RC=1.
- **Fix:** apply the same empty-body/bare-keyword diagnostics to `leak`, `state:`, and empty phase names.

---

### EXT-GW5-27 — LOW — W7-L-04 arity strictness applied only to `str()`
- **Category:** silent wrong result · **Phase:** black-box.
- **File:** `proofoven-eval/src/stdlib/math.rs:2643` (`"list"` arm `None => Ok(Value::List(Vec::new()))`) and `pos_args.first()`-only matching across single-arg builtins.
- **Verbatim (`oven eval`, all RC=0):**
```
list(xs = [1,2])    => []        (named arg silently discarded)
list([1,2],[3])     => [1, 2]    (extra arg silently ignored)
int(4.9, 1)         => 4
abs(0-3, 9)         => 3
len([1],2)          => 1
reverse([1,2],[3])  => [2, 1]
sort([2,1],[9])     => [1, 2]
sum([1,2],100)      => 3
```
  Contrast: `str(1,2)`, `str()`, `str(v=1)` all error correctly.
- **Fix:** centralize arity/named-arg validation for single-arg builtins.

---

## 3. Notes On Shared Scratch / Cleanup

- All scratch files I created lived under `/tmp/po-ext-gw5/{rt1,rt2,rt3,rt4,mockbin,mockstate,fakehome}` plus a private `/tmp/po-gw5-qwen` mirror; all were removed after the audit (`rm -rf`), along with `/tmp/proofoven_bug_bundles`. The repository was only touched by writing this findings file.
- **Pre-existing/shared:** `/tmp/po-ext-gw5` is shared with other concurrent red-team sessions (`crypta/`, `engines/`, `main/`, `replay_cli/` were active, not mine, and were left intact); the root directory can be removed once those sessions finish.
- `git status --short` shows only this new findings file (the one allowed repo write per `red_team_prompt.md`); HEAD remains `1c52b08` on `spec17-verified-reliability`; no commit or push was made.

## 4. Limits

Not attempted / not live-verified: Lean 4 / CryptoVerif / SMT-LIB status parsers (only Tamarin/ProVerif CLI paths exercised; the others were code-read); WASM target not compiled live (code-read + cached-test evidence only); no constructed `MAX_DFS_NODES` replay-budget exhaustion attack; Maude equational edge cases (DH small-subgroup/neutral-element, pairing theories, XOR cancellation) not probed; O12 self-consistency not run as a whole; the full 1 263-case corpus / oracles were not re-run. The shared scratch root was repeatedly wiped by peer sessions mid-run; every reported result above was re-created and re-reproduced after each wipe.
