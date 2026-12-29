# Phase 11 — First-Class `scheme` Bundles, Auto-Correctness & Function Inverses (`f^-1`)

> **Status:** Implemented through Step 8b (Waves 3–8); Step 9 docs/website/bookkeeping delivered on this branch. Step 7 `CoreV3Correct` L3 certificates cover supported hand-written `SymEnc`/`BlockCipher`/`Codec` obligations; per-step L3 inverse lemmas for Tier C derived inverses and embedded-stdlib scheme correctness lowering remain explicit extension points (`W_SCHEME_ROUNDTRIP_UNTESTABLE`).
> **Amended 2026-12-28** to integrate with the language audit (`specs/14-language-audit-remediation/plan.md`, §J). **Read §0 first.** Phase 11 now runs as Waves 3–9 of the unified execution order (spec 14 §J.6), and several steps have prerequisites from the audit.
> **Amended again 2026-12-28 for spec 15** (`specs/15-semantic-core-and-security-notions/plan.md`). Spec 15 runs **ahead of** Steps 2+ and defines what an L3 certificate means. See the "Spec 15" block in §0.
> **Working tree note:** at the time of writing, `main` carries large uncommitted Phase 10 changes (`specs/12-phase10-proof-certificate-v2/`, `proofoven-certcheck` V2, Lean `GameIr`). Do **not** revert or reformat them. Work on a branch, and rebase once Phase 10 lands.

---

## 0. Amendments from the language audit (read first)

The language audit (spec 14) changes the syntax and semantics that Phase 11 builds on. The full integration is in spec 14 §J. This section summarizes what changes for Phase 11, and each affected step below also carries an inline **[Audit]** note.

**Decisions (2026-12-28):**
- **D1 — `impl`:** keep parsing it, but stop lowering and typechecking its body, and emit `W_IMPL_IGNORED`. This lands in Step 0, because lowered `impl` bodies reintroduce the bare names Step 0 removes. It replaces the old "leave `impl` alone" non-goal.
- **D2 — Stdlib API normalization:** key-first argument order and `keygen -> (pk, sk)` everywhere go in a **new Step 8b**, after the bit-exact Step 8. **ElGamal migrates in 8b**, since its `keygen` returns `(sk, pk)`, which would fail its own PKE contract.
- **D3 — Precedence:** the parser is right (`-2^2 = -4`); the docs get fixed.
- **D5:** keep `lemma` (Step 7) and `sbox` (Tiers B/C), and **implement** `type` aliases (needed for `TypeDecl` members and the contract type checks).
- **D6:** `0^lambda` will not exist. `^` means exponentiation, or `^-1` inversion.
- **D7:** `^-1` is a **postfix inverse operator**, so `f^-1(x)` = `(f^-1)(x)`. Today it misparses as `f ^ -(1(x))`.

**Shared infrastructure that Phase 11 must use, not re-implement** (spec 14 §J.7):
- The qualified-name mangler and namespace-map builder (Step 0).
- The attribute registry, with Phase 11 attributes registered as *reserved* until their step lands.
- The diagnostic registry (all new codes).
- The keyword/context table (`is`, which also generates the highlighters).
- The signature table and TypeExpr canonicalizer (Steps 2, 3 and 5).
- The strict-equality primitive (Step 3).
- The randomness detector (Step 2's probabilistic detection, the Hash kind).

**Prerequisites by step** (details in spec 14 §J.3):

| Step | Must land first |
|---|---|
| 0 | Mangler and map builder; single primitive registry (or `primitives.rs` only); shared duplicate-declaration pass |
| 1 | Statement-terminator / no-fallback rule; attribute grammar with named list and arithmetic arguments; keyword table; postfix `^-1`; LSP `documentSymbol` |
| 2 | Signature table and TypeExpr canonicalizer (type equivalence, alias expansion); diagnostic registry; LSP `codeAction`; randomness detector |
| 3 | `oven test` lowers and typechecks; strict call binding (no `Unit` for missing args); strict equality; `assert` must not re-evaluate operands; sampler contract; `Z_n` coercion; trial-count validation; wiring of the kitchen `property_trials` key |
| 5 | Fix the `inv(M, 0)` panic; distinct keys for inverse values; sbox table and arity fixes |
| 6 | div/mod pairing; explicit bit/byte slicing; width-bounded shift/rotate; lazy ranges; `chunks` validation; `GF` validation; a new `reversed` builtin; typed `Z(n)`/`Word(w)` arithmetic |
| 7 | The prover soundness fixes: unproved theorems and lemmas must not bake, no fabricated V2 evidence, no offline `LeanWitnessV2`, exact bound arithmetic; **spec 15 G-S1** (V3 certificates) |
| 8b | Step 8 |

**Spec 15 (semantic core) changes for Phase 11:**
- **Order:** Steps 0–1 → spec 15 slice 1 (gate G-S1) → Steps 2–3, together with the `std.notions`/`std.assump` library → spec 15 slices 2–4 → Steps 4–9. Spec 15's fail-closed step (F1–F6) lands before Step 0.
- **Kinds name their notions** (spec 15 §3.3). PKE maps to IND-CPA/IND-CCA2/OW-CPA, KEM to KEM-IND-CPA/CCA, SymEnc to IND-CPA, MAC/Sig to EUF-CMA/sUF-CMA, and Hash to CR. Codec has no security notion. The contract table in §4.1 gains a "notions" column. Role inference (§6.2) supplies the notion's arguments.
- **`is` in claims (spec 15 D12):** `claim: MyElGamal is IND_CPA` is the second valid position for `is`. The keyword table (spec 14 J.7-6) records two position rules: after a scheme head, and between a scheme expression and a notion name inside `claim:`. `is` stays an identifier everywhere else.
- **Scheme instantiation is brought forward for scheme-typed parameters.** Spec 15 slice 4 needs `scheme HybridPKE(K: KEM, D: SymEnc) is PKE` and `HybridPKE(MLKEM, AES_GCM)`. `E_SCHEME_INSTANTIATION_UNSUPPORTED` (§3.1, Step 0.5) stays until slice 4 lands, then applies only to value parameters.
- **Step 7 emits V3 Core steps** (uniform translation / bijection lemmas with Lean soundness proofs), not V2 `BijectiveSample` chains. Step 7 is gated on spec 15 G-S1 as well as on the PRF items.
- **Step 8b:** same-typed reordered parameters (`AES128.encrypt(pt, key)`, both `Byte[16]`) can't be shimmed at runtime. See Step 8b.

**New diagnostics added to Phase 11:** `E_SCHEME_UNKNOWN_KIND`, `E_SCHEME_INVALID_MEMBER`, `W_IMPL_IGNORED`, `E_MODULE_INSTANTIATION_UNSUPPORTED` (modules get the same treatment as schemes), `E_UNIMPLEMENTED_ATTR` (reserved attributes), `E_CALL_NON_CALLABLE`, and `W_DEPRECATED_ARG_ORDER` and `E_AMBIGUOUS_ARG_ORDER` (Step 8b).

---

## 1. Objective

Let users group the algorithms of a cryptographic construction into one named `scheme` block and call them exactly like the builtins (`AES_GCM.encrypt(...)`, `ElGamal.decrypt(...)`):

```oven
scheme MyShift:
  keygen() -> Z_26: <-$ uniform(Z_26)
  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]: [ c + k | c in pt ]
  decrypt = encrypt^-1                       // derived, or written out by hand

scheme MyHash:
  fn hash(x: Bytes, y: Bytes) -> Bits(256):
    SHA256(x || y)

scheme MyEnc is SymEnc:            // declared contract: errors if not satisfied
  encrypt(pt: Byte[*], k: Byte[16]) -> Byte[*]: ...
  // missing decrypt → E_SCHEME_KIND_MISMATCH
  // decrypt(ct, wrong_key) or decrypt(ct) without k → E_SCHEME_CONTRACT_MISSING_PARAM

ct = MyShift.encrypt(pt, k)
assert(MyShift.decrypt(ct, k) == pt)
```

> **[Audit]** This example is only a cipher once `Z_26` annotations and `uniform(Z_26)` produce ring elements. Today `Z_26` is ignored (`c + k` on `20, 10` gives `30`), and only `Z(26)` values wrap. This is a prerequisite: spec 14 CHK-03 / G03.

The compiler then:

1. **Infers the scheme kind** (SymEnc, PKE, KEM, Sig, MAC, Hash, Codec) from its method names. No kind annotation is needed; the optional `is Kind` form is the only way to state it explicitly (see §3.1).
   The kind is either inferred from the method names or declared with `is SymEnc` (§4). Declaring it turns the requirements into hard errors, like an interface check.
2. **Warns about missing partners** in inferred mode, e.g. `encrypt` with no `decrypt` gives `W_SCHEME_MISSING_DECRYPT`; under `is` the same issue is an error. This replaces the earlier idea of matching `_enc`/`_dec` name suffixes on free functions, which produced false positives (`frost_group_commitment_enc`, `tt_decrypt`).
3. **Checks contract requirements** between partner methods: what `encrypt` returns must be what `decrypt` takes as its ciphertext; every key/nonce/IV parameter of `encrypt` must also be passed to `decrypt` with the same type; and per-kind rules such as `keygen`'s tuple matching `pk`/`sk` (§4.1).
4. **Generates a correctness property per kind** (e.g. decrypting an encryption returns the message) and runs it in `oven test`.
5. **Feeds scheme kinds into the existing analyzers** (info-flow, Abadi–Needham), so user schemes count as encryption or signing like the builtins do.
6. **Supports function inverses**: `f^-1` / `inv(f)`, in four tiers (lookup → finite tabulation → static derivation → L3 certificate).

### Non-goals
- **No generic `Enc(f, x)` / `Dec(f, x)` wrapper.** `S.encrypt(...)` already says what it is. Also, a bare `Enc(...)` already means abstract encryption in `typecheck.rs` (`classify_auth_enc_or_sign_call`, around line 2484) and in Phase 10 `GameIr` (`proofoven-certcheck/src/hop_v2.rs:314`). Don't overload it.
- **No new `impl` semantics.** It parses (`parser.rs:1082`) but does nothing at runtime. With `is Kind`, `impl` isn't needed for this feature. **[Audit, D1]** Step 0 does make one change: it stops lowering and typechecking `impl` bodies, which currently become global bare-name functions and duplicate Big-O targets, and emits `W_IMPL_IGNORED`. `impl` is not otherwise redesigned in this phase.
- **No general program inversion.** Tier C (§7.3) only inverts a restricted subset of the language that is reversible by construction. Anything else is rejected with a precise reason.

---

## 2. Current State (verified 2026-12-28)

| Area | Location | Current behaviour |
| :--- | :--- | :--- |
| Parsing | `proofoven-syntax/src/parser.rs:1032` `parse_scheme_decl` | `scheme Name(params)?: Bound + Bound` followed by an indented or braced block of top-level declarations. Methods must use `fn`. |
| AST | `proofoven-syntax/src/ast.rs:177` `TopDecl::Scheme { attrs, name, params, bounds, body }` | `bounds` are stored as raw strings and never used. |
| Eval registration | `proofoven-eval/src/eval.rs:702` (in `register_decls`) | Calls `register_decls(body)`, which registers each method **globally under its bare name**, then builds a `Map` `{__type: "Scheme", method: BuiltinFn("fn:<bare>")}`. |
| Eval execution | `eval.rs:756` | Evaluates body declarations in order. |
| IR lowering | `proofoven-ir/src/lower.rs:575` | Pushes an `AlgLatQItem { kind: "scheme" }` and visits the body. Methods are lowered as global functions under their bare names. |
| Primitive guardrails | `proofoven-ir/src/primitives.rs:2818`, `typecheck.rs:149` | Look up scheme names in the stdlib primitive registry, so a user `scheme Caesar` triggers `W_LEGACY_PRIMITIVE` as if it were the stdlib Caesar. |
| Self-hosted stdlib | `proofoven-eval/stdlib/*.oven`, `proofoven-eval/src/stdlib/self_hosted.rs:589+` | Algorithms are free functions (`elgamal_encrypt`). `ElGamal.encrypt` is wired to them by a hand-written Rust namespace table (`make_layer1_fn("ElGamal.encrypt")`). |
| Inverse | `x^-1` (`eval.rs:4645` `eval_bin_pow`), `inv(M, p)` (`stdlib/math.rs:1887`, registered in `vm.rs:533` and `stdlib/mod.rs:550,800`) | Works on field/group elements and matrices. Not defined for functions. |
| Hand-written round trips | e.g. `tests/phase01/algorithms/caesar.oven:58` | `property "..." (trials = N):` blocks with `<-$ uniform(T)` sampling. The generated properties in §6 must produce exactly this shape. |
| Inverse certificates | `proofoven-certcheck/src/game_ir.rs:123` `BijectiveSample { fwd_expr, inv_expr, fwd_inv_steps, inv_fwd_steps }` | Phase 10 already replays proofs that `inv(fwd(x)) = x` as `CryptoExpr` rewrite steps. Tier D (§7.4) reuses this format. |
| **[Audit]** Type annotations | `eval.rs:3571-3588` | Only `Byte` is coerced. `Z_26`, `Bits(n)` and aliases are ignored at runtime, and there's no expression typechecker (`typecheck.rs` is lints only). |
| **[Audit]** `oven test` | `roast.rs:1238, 1315` | Runs `parse_file_only` and never lowers, so `TypedIr`-cached `SchemeInfo` isn't available to the runner. |
| **[Audit]** Call binding | `eval.rs:2512-2533` | Missing args become `Unit`; extra and unknown named args are ignored. |
| **[Audit]** `^-1` parsing | parser Pratt table | `f^-1(3)` parses as `f ^ -(1(3))` and passes `check`. |
| **[Audit]** Attributes | `parser.rs:545-603` | Any `@name(...)` is accepted; `@one_way`, `@inverse` and `@allow(<anything>)` are silently ignored today. |
| **[Audit]** LSP | `lsp.rs:478-495` | No `documentSymbol` and no `codeAction` capability. |
| **[Audit]** `oven fmt` | `fmt.rs:23-29, 235-286` | A whitespace normalizer with string heuristics, not a lossless CST printer. |
| **[Audit]** `reversed` | — | No such builtin (needed by the §7.3 loop rule). |

### Bug that blocks everything else: method collision

This test was run against `compiler/target/release/oven test`:

```oven
scheme MyShift:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ (c + k) % 26 | c in pt ]
  fn decrypt(ct: Int[*], k: Int) -> Int[*]:
    [ (c - k + 26) % 26 | c in ct ]

scheme MyRot:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ (c + 1) % 26 | c in pt ]

test "collision":
  assert(MyShift.encrypt([0, 1, 2], 3) == [3, 4, 5])   // FAILS: returns [1, 2, 3] (MyRot's)
```

Bare `encrypt(...)` also resolves at the top level. The only mention of `scheme` in the repo is `scheme Relation` in `docs/guide/04-zkp-and-contracts.md:13`. **[Audit]** It is in prose only: there is no code example and no legacy `: Bound` usage, so nothing depends on the leaked bare names or on the legacy bound form.

---

## 3. Surface Syntax

### 3.1 Declaration

```ebnf
SchemeDecl   ::= Attr* 'scheme' Ident ParamList? ('is' KindName ('+' KindName)*)? Block
SchemeMember ::= FnDecl                                   // fn encrypt(...) -> T: ...
               | Ident ParamList ('->' Type)? Block       // shorthand: encrypt(...) -> T: ...
               | Ident '=' Expr                           // alias / derived: decrypt = encrypt^-1
               | ConstDecl | TypeDecl | TestDecl | PropertyDecl
```

- **Both method styles are allowed** (user decision): `fn encrypt(...)` and the shorthand `encrypt(...) -> T:`. Inside a scheme body, `Ident (` followed by a parameter list and then `->`, `:` or `{` is always a method head. Top-level call statements have no meaning there, so this is unambiguous.
- **Braces and indentation both work**, as elsewhere: `encrypt(x, y) -> T { ... }`.
- **`Ident = Expr`** defines a member from an expression. It's mainly used for `decrypt = encrypt^-1`, but also `encrypt = aes128_encrypt` to wrap an existing free function.
- **The kind is normally omitted** and inferred (§4). When stated, `is` is the **only** keyword: `scheme MyShift is SymEnc:`. It declares a contract: the compiler enforces that kind's requirements (§4.1) as errors, whereas omitting it gives inferred mode with warnings only. `is` is a new contextual keyword, recognised only right after the scheme name or its parameter list, and must stay usable as an identifier everywhere else (see `docs/guide/01-syntax-and-basics.md` §2). No other keyword (`of`, `from`, …) is accepted for the kind. **[Spec 15, D12]** `is` has one more valid position: `claim: <Scheme> is <Notion>` in a theorem.
- **Legacy `: Bound`**: the parser still accepts `scheme X: SymEnc:` because the existing grammar reads it, and treats it the same as `is`. It still holds only strings (`ast.rs` `bounds`). `oven fmt` rewrites it to `is Bound`. Don't document it as the way to write a kind. **[Audit]** No in-repo code uses the legacy form; the `scheme Relation` guide mention is prose only. An unknown kind name, whether in `is Foo` or `: Foo` (e.g. `: PrimeOrderGroup(lambda)`), is `E_SCHEME_UNKNOWN_KIND` with did-you-mean suggestions. It is never silently kept as a contract-less kind.
- **[Audit] Strict member grammar**: a scheme body never falls back to statement parsing. Anything that isn't a §3.1 member is `E_SCHEME_INVALID_MEMBER`. The LHS of `Ident = Expr` must be a bare identifier. A newline terminates a member, so two members on one line is an error. A misspelled member name (`encrpyt`) gets did-you-mean suggestions from the synonym table.
- **[Audit] `^-1` is a postfix operator** (D7): the token sequence `^ - 1` (with no further digit) binds at postfix precedence, so `encrypt^-1(ct, k)` = `(encrypt^-1)(ct, k)` and `x^-1 * y` = `(x^-1) * y`. Ordinary `x ^ -2` keeps Pow semantics.
- **Scheme parameters** (`scheme Shift(n: Nat = 26):`) are already parsed. Their defaults must be bound as constants in every method's scope (§5.1). Instantiating with non-default arguments (`Shift(13).encrypt`) is **deferred**: parse it, but emit `E_SCHEME_INSTANTIATION_UNSUPPORTED` until a later phase. **[Spec 15]** Scheme-typed parameters (`HybridPKE(K: KEM, D: SymEnc)`) are instantiated in spec 15 slice 4. Value parameters stay deferred.

### 3.2 Calls

- `S.method(args)` is the only way to call a method from outside its scheme.
- Inside a method body, an unqualified `sibling(args)` resolves to `S.sibling` first, then to globals.
- `S` is a first-class value (the existing `Map`), so it can be passed to higher-order functions: `fn roundtrip(S, m, k): S.decrypt(S.encrypt(m, k), k)`.

### 3.3 Attributes

| Attribute | On | Meaning |
| :--- | :--- | :--- |
| `@one_way` | scheme or method | Suppresses missing-inverse warnings and makes `^-1` an error |
| `@allow(scheme_missing_inverse)` | scheme / file | Same suppression in the existing `@allow(...)` style |
| `@roles(msg = "pt", key = "k", ct = ["c1", "c2"])` | method | Overrides role inference (§6.2) |
| `@correctness(delta = 2^-128)` | scheme | Makes correctness probabilistic (lattice schemes, §6.3) |
| `@auto_test(trials = 1000)` / `@no_auto_test` | scheme | Sets the trial count for the generated property, or turns it off |
| `@inverse(f)` | free `fn` | Registers this function as the inverse of `f`, for code outside schemes (§7.1) |

**[Audit]** Each of these is an entry in the shared attribute registry (spec 14 J.7-4), with a typed argument schema:
- `@roles`: named args whose values are `Str` or `List[Str]`.
- `@correctness(delta)`: an exact rational constant expression, never `f64`.
- `@auto_test(trials)`: an `Int > 0`.
- `@inverse(f)`: a resolvable function identifier.

Until the step that implements an attribute lands, that attribute is `reserved` and raises `E_UNIMPLEMENTED_ATTR`, never silently ignored. The `@allow` tag set is closed, and `scheme_missing_inverse` is added to it. The trial-count precedence for generated properties is `@auto_test(trials)` › kitchen `exec.property_trials` › default 256.

---

## 4. Scheme Kinds

A kind is an **interface contract**. Two modes:

| Form | Mode | What the compiler does |
| :--- | :--- | :--- |
| `scheme S:` (no `is`) | **Inferred, best-effort** | Infers the kind from method names. Missing partners and shape issues are **warnings**. Correctness properties still run (Step 3). |
| `scheme S is SymEnc:` | **Declared contract** | Enforces the kind's requirements below as **errors** on the scheme. The inferred kind must be compatible with the declared one (see "Declared vs inferred"). The correctness property is mandatory and must pass (at L3, must be proved, Step 7). |

Multiple kinds may be declared: `is SymEnc + Aead`. An AEAD is SymEnc plus extra shared parameters (nonce, AAD), handled by role inference (§6.2).

### 4.1 Built-in kind contracts

Each row lists the required/optional methods, the generated correctness property, and the contract checks (beyond method names) that `typecheck` enforces. "Shared parameter" means a parameter name present in two partner methods, e.g. `key`, `iv`, `nonce`, `aad`.

| Kind | Required | Optional | Contract checks (Error under `is`) | Generated correctness property | `^-1` meaning |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `SymEnc` | `encrypt` (`enc`), `decrypt` (`dec`) | `keygen` (`gen`) | Ciphertext shape lines up (§6.2); **every parameter of `encrypt` other than the message has a same-named, same-typed partner parameter in `decrypt`** (key, nonce, IV, AAD); `decrypt` returns the message type; if `keygen` exists, its return type equals the key parameter's type | `decrypt(encrypt(m, k), k) == m` | `encrypt^-1 == decrypt` (deterministic only) |
| `PKE` | `keygen`, `encrypt`, `decrypt` | — | `keygen` returns a 2-tuple `(pk, sk)`; `encrypt` takes `pk` (the first tuple element's type), `decrypt` takes `sk` (the second's); remaining checks as SymEnc | `(pk, sk) = keygen(); decrypt(sk, encrypt(pk, m)) == m` | **Error**: `^-1` would need `sk`. Tell the user to call `S.decrypt` instead |
| `KEM` | `keygen`, `encapsulate` (`encaps`), `decapsulate` (`decaps`) | — | `decapsulate`'s return type equals the shared-secret type returned by `encapsulate`; `decapsulate` takes `encapsulate`'s ciphertext and `keygen`'s `sk` | `(ct, ss) = encaps(pk); decaps(sk, ct) == ss` | Error |
| `Sig` | `keygen`, `sign`, `verify` | — | `sign` takes `sk`, `verify` takes `pk` (as in PKE); `verify` returns `Bool`; `verify` takes `sign`'s return type as its signature parameter | `verify(pk, m, sign(sk, m)) == true` | Error |
| `MAC` | `tag` (`mac`), `verify` | `keygen` | `verify` returns `Bool` and takes `tag`'s return type; the key parameter is shared | `verify(k, m, tag(k, m)) == true` | Error |
| `Hash` | `hash` | — | Single output; body contains no randomness (`<-$`, `uniform`, `__l0_rand_bytes`) | Deterministic (two calls agree) and fixed output width (when the return type has one) | Error (`@one_way` implied) |
| `Codec` | `encode`, `decode` | — | `decode`'s parameter is `encode`'s return type; `decode` returns `encode`'s input type | `decode(encode(x)) == x` | `encode^-1 == decode` |

"Same-named, same-typed partner parameter" is a **signature-level** check only: it confirms the key is passed to both methods, not that the body reads it. Body-level diagnostics (e.g. "`decrypt` never uses its `k` parameter") are kept as **warnings** even under `is`, listed below.

### 4.2 Classification, inference and declared vs inferred

- **Inference from names** (no `is`): synonyms in parentheses above. PKE vs SymEnc: it's PKE if `keygen` returns a 2-tuple **and** `encrypt`'s key parameter has a different name from `decrypt`'s (`pk` vs `sk`); otherwise SymEnc.
- **Declared vs inferred**: when `is` is written, the method names must still identify the declared kind (or a compatible one). If `is SymEnc` is written but there is no `encrypt`/`decrypt` pair, that is `E_SCHEME_KIND_MISMATCH` (missing required method), reported at the scheme. If the method names infer a different kind, e.g. `is SymEnc` with `sign`/`verify`, that is also `E_SCHEME_KIND_MISMATCH`.
- **Probabilistic**: `encrypt` is probabilistic if its body (transitively) contains `<-$`, `uniform`, or `__l0_rand_bytes`. Probabilistic schemes are still round-trip tested, but `encrypt^-1` is `E_NOT_INVERTIBLE` ("randomized encryption has no functional inverse").
- **Unknown method sets** (e.g. only `prove`/`verify`, as in `scheme Relation`) leave the kind `None`: no warnings, no generated tests, behaviour unchanged. They cannot be declared with `is` (`E_SCHEME_KIND_MISMATCH`).
- **Contract checks are signature-level only.** Use the roles from §6.2 to identify key/message/ciphertext parameters, then compare names and types. A parameter required by the contract but missing from one partner is `E_SCHEME_CONTRACT_MISSING_PARAM` (under `is`) / `W_SCHEME_CONTRACT_MISSING_PARAM` (inferred). A parameter present in both with different types is `E_SCHEME_PARAM_TYPE_MISMATCH` / warning.

### 4.3 Body-level warnings (never errors)

These are heuristics over the method body. They are emitted in both modes (possibly as warnings only) and never block a build:

| Code | Trigger |
| :--- | :--- |
| `W_SCHEME_UNUSED_PARAM` | A required role parameter (key, nonce, ...) is bound in the signature but never referenced in the body (`decrypt` never reads its key) |
| `W_SCHEME_WEAK_KEY_TYPE` | The key role is typed as an unbounded `Int` or `Str` where `keygen` produces a fixed-width `Byte[16]`/`Bits(128)`/`Z(n)` |
| `W_SCHEME_NO_KEYGEN` | SymEnc/MAC with no `keygen` (key comes from outside); informational |
| `W_SCHEME_DETERMINISTIC_ENCRYPT` | SymEnc `encrypt` has no randomness and no nonce/IV parameter; likely ECB-style deterministic encryption (existing `W_BROKEN_PRIMITIVE` still applies to stdlib modes) |

---

## 5. Implementation Steps

Each step should land as its own reviewable change, with tests and docs.

### Step 0 — Scope scheme methods (bug fix, prerequisite)

1. **`proofoven-eval/src/eval.rs` `register_decls` (`:702`)**: register each method under a mangled name `__s<Scheme>__<method>`. This follows the existing `__m<hash>_` import-prefix convention (`eval.rs:1041`). Make sure the import prefixer `prefix_module_defs` (`eval.rs:3245`) and `rewrite_def_refs` still rewrite these names correctly; note that names starting with `__m` are skipped there. Point the scheme `Map` entries at `fn:__s<Scheme>__<method>`. Don't define bare names.
2. **Sibling resolution**: when registering, rewrite unqualified calls inside method bodies that refer to sibling methods (and scheme-local `const`s) to the mangled names. Reuse the `rewrite_def_refs` approach rather than adding a runtime scope chain.
3. **VM**: `vm_fn_ids` is keyed by name (`eval.rs:526`). Check that mangled names compile and get cached like any other function (`vm.rs:2363`, `:2405` strip the `fn:` prefix).
4. **IR**: `proofoven-ir/src/lower.rs:575` must lower methods with the same mangled names, so that typecheck, Big-O, constant-time, LaTeX and the prover see `MyShift.encrypt` and `MyRot.encrypt` as different functions. Give diagnostics and LaTeX the display name `MyShift.encrypt`, never the mangled one.
5. **Scheme parameter defaults**: bind them as constants visible to methods (mirror `TopDecl::Module` param handling, `eval.rs:740`).
6. **Stdlib shadowing**: when a user scheme's name matches a stdlib primitive (`primitives.rs` registry), the user scheme wins inside the file. Emit `W_SCHEME_SHADOWS_STDLIB` instead of `W_LEGACY_PRIMITIVE`/`W_BROKEN_PRIMITIVE` (`typecheck.rs:149`, `primitives.rs:2818`).
7. **Duplicates**: `E_SCHEME_DUPLICATE_METHOD` (including synonym clashes such as `enc` and `encrypt` in the same scheme).
8. **[Audit] Shared mangler**: the `__s<Scheme>__<method>` names (items 1–4) must come from the shared qualified-name mangler (spec 14 J.7-1), which also produces module and import prefixes. Apply the same scoping to `module` bodies, which have the identical collision bug (spec 14 DCL-07). Do the static part of the import rework (DCL-16) in the same change, because `prefix_module_defs`/`rewrite_def_refs` are touched by both.
9. **[Audit] Namespace maps**: build the scheme `Map` (and module maps) with the shared builder (J.7-2), so it exports every member kind: fn, const, type, alias members, nested declarations.
10. **[Audit] `impl` (D1)**: stop lowering and typechecking `impl` bodies (`lower.rs:585-587`), and emit `W_IMPL_IGNORED`.
11. **[Audit] Module params**: `M(args)` gets `E_MODULE_INSTANTIATION_UNSUPPORTED`, mirroring item 5 and `E_SCHEME_INSTANTIATION_UNSUPPORTED`.
12. **[Audit] Duplicates**: item 7 is a specialization of the general duplicate-declaration pass (spec 14 DCL-04). Implement it once.

**Acceptance**: the §2 collision test passes, **and so does the equivalent two-module collision test**. Bare `encrypt(...)` gives an unresolved-name error. **[Audit]** That is a *runtime* error until static name resolution (spec 14 CHK-04) lands, and a static error after it. A file containing `impl` produces no lowered bare-name functions. The full workspace test suite stays green.

### Step 1 — Parser: shorthand methods, member aliases, `is`

- **`parse_scheme_decl` (`parser.rs:1032`)**: parse the scheme body with a dedicated `parse_scheme_member` instead of `parse_top_decl`. It handles the §3.1 rules and falls back to `parse_top_decl` for `fn`/`const`/`type`/`test`/`property`.
- **AST**: either add `TopDecl::SchemeAlias { name, value: Spanned<Expr> }`, or extend `Scheme` with `kinds: Vec<String>` and keep `bounds` for the legacy form. The shorthand method form desugars to an ordinary `TopDecl::Fn`, so nothing downstream changes. Store `is` kinds in `Scheme.kinds`; keep `bounds` only for the legacy `: Bound` form and have analysis treat both as declared kinds (the legacy form is not valid documentation-wise but must not silently lose its kind).
- **Lossless CST / `oven fmt`** (`proofoven-syntax/src/fmt.rs`): keep whichever method style the user wrote. Only rewrite `: Bound` to `is Bound`. **[Audit]** `fmt` is currently a whitespace normalizer, so implement the rewrite as a token/span edit on the lexer stream, not a string replace.
- **[Audit] Postfix `^-1`** (D7) and **`E_CALL_NON_CALLABLE`** (calling a literal is a static error), plus precedence golden tests for `x^-1`, `-x^-1`, `encrypt^-1`, `f^-1(x)`.
- **Editor highlighting**, keeping the 4-way parity from commit `148b41d`. **[Audit]** Add `is` (with its scheme-head position rule), the kind names and shorthand method heads to the **generated keyword/context table** (spec 14 J.7-6). The four files below are generated from it, not edited by hand. The scope assertions and the three checks below still apply:
  - `editors/vscode/syntaxes/oven.tmLanguage.json`, `website/src/lib/oven-highlight.ts`, `editors/neovim/syntax/oven.vim`, `editors/git/ProofOven.sublime-syntax` (bat).
  - Highlight `is` and the kind name only in scheme heads, and shorthand method names as function definitions.
  - Add scope assertions to `editors/test/highlight.test.oven`. Run all three checks:
    ```
    (cd editors/vscode && npm run test:grammar)
    (cd website && bun run test)
    node editors/test/check-vim.mjs
    ```
- **LSP** (`proofoven-cli/src/lsp.rs`): document symbols nest methods under their scheme; hover over `S.encrypt` shows the method signature (and, after Step 5, the derived source for `^-1` members). **[Audit]** The server has no `documentSymbol` capability yet, so add it first.

### Step 2 — Kind inference, partner and shape checks (`proofoven-ir`)

- **New module `proofoven-ir/src/schemes.rs`**:
  - Built-in kind contract tables (§4.1) as data: `fn kind_contract(kind) -> Contract { required: &[(role, &[synonyms])], shared_params: bool, key_ties: ..., returns: ... }`.
  - `fn analyze_scheme(decl) -> SchemeInfo { inferred: Option<Kind>, declared: Vec<Kind>, methods, roles, probabilistic, contract_violations, body_warnings, span }` — runs inference, then, if `declared` is non-empty, the contract checks from §4.1 and sets `strict = true`.
  - Results are cached on `TypedIr` (e.g. `ir.schemes: Vec<SchemeInfo>`) so typecheck, the prover and the CLI share them. **[Audit]** `analyze_scheme` must be a pure function over the AST, so the test runner can call it even before `oven test` lowers (spec 14 G01).
  - **[Audit] Types**: the "same-typed" contract checks compare **canonical** types from the shared TypeExpr canonicalizer (spec 14 J.7-3): alias expansion, `Z_26`≡`Z(26)`, and the `Byte`/`Bits(8)` and `Byte[*]`/`Bytes` rules settled in Wave 2. Never compare raw `TypeExpr` syntax.
  - **[Audit] Randomness**: "probabilistic" and the Hash-kind "no randomness" check use the shared, registry-driven randomness detector (J.7-8). It also covers `bernoulli`, `cbd`, `discrete_gauss`, `laplace`, `choose` and RNG-consuming stdlib calls, not just `<-$`/`uniform`/`__l0_rand_bytes`. The Hash fixed-width check uses the canonical declared return type, not the runtime value kind.
- **Diagnostics**: add them to `typecheck.rs::check_types` as a new numbered pass. **Severity rule**: in inferred mode (no `is`) every contract issue is a Warning; under `is` the same issue is an Error, except body-level ones (§4.3) which are always Warnings. Document all codes in `docs/reference/diagnostics.md` §5 (warnings) and the matching error section.

  | Code | Trigger | Severity |
  | :--- | :--- | :--- |
  | `W_SCHEME_MISSING_DECRYPT` | `encrypt` without `decrypt` (suppressed by `@one_way` / `@allow(scheme_missing_inverse)`) | Warning |
  | `W_SCHEME_MISSING_ENCRYPT` | `decrypt` without `encrypt` | Note |
  | `W_SCHEME_MISSING_VERIFY` | `sign`/`tag` without `verify` | Warning |
  | `W_SCHEME_MISSING_DECAPS` | `encapsulate` without `decapsulate` | Warning |
  | `E_SCHEME_KIND_MISMATCH` | `is K` declared but a required method of `K` is missing, has the wrong arity, or the method names infer a different kind | Error (only possible under `is`) |
  | `E_SCHEME_CONTRACT_MISSING_PARAM` | Under `is`: a contract-required parameter (e.g. the shared key) is absent from one partner; upgrade of `W_SCHEME_CONTRACT_MISSING_PARAM` in inferred mode | Error / Warning |
  | `E_SCHEME_PARAM_TYPE_MISMATCH` | Under `is`: a shared parameter has different types in the two partners (or differs from `keygen`'s type) | Error / Warning (inferred) |
  | `E_SCHEME_SHAPE_MISMATCH` | `encrypt`'s return type doesn't line up with `decrypt`'s ciphertext parameters (after the tuple destructuring rule, §6.2) | Error / Warning (inferred) |
  | `E_SCHEME_ROLE_AMBIGUOUS` | Roles can't be inferred; the repair hint suggests `@roles(...)` or renaming parameters | Error under `is`, Warning (and auto-tests skipped) in inferred mode |
  | `W_SCHEME_UNUSED_PARAM`, `W_SCHEME_WEAK_KEY_TYPE`, `W_SCHEME_NO_KEYGEN`, `W_SCHEME_DETERMINISTIC_ENCRYPT` | Body-level heuristics, §4.3 | Warning always |
  | `W_SCHEME_SHADOWS_STDLIB` | From Step 0 | Warning |
  | `E_SCHEME_DUPLICATE_METHOD` | From Step 0 | Error |
  | `E_SCHEME_INSTANTIATION_UNSUPPORTED` | `S(args).method` (deferred feature) | Error |
  | **[Audit]** `E_SCHEME_UNKNOWN_KIND` | `is Foo` or legacy `: Foo` where `Foo` isn't a known kind | Error |
  | **[Audit]** `E_SCHEME_INVALID_MEMBER` | A scheme-body item that isn't a §3.1 member | Error |
  | **[Audit]** `W_IMPL_IGNORED` | Any `impl` block (D1) | Warning |
  | **[Audit]** `E_MODULE_INSTANTIATION_UNSUPPORTED` | `M(args)` on a parameterized module | Error |

  **[Audit]** Every code is added to the shared diagnostic registry (J.7-5), which generates `docs/reference/diagnostics.md`. Don't hand-edit that file.

- **Free-function hint**: for free `X_encrypt`/`X_decrypt` (or `X_enc`/`X_dec`) pairs, offer an LSP code action **"Group into `scheme X`"**. No warning, because that would bring the suffix false positives back. **[Audit]** The server has no `codeAction` capability yet, so add it first.

### Step 3 — Generated correctness properties (`oven test`)

- **Runner (`proofoven-eval/src/runner.rs::execute_tests`)**: for every scheme with a known kind that isn't `@no_auto_test`, synthesise a `TopDecl::Property` named `"<Scheme>: <Kind> correctness (auto)"`, using the trial count from `@auto_test` (default 256). It appears in the `oven test` table next to the hand-written tests.
- **Input generation, in priority order**:
  1. Call `keygen()` if it exists.
  2. Otherwise `<-$ uniform(T)` from each parameter's declared type (`Z_26[len]`, `Byte[16]`, `Bits(128)`), with lengths drawn the way `caesar.oven:58` does for unsized lists.
  3. If a parameter has no type and no `keygen` covers it, emit `W_SCHEME_ROUNDTRIP_UNTESTABLE` (Note) and skip that scheme.
- **On failure**, report `E_SCHEME_ROUNDTRIP_FAILED` with the seed and the concrete counterexample (`m`, `k`, `ct`, `decrypt` output), so the run can be reproduced with `--seed`.
- **[Audit] Prerequisites and shape rules** (spec 14 G01, G04, G05, G10):
  - `oven test` must lower and typecheck the file first (it currently uses `parse_file_only`).
  - Call binding must be strict: a missing argument is an error, never `Unit`.
  - The generated property **binds every intermediate** (`ct`, `out`) before asserting, because `assert` re-evaluates its operands on failure, and a probabilistic `encrypt` would otherwise report a different `ct`. The counterexample is taken from these bindings.
  - The comparison uses the **strict (type and value) equality** primitive (J.7-7), not today's lax `==`, under which `hex"01" == 1` is true.
  - Inputs are drawn through `uniform(T)` descriptors only (the sampler contract, spec 14 EVL-07). For `Z_n` types they must be ring elements (G03).
- **`@correctness(delta = δ)`**: the property counts failures over N trials and fails only if the observed rate is above `δ + 3·sqrt(δ(1-δ)/N)`. For tiny δ (e.g. 2^-128) that effectively means "zero failures in N trials". Say so in the report rather than claiming δ was measured.
- **`oven bake`** at `L1`+ includes the auto properties in its falsifier stage; at L3 see Step 7.

### Step 4 — Connect scheme kinds to the analyzers

- **`typecheck.rs` `classify_auth_enc_or_sign_call` (`:2484`) and `is_integrity_primitive_name` (`:2533`)**: also look up the owner in `ir.schemes`. A SymEnc/PKE scheme's `encrypt` counts as `AuthCallKind::Encrypt`, a Sig scheme's `sign` as `Sign`, and a MAC or AEAD scheme counts as an integrity primitive. This makes `W_AN_ENC_WITHOUT_MAC` and the related lints fire correctly on user schemes.
- **`proofoven-prover/src/infoflow.rs`**: treat a SymEnc/PKE `encrypt` output as a blinded value, like builtin encryption, so it doesn't raise `E_INFOFLOW_SECRET_LEAK`.
- **`proofoven-cryptanalysis`**: `proto_falsify.rs:46` already reads `TopDecl::Scheme { name, params }`. Pass `SchemeInfo` along so detectors can key off the kind rather than name strings, AND fix two multi-scheme / notion-gating bugs:
  - **Qualified per-scheme method dispatch (fixes multi-scheme `encrypt` name-clash):** When a file declares multiple schemes that each define `encrypt` (e.g., a broken Caesar scheme and a broken Vigenere scheme in the same file), `proto_falsify.rs` currently resolves targets by bare name `encrypt`, causing `EvalSession::resolve_callable_for_host` to treat the name as ambiguous and attack neither scheme (baking both as `◌ PROOFED`). Dispatch every detector per-scheme using the scheme's canonical qualified method name (`<Scheme>.encrypt` / `<Mod>.<Scheme>.encrypt`) so every scheme in a multi-scheme file is independently attacked and verified, with a multi-scheme regression test (broken Caesar + broken Vigenere in one file must report both witnesses and burn).
  - **`claim: X is SPRP` gating on `BlockCipher`:** Wire `std.notions.SPRP` / `claim: X is SPRP` into `bake.rs` claim-gating and `proto_falsify.rs` so a 3-round Feistel (`scheme F3 is BlockCipher`) burns under `claim: F3 is SPRP` (chosen-ciphertext strong-PRP distinguisher) while remaining valid under plain `claim: F3 is PRP`.
  - **Strict notion resolution & no implicit `is <Kind>` security claims:**
    - Resolve every notion name `N` in `claim: S is N` against `std.notions` (and declared `game` notions in scope); reject unknown notions (e.g., `claim: ShiftCipher is NOT_A_NOTION`) with a registered error `E_PROVER_UNKNOWN_NOTION` (parallel to `E_PROVER_UNKNOWN_ASSUMPTION`).
    - Stop deriving an implicit default security claim from `scheme S is <Kind>` alone: `is <Kind>` enforces the scheme contract and round-trip correctness properties, while `claim: S is N` is the sole way to state a scheme security notion for claim-gated `oven bake`. Update `docs/guide/05-proofs-and-baking.md` §5.2 to match.
    - **Require explicit security headers on `protocol` claims (`extract_security_claims` in `bake.rs`):** Only extract a security claim from a `protocol` declaration when it states at least one security header (`threat`, `realizes`, `assuming`, or `requires`). A bare `protocol P:` without security headers (and with no `theorem` referencing it) is an executable message-flow description with no stated claim, so `oven bake` returns `○ NO CLAIMS` + `W_UNCLAIMED_ATTACK_FOUND` (pointing to `oven attack`) instead of `🔥 BURNT`. Audit benchmark/test fixtures (e.g., `b10_ecdsa_nonce_reuse.oven`) to ensure every protocol intended to burn declares an explicit `threat:` header.
  - **Eliminate substring-based security estimation; resolve assumption arguments to real declarations (`estimator.rs`, `prover.rs`, `bake.rs`, `estimate.rs`):**
    - **Resolve assumption arguments (`PRP(X)`, `PRF(F)`, `DDH(G)`, etc.):** Resolve `X` against the single stdlib primitive registry (`primitives.rs`), declared `algebra`s, or in-scope `scheme`/`fn`/`stub`/functor-parameter declarations. Unknown argument names emit a registered error (`E_PROVER_UNKNOWN_ASSUMPTION_ARG`).
    - **Delete ALL `.contains(...)` heuristic branches** in `estimator.rs` (`estimate_symmetric`, `classify_and_estimate_assumption`, `is_shor_broken_assumption`) and `prover.rs` (including the `"hmac"` substring check) and key strictly on the **resolved assumption family ID** + **resolved stdlib primitive/algebra ID** + call-graph transitive dependencies:
      - Catalogued stdlib primitives (`AES128`, `AES256`, `DES`, `Curve.P256`, `MLKEM768`, etc.) take their exact catalogued bit-security, `key_bits`, and broken/quantum status by ID, never by substring.
      - User-defined `fn`/`scheme` arguments emit `W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE`, transitively inherit any broken/weak stdlib primitives they call (so a renamed `DES` wrapper called `SuperCipher_AES256` is still rated broken/56-bit DES!), and never earn an unconditional `✓ MEETS TARGET`.
    - **Honest verdict/estimate wording (`bake.rs`, `estimate.rs`):** Whenever an estimate relies on admitted hops or unverified user-defined primitives, print `conditional on <unverified assumption(s)>` instead of `✓ MEETS TARGET`.
    - **Mandatory adversarial rename regression suite:** (1) `CodesignAES` (real AES-128 wrapper containing `"des"`) must NOT be downgraded to 56-bit DES; (2) `MyAES128` / `Totally_Secure_AES256_Trust_Me` (XOR body) must NOT be rated 128b/256b AES or `✓ MEETS TARGET`; (3) renamed DES wrapper calling `DES` must still be caught as 56-bit/broken; (4) `assuming PRP(DoesNotExist)` must fail closed with `E_PROVER_UNKNOWN_ASSUMPTION_ARG`.
  - **Keyspace-aware security bounds & generic/structural attack detectors (closes Spec 04 §399):**
    - **Type-derived keyspace `log2|K|`:** Compute effective keyspace bit-length from `keygen() -> T` (or the scheme's key parameter type: `Bits(n)`, `Byte[n]`, `Z(q)`, `Bool`, tuples).
    - **Monotonic estimator cap (`proofoven-prover/src/estimator.rs`):** Cap symmetric/scheme estimates by `min(assumption_bits, log2|K|)` classically and `min(assumption_quantum_bits, log2|K| / 2)` under `--quantum` (Grover). Keyspace size can ONLY lower an estimate, never raise it (so AES-128 with a `Bits(16)` key reports `16.0 b` classical / `8.0 b` quantum and fails a 128-bit target).
    - **Generic bounded brute-force detector (`proto_falsify.rs`, `BRK-22`):** When `|K| <= 2^20` (within a bounded step budget), run evaluator-backed exhaustive key search against 2 known `(pt, ct)` pairs and re-verify on a fresh 3rd plaintext (catches single-byte XOR, 16-bit-key AES wrappers, and any small-key cipher regardless of structure). When `2^20 < |K| < 2^lambda`, emit `W_SMALL_KEYSPACE` (`log2|K| < lambda`).
    - **Structural attacks for large-keyspace weak ciphers:** Add O(1) linear/affine/XOR-key known-plaintext recovery (`BRK-23`, breaking e.g. 64-bit additive shift `pt + k mod 2^64` or fixed-key XOR regardless of keyspace size) and monoalphabetic substitution frequency/hill-climbing analysis (`BRK-24` in `classical.rs`, breaking the `26! ~= 2^88` substitution cipher).
  - **Fix `Byte[n]` vs `Bytes` auto-correctness comparison (`proofoven-eval/src/runner.rs`):** Ensure `uniform(Byte[n])` generates `Value::Bytes` (matching `AES128.decrypt` / `Bytes` returns) so valid `SymEnc` wrappers around stdlib byte-slice primitives do not suffer false-positive `E_SCHEME_ROUNDTRIP_FAILED` (`List` vs `Bytes` mismatch). (Note: `AES128.encrypt` argument-order normalization to key-first lands in Step 8b / Wave 8.)

### Step 5 — Function inverses, tiers A + B (§7.1, §7.2)

- **Values**: `f^-1` on a function value, and `inv(f)` / `inv(f, wrt = "pt")`. Extend `eval_bin_pow` (`eval.rs:4645`) for the case `function ^ -1`, and make the `inv` builtin (`stdlib/math.rs:1887`) dispatch on its argument: matrix gives the existing behaviour, function gives an inverse.
- **Representation**: add a tag such as `BuiltinFn("inv:<target>")`, or a new `Value::Inverse { target, wrt, table: Option<Arc<..>> }`. Whichever you choose, it must survive `rewrite_def_refs` during import prefixing. **[Audit]** It also needs a distinct canonical set/map key: today every closure hashes to `"<closure>"` (spec 14 EVL-04).
- **[Audit] `inv` overloads**: `inv(M, p)` (matrix), `inv(f)` (function), `x^-1`, and `mod_inv(a, p)` (Int) are documented in one dispatch table. Fix the `inv(M, 0)` / `det(M, 0)` modulus-zero panic (spec 14 STD-07) in this step. Tier B tabulation relies on correct sbox tables and arity (spec 14 DCL-12, DCL-13), which must land first.
- **Static resolution**: when `f` is statically known (a scheme member alias or a free function), resolve `^-1` in `lower.rs` so typecheck sees the inverse's real signature. The return type is the `wrt` parameter's type, and the `wrt` parameter's type becomes the original return type.
- **Errors**: `E_NOT_INVERTIBLE` (always with a reason: PKE/KEM/Sig/Hash kind, probabilistic, not injective together with two inputs that collide, outside the supported subset together with the offending statement's span) and `E_INVERSE_NOT_FOUND`.

### Step 6 — Derived inverses, tier C (§7.3)

- **New module** (suggested `proofoven-ir/src/invert.rs`): `fn derive_inverse(f: &FnDecl, wrt: &str, ctx) -> Result<FnDecl, NotInvertible>`. It transforms the AST into a real `.oven` function, so the derived inverse can be shown, formatted, typechecked, exported to LaTeX and lowered to Lean like hand-written code.
- **`oven compile --show-derived`**, plus LSP hover, prints the derived source.
- **Every derived inverse is also round-trip tested by Step 3**, so a bug in the deriver can't go unnoticed below L3.
- **[Audit] Prerequisites** (spec 14 §J.3). The §7.3 rules assume semantics that aren't well-defined today:
  - Consistent div/mod pairing (EVL-09).
  - Explicit bit vs byte slicing (EVL-10): the current length heuristic would make `a || b` inversion wrong.
  - Width-bounded shift and rotate (EVL-15): rotating an `Int` truncates it to u64 today.
  - Lazy ranges (EVL-16), `chunks` validation (STD-10), and `GF` degree validation (STD-11).
  - Typed `Z(n)`/`Word(w)` arithmetic (CHK-03).
  - A new lazy `reversed(range)` builtin, which doesn't exist yet.

### Step 7 — L3 certificates, tier D (§7.4)

> **Implementation status (2026-12-29):** supported hand-written `SymEnc`/`BlockCipher`/`Codec` shapes are discharged by `CoreV3Correct` certificates (`tests/phase11_wave7`, `verify-cert --both`); PKE/KEM/MAC/Sig lowering and per-step derived-inverse L3 lemmas remain explicit extension points.

> **[Audit] Gate:** Step 7 may not start until spec 14 PRF-01, PRF-16, PRF-17, PRF-18, PRF-19 and PRF-22 are closed. Today an unproved L3 theorem with declared games bakes `✓ BAKED summed=0`, and unproved lemmas are trusted as zero-loss. The V2 bridge fabricates games, evidence and bounds. `LeanWitnessV2 { live_verified: true }` is accepted offline. Bound algebra uses `f64`. Under those conditions an "unproved → `E_L3_ADMIT_FORBIDDEN`" rule would not hold. The `BijectiveSample` evidence for derived inverses must come **only from the deriver's output**, never from V2-bridge synthesis.
>
> **[Spec 15] Second gate:** Step 7 also waits for spec 15 G-S1. Closing the PRF items doesn't make a certificate *mean* anything: "a game returning 1 ≈ₛ a game returning 0" passes live Lean today (spec 15 `mf01`). The deriver's per-step inverse lemmas are therefore emitted as Core steps (uniform translation / bijection) that carry Lean soundness lemmas, inside the V3 certificate. The `CryptoExpr` step-chain format below is replaced by that.

- **At `level L3`**, every scheme with a known kind must have its correctness property **proved**, not just tested:
  - For hand-written `decrypt`: emit a `lemma <Scheme>_correct` obligation into the Lean certificate (`proofoven-lean-bridge/src/emit.rs::emit_lean_certificate`). Leaving it unproved is `E_L3_ADMIT_FORBIDDEN`, consistent with existing rigor gates.
  - For derived `decrypt`: the deriver writes one inverse lemma per rewrite step (§7.3 table), as `CryptoExpr` step chains in the existing `BijectiveSample { fwd_inv_steps, inv_fwd_steps }` format (`proofoven-certcheck/src/game_ir.rs:123`). Both `proofoven-certcheck` and live Lean replay them. Any rule without a matching kernel rewrite in the `CryptoExpr` table (`proofoven-certcheck/src/crypto_expr.rs` and its `proofoven-lean-bridge` mirror) must first be added there, with its soundness lemma, in both places.

### Step 8 — Migrate the self-hosted stdlib

- **Rewrite** `proofoven-eval/stdlib/*.oven` free-function families as schemes: `scheme ElGamal:`, `scheme Paillier:`, `scheme RSA_OAEP:`, `scheme AES_CTR:` and so on. Keep the old free names (`elgamal_encrypt`) as one-line compatibility aliases.
- **Generate** the hand-written namespace tables in `self_hosted.rs` (`elgamal_namespace`, `aes_ctr_namespace`, ...) from the scheme declarations, or reduce them to a lookup of the scheme `Map`.
- **Parity**: `compiler/crates/proofoven-eval/tests/phase8_self_hosted_parity_tests.rs` must stay bit-exact for outputs **and** errors.
- **[Audit] Canonical implementation**: after migration the `.oven` scheme declarations are **canonical**. The namespace tables are generated from them, the Rust reference implementations become `#[cfg(test)]` parity oracles only, and both use the single primitive registry (spec 14 STD-27, STD-29). Stdlib aliases (`Ascon.seal`, `ROM`, `push`/`append`, …) become `Ident = Expr` members recorded in one generated alias table (STD-28).
- **[Audit] No behaviour changes in Step 8.** Layer-1 bug fixes found by the audit land **after** Step 8, on the single implementation, with the parity baseline updated intentionally: `to_bytes_*` validation, `xor_bytes` length check, `chunks`/`pad_10star`, RSA minimum size, TLP `phi_n`, `Shamir.reconstruct([])`, `ThresholdExp` threshold (STD-08/09/10/13/18/19/24).
- **Known role case — ElGamal**: `encrypt(pk, m) -> (c1, c2)` and `decrypt(sk, c1, c2, max_m)`. Tuple destructuring lines up `(c1, c2)`, but `max_m` is a parameter only `decrypt` has and has no default, so role inference reports it as ambiguous. Fix it with either `max_m: Int = 2^16` (check this matches the Rust baseline's behaviour) or `@roles(ct = ["c1", "c2"])`. **[Audit, D2]** ElGamal is **moved to Step 8b**, because its `keygen` returns `(sk, pk)` and would violate the PKE contract's `(pk, sk)` tuple rule.

### Step 8b — Stdlib API normalization (new, from the audit; D2)

- **Argument order**: key first for every secret-key API (spec 14 STD-25). That changes `AES128.encrypt(pt, key)`, `AES_CTR/CFB/OFB.encrypt(data, key, iv)` and `SPECK`/`AES_CMAC` as needed, so all match `AES_GCM.encrypt(key, nonce, aad, pt)`. Old orders are accepted for one release behind `W_DEPRECATED_ARG_ORDER` shims.
  - **[Spec 15 review] That shim only works when the reordered parameters have different types.** `AES128.encrypt(pt, key)` takes two `Byte[16]` values, so no runtime check can tell which order a caller meant. The repo already has both: `parser_tests.rs:518` calls it pt-first, and `phase4a_cli_tests.rs:350` calls it key-first, which today silently computes the wrong thing.
  - For same-typed APIs (AES128/256, SPECK, AES_CMAC, CTR/CFB/OFB), the deprecation release makes **positional calls an error** (`E_AMBIGUOUS_ARG_ORDER`, with a fix-it to `key=`/`pt=` named arguments). The `arg-order-8b` codemod rewrites every in-repo call site to named arguments, based on its *current* meaning. Key-first positional calls become legal one release later. `W_DEPRECATED_ARG_ORDER` remains for APIs whose parameter types differ (spec 14 STD-25).
- **`keygen -> (pk, sk)`** for every PKE/KEM/Sig scheme (STD-26). Migrate `scheme ElGamal` here, together with the unknown-curve fix (STD-15).
- **Alias deprecations** (STD-28): each removed alias warns for one release first.
- **Parity**: update `phase8_self_hosted_parity_tests.rs` baselines intentionally, and list every changed signature in the commit message and in `docs/stdlib/README.md`.
- **Role inference (§6.2)** is unchanged; it still handles user schemes in any order. Update the §6.2 example text to the new stdlib orders.

### Step 9 — Docs, roadmap, website

> **Implementation status (2026-12-29):** Schemes docs, `is` position rules, exact precedence docs + golden parser tests, roadmap status, `scheme` playground preset/WASM doctest, stdlib Layer-1 label corrections, and spec 13/14/15 bookkeeping are delivered; remaining audit decisions are listed in spec 14 §J.8.

- **`docs/guide/02-functions-and-pipelines.md`**: new section "Schemes", covering declaration, method styles, inferred vs `is` contract kinds and their requirements table, body-level warnings, auto-tests and `^-1`.
- **`docs/guide/01-syntax-and-basics.md` §2**: add `is` to the contextual keyword list (recognised only in scheme heads and, per spec 15 D12, in `claim: S is N`).
- **`docs/reference/diagnostics.md`**: all new codes. **[Audit]** It is generated from the diagnostic registry, not hand-written.
- **[Audit] Precedence (D3)**: correct the precedence tables in guide 01 and `specs/01-language-and-ir/grammar-and-proof-dsl.md` to match the parser, including the postfix `^-1` row.
- **`docs/stdlib/README.md`**: note that stdlib schemes are ordinary `scheme` declarations.
- **`specs/ROADMAP.md`**: add a Phase 11 entry pointing here.
- **Website playground examples**, if any exist for Caesar or AES.
- **[Audit] Sync sweep (spec 14 §K):** Step 9 is not done until the spec 14 §K.5 docs and website checklists pass and the corpus harness (K.3-1) is green on every corpus. In particular:
  - A `scheme` preset is added to `website/src/lib/playground-presets.ts` and doctested against the WASM build.
  - `is` and the kind names are added to the generated keyword and highlight data (`keyword-reference.ts`, `oven-highlight.ts`, the editor grammars).
  - `lib/stdlib-sources.ts` embeds the canonical Step 8 scheme sources, and its "L3 Certified" label is verified or corrected.
  - The `scheme-is` (Steps 3–4) and Step 8b codemods have been run over tests, benchmarks, Rust inline sources, docs and website snippets.
  - Benchmark and correctness-suite results are regenerated, never hand-edited.

---

## 6. Correctness Property Generation

### 6.1 Shape per kind
See the §4 table. The generated property has the same AST as a hand-written `property` block. Example for SymEnc:

```oven
property "MyShift: SymEnc correctness (auto)" (trials = 256):
  k   = MyShift.keygen()             // or k <-$ uniform(<key type>)
  pt  <-$ uniform(<msg type>)
  ct  = MyShift.encrypt(pt, k)       // [Audit] bind intermediates: assert re-evaluates on failure
  out = MyShift.decrypt(ct, k)
  assert(__strict_eq(out, pt), "MyShift round-trip failed")   // [Audit] strict type+value equality (J.7-7)
```

The counterexample in `E_SCHEME_ROUNDTRIP_FAILED` reports the bound `k`, `pt`, `ct` and `out`. `__strict_eq` is an internal name: once spec 14 EVL-05 makes `==` strict, the generated code uses `==`.

### 6.2 Role inference (keep inference independent of argument order)

After Phase 11 Step 8b the stdlib secret-key APIs are normalized key-first (`AES128.encrypt(key, pt)`, `AES_CTR.encrypt(key, iv, data)`, `AES_GCM.encrypt(key, nonce, aad, pt)`, and `ElGamal.encrypt(pk, m)` with `keygen -> (pk, sk)`), while user schemes may still declare parameters in any order. Roles for both stdlib and user schemes are therefore inferred **by aligning parameter names between partner methods**:

1. **Shared context**: parameters with the same name in `encrypt` and `decrypt` (`key`, `k`, `iv`, `nonce`, `aad`) are passed unchanged.
2. **PKE keys**: the key parameter is the one named `pk` in `encrypt` and `sk` in `decrypt` (or matched to `keygen`'s tuple positions 0 and 1).
3. **Message**: the single remaining parameter of `encrypt`.
4. **Ciphertext**: the remaining parameters of `decrypt`, **excluding those with defaults**. Either one parameter whose type equals `encrypt`'s return type, or several that destructure `encrypt`'s tuple return in order (the ElGamal `(c1, c2)` case).
5. **AEAD**: if `encrypt` returns `(ct, tag)` and `decrypt` takes `ct, tag`, rule 4's destructuring handles it.
6. **Explicit override**: `@roles(...)` beats inference. Anything else is `E_SCHEME_ROLE_AMBIGUOUS`.

The same rules decide `wrt` for `encrypt^-1` inside a scheme, and the derived function's parameter list (the message parameter replaced by the ciphertext parameter, in the same position).

### 6.3 Probabilistic correctness
`@correctness(delta = ...)` as described in Step 3. Without it, any single failure fails the property.

---

## 7. Function Inverse Tiers

### 7.1 Tier A — lookup
- **Inside a scheme**: for deterministic SymEnc/Codec, `encrypt^-1` is `decrypt` and vice versa.
- **Free functions**: `@inverse(f)` registers a pair, and `f^-1` resolves to it.
- **Error cases**: PKE/KEM/Sig/MAC/Hash kinds and probabilistic `encrypt` give `E_NOT_INVERTIBLE` with a kind-specific reason (e.g. "public-key encryption: inverting needs `sk`; call `S.decrypt(sk, ct)`").
- **Default `wrt` outside schemes** is the first parameter; `inv(f, wrt = "name")` overrides it.

### 7.2 Tier B — finite-domain tabulation
If the `wrt` parameter's type is finite and small (`Byte`, `Bits(n ≤ 16)`, `Z(n)` with `n ≤ 2^16`, `sbox` domains):
- Enumerate the domain, check the function is injective, and build the inverse table. If it isn't injective: `E_NOT_INVERTIBLE` showing two inputs with the same output.
- For keyed functions, tabulate lazily per key value and cache by key.
- This covers S-boxes (e.g. `sbox(x: Byte)` in the AES guide example) and is the fallback Tier C uses for table lookups.

### 7.3 Tier C — static derivation over the reversible subset
**Dependency split**: separate the statements that depend on the `wrt` parameter (the *data path*) from those that don't (the *context*, e.g. `rks = expand_key(key)`). Context statements are copied unchanged; the data path is inverted statement by statement, in reverse order.

| Forward construct | Inverse | Conditions |
| :--- | :--- | :--- |
| `y = x xor e` | `x = y xor e` | `e` doesn't depend on `x` |
| `y = x + e` / `x - e` | `x = y - e` / `y + e` | Typed ring/word/field (`Z(n)`, `Word(w)`, `GF`). **On plain `Int`, `(x + e) % n` is rejected** with a hint to type `x` as `Z(n)` (it's only a bijection on `0..n`) |
| `y = x * u` | `x = y * u^-1` | `u` is a unit: a non-zero field constant, or a ring element with a checked inverse |
| `y = x <<< r` / `>>> r`, `rotl`/`rotr` | the opposite rotation | `r` doesn't depend on `x` |
| `y = T[x]`, `sbox(x)` | Tier B inverse table | Finite domain, injective |
| `y = M * x` | `x = inv(M) * y` | `M` is constant or context, and invertible (check `det`) |
| `y = x^e` in a group of known order `q` | `x = y^(e^-1 mod q)` | `gcd(e, q) = 1`, `e` doesn't depend on `x` (e.g. Poseidon `x^7`) |
| `x \|> f \|> g` | `y \|> g^-1 \|> f^-1` | Each stage invertible |
| `[ f(c) \| c in xs ]`, `xs.map(f)`, `map2d`, `map_deep` | the same construct with `f^-1` | `f` invertible elementwise |
| Index permutation `[ s[π(i)] \| i in 0..n ]` (e.g. `shift_rows`) | `[ t[π⁻¹(i)] \| i ]` | `π` evaluated on the finite index domain and checked to be a bijection |
| `chunks`/`flatten`/`reshape`, `a \|\| b` with known widths | `flatten`/`chunks`/`reshape`, slicing | Widths known statically |
| `(l, r) = (r, l xor F(r, k))` (Feistel) | `(l, r) = (r xor F(l, k), l)` | `F` reads only values known at that point; `F` itself **need not** be invertible |
| `for i in a..b: body` | `for i in reversed(a..b): body^-1` | Fixed bounds; body invertible; loop-carried context (round keys) indexed by `i` |
| Straight-line `let` sequences | reverse order, each inverted | — |

**Rejected**, with `E_NOT_INVERTIBLE` and a span: hashes and other non-injective builtins, `%` on `Int`, truncating slices, `<-$`/randomness, `while`/`loop`, branches that depend on the data path, calls to functions with no known or derivable inverse, and mutating shared state.

**Acceptance corpus**: derive and round-trip-test the inverses of:
- `aes128_encrypt` from `docs/guide/02-functions-and-pipelines.md` (must decrypt the FIPS 197 Appendix B vector)
- Caesar over `Z_26`, Vigenère, affine (unit multiply), Hill (matrix)
- A toy Feistel with a non-invertible round function
- `shift_rows` / `mix_cols`

Each should match the hand-written decryptions already in `tests/phase01/` and `tests/phase02_ergonomics/` on their KATs.

### 7.4 Tier D — L3 certification
See Step 7. Each row of the §7.3 table maps to one `CryptoExpr` inverse lemma, e.g. `xor_cancel: (x xor e) xor e = x`, `add_sub_cancel`, `mul_unit_cancel`, `rot_cancel`, `mat_inv_cancel`, `table_inv_cancel` (checked by exhaustive evaluation over the finite domain), `feistel_round_cancel`, `loop_reverse_cancel`. A derived inverse is accepted at L3 only if both `proofoven-certcheck` and live Lean replay the composed chain.

---

## 8. Test Plan

New test directory: `tests/phase11_schemes/`. Rust tests go next to each crate.

| Area | Tests |
| :--- | :--- |
| Step 0 scoping | The §2 collision case; sibling calls; scheme `const`s; a scheme imported from another module (prefixed names); VM and tree-walker give identical results; the `scheme Relation` guide example unchanged |
| Parser / fmt | Both method styles, braces and indentation; `decrypt = encrypt^-1`; `is K + K2`; kind omitted and inferred; legacy `: Bound`; `of`/`from` rejected as kind keywords; `is` still usable as an identifier outside scheme heads; lossless fmt round trip |
| Kinds and diagnostics | One positive and one negative `.oven` file per diagnostic code in §5 Step 2; golden JSON/SARIF output. Contract tests: same broken SymEnc without `is` yields Warnings only, with `is SymEnc` yields Errors; missing shared key/nonce/IV, type mismatch, `keygen` tuple vs `pk`/`sk`, `verify` not returning `Bool`; body-level warnings (`W_SCHEME_UNUSED_PARAM`, `W_SCHEME_WEAK_KEY_TYPE`) stay Warnings under `is` |
| Auto-properties | Each kind passes when correct. **Mutants**: an off-by-one `decrypt`, a `verify` that always returns true for the wrong key, a non-deterministic `hash`. All must be caught, with a reproducible seed and counterexample. The δ-tolerance logic is tested on a lattice toy |
| Analyzer integration | A user SymEnc scheme in a protocol without a MAC raises `W_AN_ENC_WITHOUT_MAC`; adding a user MAC scheme clears it; info-flow treats user `encrypt` output as blinded |
| Inverses A/B | Lookup; PKE/Hash/probabilistic rejection messages; S-box tabulation; non-injective function reports two colliding inputs |
| Inverses C | The §7.3 acceptance corpus. **Soundness mutants**: a deriver that inverts `+` as `+`, or forgets to reverse loop order, must be caught by the auto round-trip (L1) **and** rejected by certcheck and Lean (L3) |
| Stdlib migration | `phase8_self_hosted_parity_tests.rs` stays bit-exact; old free names keep working |
| Editors | `editors/test/highlight.test.oven` assertions pass in all three checkers |
| **[Audit]** Strictness | `E_SCHEME_INVALID_MEMBER` (stray statement in a scheme body, two members on one line); `E_SCHEME_UNKNOWN_KIND` (`is Foo`, `: PrimeOrderGroup(lambda)`); unknown or reserved attributes (`E_UNIMPLEMENTED_ATTR`); `@auto_test(trials = 0)` rejected; `@correctness(delta = …)` evaluated exactly |
| **[Audit]** Parsing | `f^-1(x)` = `(f^-1)(x)`; `x^-1 * y`; `-x^-1`; `x ^ -2` stays Pow; calling a literal is `E_CALL_NON_CALLABLE` |
| **[Audit]** Scoping | The two-module collision test; nested module/scheme access; a file with `impl` produces `W_IMPL_IGNORED` and no lowered bare names |
| **[Audit]** Auto-property robustness | A `decrypt` returning `Bytes` where `Int` was expected fails (strict equality); a probabilistic `encrypt`'s counterexample matches the failing trial; a missing key argument is a binding error, not `Unit` |
| **[Audit]** Step 8b | Deprecated-order shims warn and still work; `ElGamal.keygen` returns `(pk, sk)`; the parity baseline diff matches the documented signature changes |

**Commands**: `cargo test --workspace` (run from `compiler/`), `compiler/target/release/oven test tests/phase11_schemes/`, plus the three editor checks above.

---

## 9. Open Questions (resolve with the user before or while implementing)

1. **Scheme instantiation** (`Shift(13).encrypt`): deferred here. Is it wanted in this phase?
2. **Stdlib migration scope** (Step 8): all of Layer 1, or only the encryption families first?
3. **Tier C scope**: is the AES acceptance target required for this phase, or can Tier C ship with the classical ciphers and Feistel first?

*(Resolved: the kind is inferred from method names, or declared with `is` as an enforced contract; no other keyword is accepted.)*

*(Resolved 2026-12-28, from the spec 14 integration: D1 `impl` stops being lowered and warns; D2 API normalization in Step 8b, with ElGamal migrating there; D3 the parser's precedence is canonical; D5 keep `lemma`/`sbox` and implement `type` aliases; D6 no `0^lambda`; D7 postfix `^-1`.)*

4. **[Audit] Type equivalence rules** for the contract checks (spec 14 G12): is `Byte` ≡ `Bits(8)`, and is `Byte[*]` ≡ `Bytes`? Settle these in Wave 2, before Step 2.
