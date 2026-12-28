# Phase 11 — First-Class `scheme` Bundles, Auto-Correctness & Function Inverses (`f^-1`)

> **Status:** Planned (not started). Written as a hand-off for an implementing agent.
> **Working tree note:** at the time of writing, `main` carries large uncommitted Phase 10 changes (`specs/12-phase10-proof-certificate-v2/`, `proofoven-certcheck` V2, Lean `GameIr`). Do **not** revert or reformat them. Work on a branch, and rebase once Phase 10 lands.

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

ct = MyShift.encrypt(pt, k)
assert(MyShift.decrypt(ct, k) == pt)
```

The compiler then:

1. **Infers the scheme kind** (SymEnc, PKE, KEM, Sig, MAC, Hash, Codec) from its method names. An explicit `is Kind` annotation is optional.
2. **Warns about missing partners**, e.g. `encrypt` with no `decrypt` gives `W_SCHEME_MISSING_DECRYPT`. This replaces the earlier idea of matching `_enc`/`_dec` name suffixes on free functions, which produced false positives (`frost_group_commitment_enc`, `tt_decrypt`).
3. **Checks shapes** between partner methods: what `encrypt` returns must be what `decrypt` takes as its ciphertext.
4. **Generates a correctness property per kind** (e.g. decrypting an encryption returns the message) and runs it in `oven test`.
5. **Feeds scheme kinds into the existing analyzers** (info-flow, Abadi–Needham), so user schemes count as encryption or signing like the builtins do.
6. **Supports function inverses**: `f^-1` / `inv(f)`, in four tiers (lookup → finite tabulation → static derivation → L3 certificate).

### Non-goals
- **No generic `Enc(f, x)` / `Dec(f, x)` wrapper.** `S.encrypt(...)` already says what it is. Also, a bare `Enc(...)` already means abstract encryption in `typecheck.rs` (`classify_auth_enc_or_sign_call`, around line 2484) and in Phase 10 `GameIr` (`proofoven-certcheck/src/hop_v2.rs:314`). Don't overload it.
- **No changes to `impl`.** It parses (`parser.rs:1082`) but does nothing at runtime. With `is Kind`, `impl` isn't needed for this feature. Leave it alone.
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

Bare `encrypt(...)` also resolves at the top level. The only existing `scheme` usage in the repo is `scheme Relation` in `docs/guide/04-zkp-and-contracts.md`, and nothing depends on the leaked bare names.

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
- **`is` is a new contextual keyword**, recognised only right after the scheme name or its parameter list. It must stay usable as an identifier everywhere else (see `docs/guide/01-syntax-and-basics.md` §2). Alternatives considered:
  - `from` reads as derivation or import, so it's misleading.
  - `of` (`scheme MyShift of SymEnc`) is acceptable but reads less naturally.
  - The existing `scheme X: Bound` form needs a double colon (`scheme X: SymEnc:`).

  Keep parsing the old `: Bound` form for compatibility and treat it the same as `is`. `oven fmt` rewrites it to `is`.
- **Scheme parameters** (`scheme Shift(n: Nat = 26):`) are already parsed. Their defaults must be bound as constants in every method's scope (§5.1). Instantiating with non-default arguments (`Shift(13).encrypt`) is **deferred**: parse it, but emit `E_SCHEME_INSTANTIATION_UNSUPPORTED` until a later phase.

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

---

## 4. Scheme Kinds

The kind is inferred from method names (synonyms in parentheses). If `is Kind` is present, the inferred and declared kinds must agree, otherwise emit `E_SCHEME_KIND_MISMATCH`. A scheme can satisfy several kinds; an AEAD is SymEnc plus extra shared parameters, which role inference handles.

| Kind | Required | Optional | Generated correctness property | `^-1` meaning |
| :--- | :--- | :--- | :--- | :--- |
| `SymEnc` | `encrypt` (`enc`), `decrypt` (`dec`) | `keygen` (`gen`) | `decrypt(encrypt(m, k), k) == m` | `encrypt^-1 == decrypt` (deterministic only) |
| `PKE` | `keygen` returning a 2-tuple, `encrypt`, `decrypt` | — | `(pk, sk) = keygen(); decrypt(sk, encrypt(pk, m)) == m` | **Error**: `^-1` would need `sk`. Tell the user to call `S.decrypt` instead |
| `KEM` | `keygen`, `encapsulate` (`encaps`), `decapsulate` (`decaps`) | — | `(ct, ss) = encaps(pk); decaps(sk, ct) == ss` | Error |
| `Sig` | `keygen`, `sign`, `verify` | — | `verify(pk, m, sign(sk, m)) == true` | Error |
| `MAC` | `tag` (`mac`), `verify` | `keygen` | `verify(k, m, tag(k, m)) == true` | Error |
| `Hash` | `hash` | — | Deterministic (two calls agree) and fixed output width (when the return type has one) | Error (`@one_way` implied) |
| `Codec` | `encode`, `decode` | — | `decode(encode(x)) == x` | `encode^-1 == decode` |

**Classification rules:**
- **PKE vs SymEnc**: it's PKE if `keygen` returns a 2-tuple **and** `encrypt`'s key parameter has a different name from `decrypt`'s (`pk` vs `sk`). Otherwise SymEnc.
- **Probabilistic**: `encrypt` is probabilistic if its body (transitively) contains `<-$`, `uniform`, or `__l0_rand_bytes`. Probabilistic schemes are still round-trip tested, but `encrypt^-1` is `E_NOT_INVERTIBLE` ("randomized encryption has no functional inverse").
- **Unknown method sets** (e.g. only `prove`/`verify`, as in `scheme Relation`) leave the kind `None`: no warnings, no generated tests, behaviour unchanged.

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

**Acceptance**: the §2 collision test passes; bare `encrypt(...)` gives an unresolved-name error; `scheme Relation` in the ZKP guide still works; the full workspace test suite stays green.

### Step 1 — Parser: shorthand methods, member aliases, `is`

- **`parse_scheme_decl` (`parser.rs:1032`)**: parse the scheme body with a dedicated `parse_scheme_member` instead of `parse_top_decl`. It handles the §3.1 rules and falls back to `parse_top_decl` for `fn`/`const`/`type`/`test`/`property`.
- **AST**: either add `TopDecl::SchemeAlias { name, value: Spanned<Expr> }`, or extend `Scheme` with `kinds: Vec<String>` and keep `bounds` for the legacy form. The shorthand method form desugars to an ordinary `TopDecl::Fn`, so nothing downstream changes.
- **Lossless CST / `oven fmt`** (`proofoven-syntax/src/fmt.rs`): keep whichever method style the user wrote. Only rewrite `: Bound` to `is Bound`.
- **Editor highlighting**, keeping the 4-way parity from commit `148b41d`:
  - `editors/vscode/syntaxes/oven.tmLanguage.json`, `website/src/lib/oven-highlight.ts`, `editors/neovim/syntax/oven.vim`, `editors/git/ProofOven.sublime-syntax` (bat).
  - Highlight `is` and the kind name only in scheme heads, and shorthand method names as function definitions.
  - Add scope assertions to `editors/test/highlight.test.oven`. Run all three checks:
    ```
    (cd editors/vscode && npm run test:grammar)
    (cd website && bun run test)
    node editors/test/check-vim.mjs
    ```
- **LSP** (`proofoven-cli/src/lsp.rs`): document symbols nest methods under their scheme; hover over `S.encrypt` shows the method signature (and, after Step 5, the derived source for `^-1` members).

### Step 2 — Kind inference, partner and shape checks (`proofoven-ir`)

- **New module `proofoven-ir/src/schemes.rs`**:
  - `fn classify_scheme(decl) -> SchemeInfo { kinds, methods, roles, probabilistic, span }`.
  - Results are cached on `TypedIr` (e.g. `ir.schemes: Vec<SchemeInfo>`) so typecheck, the prover and the CLI share them.
- **Diagnostics**: add them to `typecheck.rs::check_types` as a new numbered pass, and document them in `docs/reference/diagnostics.md` §5 (warnings) and the matching error section.

  | Code | Severity | Trigger |
  | :--- | :--- | :--- |
  | `W_SCHEME_MISSING_DECRYPT` | Warning | `encrypt` without `decrypt` (suppressed by `@one_way` / `@allow(scheme_missing_inverse)`) |
  | `W_SCHEME_MISSING_ENCRYPT` | Note | `decrypt` without `encrypt` |
  | `W_SCHEME_MISSING_VERIFY` | Warning | `sign`/`tag` without `verify` |
  | `W_SCHEME_MISSING_DECAPS` | Warning | `encapsulate` without `decapsulate` |
  | `E_SCHEME_KIND_MISMATCH` | Error | Declared `is K` but the required methods of `K` are missing or have the wrong arity |
  | `E_SCHEME_SHAPE_MISMATCH` | Error | `encrypt`'s return type doesn't line up with `decrypt`'s ciphertext parameters (after the tuple destructuring rule, §6.2) |
  | `E_SCHEME_ROLE_AMBIGUOUS` | Error | Roles can't be inferred; the repair hint suggests `@roles(...)` or renaming parameters |
  | `W_SCHEME_SHADOWS_STDLIB` | Warning | From Step 0 |
  | `E_SCHEME_DUPLICATE_METHOD` | Error | From Step 0 |
  | `E_SCHEME_INSTANTIATION_UNSUPPORTED` | Error | `S(args).method` (deferred feature) |

- **Free-function hint**: for free `X_encrypt`/`X_decrypt` (or `X_enc`/`X_dec`) pairs, offer an LSP code action **"Group into `scheme X`"**. No warning, because that would bring the suffix false positives back.

### Step 3 — Generated correctness properties (`oven test`)

- **Runner (`proofoven-eval/src/runner.rs::execute_tests`)**: for every scheme with a known kind that isn't `@no_auto_test`, synthesise a `TopDecl::Property` named `"<Scheme>: <Kind> correctness (auto)"`, using the trial count from `@auto_test` (default 256). It appears in the `oven test` table next to the hand-written tests.
- **Input generation, in priority order**:
  1. Call `keygen()` if it exists.
  2. Otherwise `<-$ uniform(T)` from each parameter's declared type (`Z_26[len]`, `Byte[16]`, `Bits(128)`), with lengths drawn the way `caesar.oven:58` does for unsized lists.
  3. If a parameter has no type and no `keygen` covers it, emit `W_SCHEME_ROUNDTRIP_UNTESTABLE` (Note) and skip that scheme.
- **On failure**, report `E_SCHEME_ROUNDTRIP_FAILED` with the seed and the concrete counterexample (`m`, `k`, `ct`, `decrypt` output), so the run can be reproduced with `--seed`.
- **`@correctness(delta = δ)`**: the property counts failures over N trials and fails only if the observed rate is above `δ + 3·sqrt(δ(1-δ)/N)`. For tiny δ (e.g. 2^-128) that effectively means "zero failures in N trials". Say so in the report rather than claiming δ was measured.
- **`oven bake`** at `L1`+ includes the auto properties in its falsifier stage; at L3 see Step 7.

### Step 4 — Connect scheme kinds to the analyzers

- **`typecheck.rs` `classify_auth_enc_or_sign_call` (`:2484`) and `is_integrity_primitive_name` (`:2533`)**: also look up the owner in `ir.schemes`. A SymEnc/PKE scheme's `encrypt` counts as `AuthCallKind::Encrypt`, a Sig scheme's `sign` as `Sign`, and a MAC or AEAD scheme counts as an integrity primitive. This makes `W_AN_ENC_WITHOUT_MAC` and the related lints fire correctly on user schemes.
- **`proofoven-prover/src/infoflow.rs`**: treat a SymEnc/PKE `encrypt` output as a blinded value, like builtin encryption, so it doesn't raise `E_INFOFLOW_SECRET_LEAK`.
- **`proofoven-cryptanalysis`**: `proto_falsify.rs:46` already reads `TopDecl::Scheme { name, params }`. Pass `SchemeInfo` along so detectors can key off the kind rather than name strings.

### Step 5 — Function inverses, tiers A + B (§7.1, §7.2)

- **Values**: `f^-1` on a function value, and `inv(f)` / `inv(f, wrt = "pt")`. Extend `eval_bin_pow` (`eval.rs:4645`) for the case `function ^ -1`, and make the `inv` builtin (`stdlib/math.rs:1887`) dispatch on its argument: matrix gives the existing behaviour, function gives an inverse.
- **Representation**: add a tag such as `BuiltinFn("inv:<target>")`, or a new `Value::Inverse { target, wrt, table: Option<Arc<..>> }`. Whichever you choose, it must survive `rewrite_def_refs` during import prefixing.
- **Static resolution**: when `f` is statically known (a scheme member alias or a free function), resolve `^-1` in `lower.rs` so typecheck sees the inverse's real signature. The return type is the `wrt` parameter's type, and the `wrt` parameter's type becomes the original return type.
- **Errors**: `E_NOT_INVERTIBLE` (always with a reason: PKE/KEM/Sig/Hash kind, probabilistic, not injective together with two inputs that collide, outside the supported subset together with the offending statement's span) and `E_INVERSE_NOT_FOUND`.

### Step 6 — Derived inverses, tier C (§7.3)

- **New module** (suggested `proofoven-ir/src/invert.rs`): `fn derive_inverse(f: &FnDecl, wrt: &str, ctx) -> Result<FnDecl, NotInvertible>`. It transforms the AST into a real `.oven` function, so the derived inverse can be shown, formatted, typechecked, exported to LaTeX and lowered to Lean like hand-written code.
- **`oven compile --show-derived`**, plus LSP hover, prints the derived source.
- **Every derived inverse is also round-trip tested by Step 3**, so a bug in the deriver can't go unnoticed below L3.

### Step 7 — L3 certificates, tier D (§7.4)

- **At `level L3`**, every scheme with a known kind must have its correctness property **proved**, not just tested:
  - For hand-written `decrypt`: emit a `lemma <Scheme>_correct` obligation into the Lean certificate (`proofoven-lean-bridge/src/emit.rs::emit_lean_certificate`). Leaving it unproved is `E_L3_ADMIT_FORBIDDEN`, consistent with existing rigor gates.
  - For derived `decrypt`: the deriver writes one inverse lemma per rewrite step (§7.3 table), as `CryptoExpr` step chains in the existing `BijectiveSample { fwd_inv_steps, inv_fwd_steps }` format (`proofoven-certcheck/src/game_ir.rs:123`). Both `proofoven-certcheck` and live Lean replay them. Any rule without a matching kernel rewrite in the `CryptoExpr` table (`proofoven-certcheck/src/crypto_expr.rs` and its `proofoven-lean-bridge` mirror) must first be added there, with its soundness lemma, in both places.

### Step 8 — Migrate the self-hosted stdlib

- **Rewrite** `proofoven-eval/stdlib/*.oven` free-function families as schemes: `scheme ElGamal:`, `scheme Paillier:`, `scheme RSA_OAEP:`, `scheme AES_CTR:` and so on. Keep the old free names (`elgamal_encrypt`) as one-line compatibility aliases.
- **Generate** the hand-written namespace tables in `self_hosted.rs` (`elgamal_namespace`, `aes_ctr_namespace`, ...) from the scheme declarations, or reduce them to a lookup of the scheme `Map`.
- **Parity**: `compiler/crates/proofoven-eval/tests/phase8_self_hosted_parity_tests.rs` must stay bit-exact for outputs **and** errors.
- **Known role case — ElGamal**: `encrypt(pk, m) -> (c1, c2)` and `decrypt(sk, c1, c2, max_m)`. Tuple destructuring lines up `(c1, c2)`, but `max_m` is a parameter only `decrypt` has and has no default, so role inference reports it as ambiguous. Fix it with either `max_m: Int = 2^16` (check this matches the Rust baseline's behaviour) or `@roles(ct = ["c1", "c2"])`.

### Step 9 — Docs, roadmap, website

- **`docs/guide/02-functions-and-pipelines.md`**: new section "Schemes", covering declaration, method styles, kinds, auto-tests and `^-1`.
- **`docs/guide/01-syntax-and-basics.md` §2**: add `is` to the contextual keyword list.
- **`docs/reference/diagnostics.md`**: all new codes.
- **`docs/stdlib/README.md`**: note that stdlib schemes are ordinary `scheme` declarations.
- **`specs/ROADMAP.md`**: add a Phase 11 entry pointing here.
- **Website playground examples**, if any exist for Caesar or AES.

---

## 6. Correctness Property Generation

### 6.1 Shape per kind
See the §4 table. The generated property has the same AST as a hand-written `property` block. Example for SymEnc:

```oven
property "MyShift: SymEnc correctness (auto)" (trials = 256):
  k  = MyShift.keygen()              // or k <-$ uniform(<key type>)
  pt <-$ uniform(<msg type>)
  assert(MyShift.decrypt(MyShift.encrypt(pt, k), k) == pt, "MyShift round-trip failed")
```

### 6.2 Role inference (argument order is inconsistent across builtins, so don't assume one)

Builtins disagree today: `AES128.encrypt(pt, key)`, `AES_GCM.encrypt(key, nonce, aad, pt)`, `ElGamal.encrypt(pk, m)`. Roles are therefore inferred **by aligning parameter names between partner methods**:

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
| Parser / fmt | Both method styles, braces and indentation; `decrypt = encrypt^-1`; `is K + K2`; legacy `: Bound`; `is` still usable as an identifier outside scheme heads; lossless fmt round trip |
| Kinds and diagnostics | One positive and one negative `.oven` file per diagnostic code in §5 Step 2; golden JSON/SARIF output |
| Auto-properties | Each kind passes when correct. **Mutants**: an off-by-one `decrypt`, a `verify` that always returns true for the wrong key, a non-deterministic `hash`. All must be caught, with a reproducible seed and counterexample. The δ-tolerance logic is tested on a lattice toy |
| Analyzer integration | A user SymEnc scheme in a protocol without a MAC raises `W_AN_ENC_WITHOUT_MAC`; adding a user MAC scheme clears it; info-flow treats user `encrypt` output as blinded |
| Inverses A/B | Lookup; PKE/Hash/probabilistic rejection messages; S-box tabulation; non-injective function reports two colliding inputs |
| Inverses C | The §7.3 acceptance corpus. **Soundness mutants**: a deriver that inverts `+` as `+`, or forgets to reverse loop order, must be caught by the auto round-trip (L1) **and** rejected by certcheck and Lean (L3) |
| Stdlib migration | `phase8_self_hosted_parity_tests.rs` stays bit-exact; old free names keep working |
| Editors | `editors/test/highlight.test.oven` assertions pass in all three checkers |

**Commands**: `cargo test --workspace` (run from `compiler/`), `compiler/target/release/oven test tests/phase11_schemes/`, plus the three editor checks above.

---

## 9. Open Questions (resolve with the user before or while implementing)

1. **Kind keyword**: this plan uses `is`. The user also floated `of`/`from` and plain inference. Inference is always on; `is` is optional. Confirm the keyword before Step 1 ships highlighting changes.
2. **Scheme instantiation** (`Shift(13).encrypt`): deferred here. Is it wanted in this phase?
3. **Stdlib migration scope** (Step 8): all of Layer 1, or only the encryption families first?
4. **Tier C scope**: is the AES acceptance target required for this phase, or can Tier C ship with the classical ciphers and Feistel first?
