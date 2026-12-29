# 02 — Functions & Pipelines

ProofOven treats cryptographic functions, closures, dataflow pipelines, and collection transforms as **first-class standalone primitives**. You never need to wrap a cipher, mathematical algorithm, or statistical experiment inside a `protocol` block just to run or test it.

For the complete standard library reference with standardized Security & Industry Profile Cards, see the [Standard Library](../stdlib/README.md).

---

## 1. Named Functions (`fn`) & Arrow Closures (`=>`)

Named functions use `fn`, while anonymous functions — both multi-argument and curried — use the `=>` arrow syntax:

```oven
fn rotl32(x: Word(32), n: Nat) -> Word(32):
  x <<< n

// Single-argument and multi-argument arrow functions
double = (x) => x * 2
mask   = (x, k) => x xor k

// Curried arrow functions (returns a specialized function)
make_caesar = (k) => (pt) => [ (c + k) % 26 | c in pt ]
rot13       = make_caesar(13)

// Block-bodied closure
feistel_round = (F) => (l, r, rk) => {
  new_l = r
  new_r = l xor F(r, rk)
  return (new_l, new_r)
}

// Higher-order function accepting a closure as round function F
fn feistel_encrypt(rounds: Nat, F, block: (Bits(64), Bits(64)), keys: Bits(64)[*]) -> (Bits(64), Bits(64)):
  (l, r) = block
  for i in 0..rounds:
    (l, r) = (r, l xor F(r, keys[i]))
  return (l, r)
```

Functions may also carry optional effect rows (`! Prob`, `! Abort`, `! Quantum`) and structured cost annotations (`@ Cost { time: O(n), rounds: O(1) }`), though both are inferred automatically when omitted. `@ Cost` accepts a braced list of closed axes (`time`, `rounds`, `queries`, `space`, `comm_bits`) with one expression each; malformed annotations, unknown axes, and duplicate axes are parse errors. Root `secparam` declarations and `secparam` parameters require an explicit default value (`secparam lambda = 128`), and duplicate `secparam` declarations or parameter names emit `E_DUPLICATE_DECL`.

---

## 2. Dataflow Pipe Chains (`|>`)

The left-associative pipe operator `|>` feeds the left-hand expression as the first argument to the right-hand call or callable, keeping multi-stage cipher rounds and transcript transforms readable left-to-right:

```oven fragment
fn double(x: Int) -> Int: x * 2
fn mix(x: Int, a: Int, b: Int) -> Int: x * a + b

// `x |> f`       desugars to `f(x)`
// `x |> g(a, b)` desugars to `g(x, a, b)`
// `x |> xor(k)`  desugars to `x xor k` (supports scalars, 1D byte lists, and 2D states)
val = 5 |> double |> mix(3, 4) |> xor(0x0f)

// Round pipeline on a 4x4 cipher state
st = st.map(sbox) |> shift_rows |> mix_cols |> xor(rks[r])
```

---

## 3. Auto-Broadcasting `.map(f)`, `map2d`, `map_deep` & Shape Helpers

Cipher states and matrix pipelines frequently alternate between per-cell operations (`sbox`), per-column/per-row operations (`mix_col`), and full-state XORs (`AddRoundKey`). ProofOven makes these zero-boilerplate:

- **`xs.map(f)`**:
  - On a 1D list/byte array, applies `f` to every element.
  - On a 2D state `st`, **auto-broadcasts** scalar-parameter functions across every cell (`st.map(sbox)`), while applying list/column-parameter functions per inner row/column (`st.map(mix_col)`).
- **`map2d(mat, f)`**: Explicitly maps `f` over every cell of a 2D matrix.
- **`map_deep(xs, f)`**: Maps `f` recursively over nested lists of arbitrary depth.
- **`chunks(xs, n)` / `reshape(xs, rows, cols)` / `flatten(xss)`**: Pack flat byte arrays into 2D states/matrices and flatten back.
- **`rotl(xs, k)` / `rotr(xs, k)`**: Cyclic left/right rotation on lists, byte arrays, or width-aware `Byte` values.
- **Elementwise `xor`**: `a xor b` and `a |> xor(b)` apply elementwise across 1D lists, byte arrays, and 2D matrices/states.

### Built-In Collection Helpers, Conversions & Value Methods

| Category | Built-Ins & Methods | Notes |
| :--- | :--- | :--- |
| **Higher-Order & Iteration** | `map(xs, f)`, `filter(xs, pred)`, `fold(xs, init, f)`, `zip(a, b)`, `range(end)` / `range(start, end, step?)` | Left fold `fold(xs, init, (acc, x) => ...)` works with named `fn`s and arrow closures |
| **Ordering & Aggregation** | `sort(xs)`, `reverse(xs)`, `reversed(xs)`, `sum(xs)`, `prod(xs)`, `min(xs)`, `max(xs)`, `len(x)` | `sort` sorts integers, floats, or strings ascending; `reverse`/`reversed` work on lists, bytes, and strings; `reversed(range)` returns a lazy reversed range iterator |
| **Map Inspection** | `keys(m)`, `values(m)` | Returns non-internal map keys or values as a list |
| **Type Conversions** | `int(x)`, `float(x)`, `str(x)`, `bytes(x)`, `list(x)`, `set(x)`, `Byte(x)` | `int("0xff")` parses decimal or hex strings; `set(xs)` deduplicates iterables |
| **Value Methods & Properties** | `xs.map(f)`, `x.len` / `x.len()`, `x.to_hex` / `x.to_hex()`, `tup.0` / `tup.1`, `L.lll()`, `L.bkz(20)`, `L.basis`, `L.rank`, `L.dim` | `.to_hex` works on `Bytes`, `Str`, and elliptic-curve points (`P256`, `Ristretto255`, `BLS12_381`); `.len` works on `List`, `Bytes`, `Str`, `Tuple`, and `Map`; `std.lattice.Lattice` exposes reduction, SVP/CVP, and sampling methods plus `v in L` and basis-independent `L1 == L2` |

```oven
test "Collection helpers, conversions, and built-in methods":
  nums = [4, 1, 3, 2]
  assert(sort(nums) == [1, 2, 3, 4])
  assert(fold(nums, 0, (acc, x) => acc + x) == 10)
  assert(int("42") == 42 and str(42) == "42" and float(3) == 3.0)
  assert(hex"deadbeef".to_hex() == "deadbeef" and hex"deadbeef".len() == 4)
```

### End-to-End Pipeline Example: Algebraic AES-128 Encryption

Combining `field F = GF(2^8, ...)`, `Matrix(F, ...)`, width-aware `Byte` + `<<<`, `chunks`/`flatten`/`rotl`, auto-broadcasting `.map(sbox)`, `|>`, `|> xor(...)`, and `hex"..."` expresses full NIST FIPS 197 AES-128 encryption in ~26 lines without hardcoded S-box tables:

```oven
field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)
const MDS = Matrix(F, [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]])

fn sbox(x: Byte) -> Byte:
  fx = F(x)
  b = Byte(if fx == F(0) then F(0) else fx^-1)
  b xor (b <<< 1) xor (b <<< 2) xor (b <<< 3) xor (b <<< 4) xor 0x63

fn shift_rows(s: Byte[4][4]) -> Byte[4][4]:
  [ [ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4 ]

fn mix_col(col: Byte[4]) -> Byte[4]:
  MDS * col

fn mix_cols(st: Byte[4][4]) -> Byte[4][4]:
  st.map(mix_col)

fn expand_key(key: Byte[16]) -> Byte[4][4][11]:
  w = chunks(key, 4)
  for i in 4..44:
    t = w[i - 1]
    if i % 4 == 0:
      t = rotl(t, 1).map(sbox)
      t[0] xor= Byte(F(2)^(i / 4 - 1))
    w[i] = w[i - 4] xor t
  chunks(w, 4)

fn aes128_encrypt(pt: Byte[16], key: Byte[16]) -> Byte[16]:
  rks = expand_key(key)
  st = chunks(pt, 4) |> xor(rks[0])
  for r in 1..10:
    st = st.map(sbox) |> shift_rows |> mix_cols |> xor(rks[r])
  st.map(sbox) |> shift_rows |> xor(rks[10]) |> flatten

test "FIPS 197 Appendix B":
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  ct  = hex"3925841d 02dc09fb dc118597 196a0b32"
  assert(aes128_encrypt(pt, key) == ct)
```

---

## 4. Direct Invocation (`oven eval` & `oven repl`)

Any `fn`, arrow closure, `zk_tx`, or `protocol` can be called directly from the command line or interactively in the REPL without writing a `scenario`:

```bash
# Evaluate an expression against a file
oven eval caesar.oven 'Alpha26.decode(caesar_enc(Alpha26("ATTACKATDAWN"), 7))'

# Sample random values inline with `<-$` (deterministic seed or live OS entropy)
oven eval aes128.oven 'aes128_encrypt(hex"00112233445566778899aabbccddeeff", <-$ uniform(Bits(128)))' --seed 0x42
oven eval aes128.oven 'aes128_encrypt(hex"00112233445566778899aabbccddeeff", <-$ uniform(Bits(128)))' --seed os

# Launch interactive REPL
oven repl math_demo.oven
```

Inside `oven repl`:

```text
oven> make_shift = (k) => (s) => Alpha26.decode([ (c + k) % 26 | c in Alpha26(s) ])
oven> make_shift(3)("HELLO")
"KHOOR"
oven> k <-$ uniform(Bits(128))
oven> :time aes128_encrypt(pt, k)
oven> :bigo feistel_encrypt
oven> :bake
```

---

## 5. Schemes (`scheme`)

A `scheme` groups the algorithms of one construction under a single name. You call its methods the same way you call stdlib primitives (`AES_GCM.encrypt(...)`).

> **Stdlib argument order (Phase 11 Step 8b):** stdlib secret-key primitives use key-first argument order — for example `AES128.encrypt(key, pt)`, `AES_CTR.encrypt(key, iv, data)`, and `ElGamal.keygen() -> (pk, sk)`. Named arguments (`key = ...`, `pt = ...`, `iv = ...`, `data = ...`) are accepted everywhere. During the deprecation release, positional calls to APIs whose reordered parameters share a type are rejected with `E_AMBIGUOUS_ARG_ORDER`; rewrite them to named arguments with `python3 scripts/codemod_step8b.py --rule arg-order-8b`. Alias spellings such as `ROM`, `diff`, and `Ascon.seal` remain callable for one release and emit `W_DEPRECATED_ATTR`.

```oven
level L1

scheme MyShift is SymEnc:
  keygen() -> Z_26:
    k <-$ uniform(Z_26)
    return k
  fn shift(c: Z_26, k: Z_26) -> Z_26:
    return c + k
  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    [ shift(c, k) | c in pt ]
  fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
    [ c - k | c in ct ]
  add = shift                         // alias member

test "shift round trip":
  k = MyShift.keygen()
  pt = [Z_26(0), Z_26(5), Z_26(25)]
  assert(MyShift.decrypt(MyShift.encrypt(pt, k), k) == pt)
  assert(MyShift.add(Z_26(1), Z_26(2)) == MyShift.shift(Z_26(1), Z_26(2)))
```

**Members.** A scheme body may contain:
- methods, written either as `fn name(...)` or in the shorthand `name(...) -> T:` form (braces work too);
- alias members `name = expr`, where the left side is a bare identifier;
- `const`, `type`, `test` and `property` declarations.

Anything else, such as a `protocol` or a bare expression, is `E_SCHEME_INVALID_MEMBER`. Each member goes on its own line, or is separated with `;`. A method alias may also be a derived inverse such as `decrypt = encrypt^-1`.

**Scoping.** Methods are scoped to their scheme. `MyShift.encrypt` and `MyRot.encrypt` are different functions, and a bare `encrypt(...)` outside the scheme is `E_NAME_UNDEFINED`. Inside a method, an unqualified call to a sibling (`helper(x)`) resolves to the same scheme first. Modules follow the same rule, so `M1.helper` and `M2.helper` never collide, and every member kind (functions, constants, types, structs, enums, sboxes, nested modules and schemes) is reachable through the qualified name (`Outer.Inner.get()`). Schemes are values, so you can pass them to functions: `fn roundtrip(S, m, k): S.decrypt(S.encrypt(m, k), k)`.

**Parameters.** Parameter defaults (`n: Nat = 26`) are visible inside every method. Instantiating with other values (`MyShift(13).encrypt`) is not supported yet and reports `E_SCHEME_INSTANTIATION_UNSUPPORTED`. Parameterized modules (`M(128)`) report `E_MODULE_INSTANTIATION_UNSUPPORTED`. Scheme-typed (functor) parameters are supported for generic composition: `scheme HybridPKE(K: KEM, D: SymEnc) is PKE:` can be instantiated with declared schemes (`HybridPKE(MLKEM, AES_GCM)`); wrong arity reports `E_SCHEME_FUNCTOR_ARITY`.

**Kinds & contracts.** `is Kind` declares what the scheme is. The known kinds are `SymEnc` (aliases `Aead`/`AEAD`, also combinable as `is SymEnc + Aead`), `PKE`, `KEM`, `Sig`, `MAC`, `Hash`, `Codec` and `BlockCipher`. An unknown name is `E_SCHEME_UNKNOWN_KIND`, with a suggestion for near misses. The older `scheme X: SymEnc:` form still parses, and `oven fmt` rewrites it to `is` (legacy `: Bound` remains non-strict for compatibility). `is` is only a keyword right after a scheme head (and in `claim: S is Notion`), so you can still use it as a variable name.

| Kind | Required methods (synonyms) | Optional | Contract checks & generated correctness property | Applicable notions |
| :--- | :--- | :--- | :--- | :--- |
| `SymEnc` | `encrypt` (`enc`), `decrypt` (`dec`) | `keygen` (`gen`) | Every non-message `encrypt` parameter has a same-named, canonical-type-equivalent partner in `decrypt`; ciphertext shape lines up (including tuple `(ct, tag)` destructuring); `decrypt` returns the message type; if `keygen` exists its return type matches the key. Auto-test: `decrypt(encrypt(m, k), k) == m`. | `IND_CPA`, `IND_CCA2` |
| `PKE` | `keygen`, `encrypt` (`enc`), `decrypt` (`dec`) | — | `keygen` returns `(pk, sk)`; `encrypt` takes `pk`; `decrypt` takes `sk`; remaining SymEnc shape/shared-parameter checks apply. Auto-test: `(pk, sk) = keygen(); decrypt(sk, encrypt(pk, m)) == m`. | `IND_CPA`, `IND_CCA2`, `OW_CPA` |
| `KEM` | `keygen`, `encapsulate` (`encaps`), `decapsulate` (`decaps`) | — | `keygen` returns `(pk, sk)`; `encapsulate` returns `(ct, ss)`; `decapsulate` takes `(sk, ct)` and returns the shared-secret type. Auto-test: `(ct, ss) = encapsulate(pk); decapsulate(sk, ct) == ss`. | `KEM_IND_CPA`, `KEM_IND_CCA` |
| `Sig` | `keygen`, `sign`, `verify` | — | `keygen` returns `(pk, sk)`; `sign` takes `sk`; `verify` takes `pk` and returns `Bool`, consuming `sign`'s return type as its signature parameter. Auto-test: `verify(pk, m, sign(sk, m)) == true`. | `EUF_CMA`, `sUF_CMA` |
| `MAC` | `tag` (`mac`), `verify` | `keygen` (`gen`) | Shared key parameter; `verify` returns `Bool` and takes `tag`'s return type. Auto-test: `verify(k, m, tag(k, m)) == true`. | `EUF_CMA`, `sUF_CMA` |
| `Hash` | `hash` | — | Must be deterministic (no direct or transitive `<-$`/sampler calls) with one canonical output type. Auto-test: repeated calls agree and output width is fixed when statically known. | `CR` |
| `Codec` | `encode`, `decode` | — | `decode` takes `encode`'s output type and returns `encode`'s input type. Auto-test: `decode(encode(x)) == x`. | — |
| `BlockCipher` | `encrypt` (`enc`), `decrypt` (`dec`) | `keygen` (`gen`) | Same shared-parameter and ciphertext-shape checks as `SymEnc`; deterministic permutations are expected (no deterministic-encryption warning). Auto-test: round-trip decryption. | `PRP`, `SPRP` |

- **Inferred vs declared contracts:** Omitting `is` infers the kind from method names and reports missing partners or parameter/type/shape/role issues as warnings (`W_SCHEME_MISSING_DECRYPT`, `W_SCHEME_MISSING_ENCRYPT`, `W_SCHEME_MISSING_VERIFY`, `W_SCHEME_MISSING_DECAPS`, `W_SCHEME_CONTRACT_MISSING_PARAM`, `W_SCHEME_CONTRACT_TYPE_MISMATCH`, `W_SCHEME_SHAPE_MISMATCH`, `W_SCHEME_ROLE_AMBIGUOUS`). Declaring `is Kind` upgrades the same checks to errors (`E_SCHEME_KIND_MISMATCH` for missing/incompatible methods, `E_SCHEME_CONTRACT_MISSING_PARAM`, `E_SCHEME_CONTRACT_TYPE_MISMATCH`, `E_SCHEME_SHAPE_MISMATCH`, `E_SCHEME_ROLE_AMBIGUOUS`) using canonical type equivalence (`Z_26` = `Z(26)`, `Byte` = `Bits(8)`, `Byte[*]` = `Bytes`, expanded `type` aliases). A declaration whose method names infer an incompatible kind (for example `is SymEnc` with `sign`/`verify`) is `E_SCHEME_KIND_MISMATCH`; unknown method sets such as `scheme Relation` leave the kind unset. `@roles(msg = "...", ct = ["c1", "c2"])` overrides parameter role inference, and `@one_way` or `@allow(scheme_missing_inverse)` suppresses missing-inverse warnings.
- **Body-level warnings (never errors):** `W_SCHEME_UNUSED_PARAM` (a required role parameter such as `k` is never referenced in the body), `W_SCHEME_WEAK_KEY_TYPE` (key parameter is unbounded `Int`/`Str` while `keygen` yields a fixed-width type), `W_SCHEME_NO_KEYGEN` (SymEnc/MAC without `keygen`), and `W_SCHEME_DETERMINISTIC_ENCRYPT` (SymEnc `encrypt` has no randomness and no `nonce`/`iv`/`aad` parameter; not emitted for `BlockCipher`).

**Explicit security claims (`claim: S is N`).** `scheme S is Kind:` is a structural and correctness contract only; it does **not** imply a security notion or make `oven bake` award a verdict. To claim a security notion, add a theorem or lemma with `claim: S is Notion`:

```oven
level L1

scheme ShiftCipher is SymEnc:
  keygen() -> Z_26:
    k <-$ uniform(Z_26)
    return k
  encrypt(pt: Z_26, k: Z_26) -> Z_26:
    return pt + k
  decrypt(ct: Z_26, k: Z_26) -> Z_26:
    return ct - k

theorem shift_ind_cpa
  claim: ShiftCipher is IND_CPA
  bound: 1
```

- `N` resolves against the `std.notions` registry and declared `game` notions; unknown notions report `E_PROVER_UNKNOWN_NOTION` with did-you-mean suggestions. `S` must resolve to a declared scheme in scope, otherwise `E_PROVER_UNBOUND_GAME`.
- Registered v1 notions include `IND_CPA`, `Sym_IND_CPA`, `IND_CCA2`, `OW_CPA`, `EUF_CMA`, `sUF_CMA`, `PRF`, `PRP`, `SPRP`, `CR`, `KEM_IND_CPA`, `KEM_IND_CCA`, `Hiding`, and `Binding`. `BlockCipher` admits `PRP` or `SPRP` (e.g. a 3-round Feistel can burn under `claim: F3 is SPRP` via the chosen-ciphertext probe while remaining valid for `PRP`).
- A file containing only scheme declarations and no theorem claim, security-header protocol, or `zk_tx` contract returns `○ NO CLAIMS` (`W_BAKE_NO_CLAIMS`); if `oven bake` finds an attack on an unclaimed scheme it warns `W_UNCLAIMED_ATTACK_FOUND` and points to `oven attack` rather than reporting a vacuous pass or burn. A failing round-trip correctness check still fails with `E_SCHEME_ROUNDTRIP_FAILED` (`🔥 BURNT`).

**Auto-generated correctness properties.** `oven test` (and `oven bake` at L1+) automatically synthesises and runs a round-trip property for every testable scheme:
- properties bind intermediates (`ct = S.encrypt(pt, k); out = S.decrypt(ct, k)`) and compare with strict type-and-value equality, so probabilistic encryption reports the exact failing `ct`;
- inputs come from `keygen()` when present, otherwise typed sampling via `uniform(T)` (`Z(n)` values are ring elements, and fixed-width `Byte[n]` parameters sample as byte strings);
- trial count precedence is `@auto_test(trials = N)` > `ProofOven.kitchen` `exec.property_trials` > default `256`; `@no_auto_test` disables generation;
- failures report `E_SCHEME_ROUNDTRIP_FAILED` with the trial seed, the bound values, and the failing expression; untyped or untestable inputs skip with `W_SCHEME_ROUNDTRIP_UNTESTABLE`;
- `@correctness(delta = 2^-128)` enables statistical tolerance, failing only when the observed failure rate exceeds `delta + 3*sqrt(delta*(1-delta)/N)` (for tiny delta this is effectively zero failures in `N` trials).

**Editor refactoring.** `oven lsp` offers a `"Group into scheme <Name>"` code action (`textDocument/codeAction`) when the cursor is on paired free functions such as `my_cipher_encrypt` / `my_cipher_decrypt`.

**Other rules.**
- A user scheme whose name matches a stdlib primitive (for example `scheme Caesar:`) shadows it within the file and reports `W_SCHEME_SHADOWS_STDLIB` instead of the legacy-primitive warning.
- Two members with the same name, or two role synonyms such as `enc` and `encrypt`, are `E_SCHEME_DUPLICATE_METHOD`.
- `impl` blocks still parse, but their bodies are ignored and report `W_IMPL_IGNORED`. Declare the contract with `scheme ... is Kind` instead.
- The postfix operator `^-1` binds like a call, so `f^-1(x)` means `(f^-1)(x)` and `-x^-1` is `-(x^-1)`. On field, group, modular-ring (`Z(n)`) and matrix values it computes the algebraic inverse. On function values it resolves an inverse function:
  - **Tier A (lookup):** inside a deterministic `SymEnc`, `Codec`, or `BlockCipher` scheme, `S.encrypt^-1` is `S.decrypt` and `S.decrypt^-1` is `S.encrypt` (argument roles align the ciphertext slot). On free functions, `@inverse(f)` on `fn g` registers the pair `f <-> g`, so `f^-1` resolves to `g` and `g^-1` to `f`. `PKE`/`KEM`/`Sig`/`MAC`/`Hash` schemes and probabilistic encryption report `E_NOT_INVERTIBLE` with a kind-specific reason.
  - **Tier B (finite-domain tabulation):** when the `wrt` parameter (default: first parameter; override with `inv(f, wrt = "name")`) has a small finite type (`Byte`, `Bool`, `Bits(n <= 16)`, `Z(n)`/`Z_n` with `n <= 2^16`, or an `sbox` domain), ProofOven enumerates the domain, checks injectivity, and builds the inverse table lazily (cached per key for keyed functions). Non-injective functions report `E_NOT_INVERTIBLE` with two colliding inputs and their shared output.
  - **Tier C (static derivation):** for pure functions and deterministic scheme methods, ProofOven derives a real `.oven` inverse over the reversible subset: `xor`/`+`/`-`, unit multiplication, rotations, `sbox` tables, array elementwise maps, known index permutations, matrix multiply with invertible matrix, powers `x^e` in a group of known order `q` with `gcd(e, q) = 1`, `chunks`/`flatten`/`reshape`/concat with static widths, Feistel swaps `(l, r) = (r, l xor F(r, k))`, fixed-bound `for` loops in reverse, and straight-line assignments in reverse order. Plain `Int` modulo is rejected with a hint to type as `Z(n)`; hashes/non-injective calls, data-dependent branches, `while`/`loop`, randomness, truncating slices, and unknown calls fail with `E_NOT_INVERTIBLE` and the offending statement span. The derived source is printed by `oven compile <file> --show-derived` (and LSP hover), typechecks with the inverted signature, and is covered by the generated round-trip property.
  - **Errors:** unknown targets report `E_INVERSE_NOT_FOUND`; non-invertible schemes/functions/reducible operations report `E_NOT_INVERTIBLE` with a reason.
  - **Static resolution:** when the target is statically known, the typechecker resolves `^-1` to the inverse's real signature (return type becomes the `wrt` parameter type and the `wrt` parameter type becomes the original return type).

```oven
level L1

fn caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  [ (c + k) % 26 | c in pt ]

test "Tier C Caesar over Z_26":
  pt = [1, 5, 25, 17]
  ct = caesar_enc(pt, 3)
  assert(inv(caesar_enc)(ct, 3) == pt)
  true
```

`oven compile caesar.oven --show-derived` prints the derived function (including helper inversions such as `shift_add^-1` for multi-statement ciphers).

**L3 correctness certificates.** At `level L3`, `oven bake` runs a scheme correctness gate for concrete hand-written `SymEnc`, `BlockCipher`, and `Codec` schemes. Supported shapes (finite-domain exhaustive equality, XOR/OTP zip-with-key, and modular-additive cancellation) discharge an obligation named `<Scheme>_correct` as a `ProofCertificateV3Correct` checked by pure-Rust `proofoven-certcheck` and (with `--certify-lean`/`--certify-both`) the live Lean kernel; emit and inspect it with `oven bake <file> --emit-cert <path> --export-lean <dir>` and `oven verify-cert <cert> --source <file> --both`. A user scheme whose correctness cannot be lowered or proved fails closed with `E_L3_ADMIT_FORBIDDEN` (`◔ UNDERBAKED`). Embedded self-hosted stdlib schemes whose correctness lowering is unsupported record `W_SCHEME_ROUNDTRIP_UNTESTABLE` as an explicit deferred obligation rather than being certified; their security theorems are certified separately. Per-step L3 inverse lemmas for Tier C derived inverses are also still an explicit extension point (generated round-trip testing runs at L1+).

| Expression | Input | Result |
| :--- | :--- | :--- |
| `x^-1` | field / group / `Z(n)` element | algebraic inverse (unchanged) |
| `A^-1` | matrix | exact matrix inverse (same as `inv(A, p?)`) |
| `f^-1` | scheme method / free function / `sbox` / closure | inverse function value (Tier A, B, or C) |
| `inv(A, p?)` | matrix | exact matrix inverse over field or modulo `p` |
| `inv(f)` / `inv(f, wrt = "name")` | function value | inverse function value (Tier A, B, or C) |
| `mod_inv(a, p)` | integer | modular multiplicative inverse `a^-1 mod p` |

## Further Reading

- [Cryptol Specifications Repository — Idiomatic Functional Crypto Specs](https://github.com/GaloisInc/cryptol-specs)
- [NIST FIPS 197 — AES Block Cipher Specification](https://csrc.nist.gov/pubs/fips/197/final)

Next: [03 — Protocols & Scenarios](03-protocols-and-scenarios.md). See also the [Standard Library](../stdlib/README.md).
