# 01 — Syntax & Basics

`.oven` is designed to read like publication-grade cryptographic pseudocode while compiling to a strictly typed, lossless concrete syntax tree (CST) and a 3-layer Typed IR (`BitWordIR`, `AlgLatQIR`, `ProtoIR`).

---

## 1. Indentation-Clean Blocks vs. Optional `{}` Braces

Significant indentation (`:` followed by an indented suite, as in Python or Lean 4) is the canonical style. Curly braces `{ ... }` are also supported — especially useful for single-line expressions, inline closures, and quick protocol actions. Both lower identically into the same lossless CST.

```oven
// Indentation-based block (canonical)
fn xor_pad(msg: Bits(128), key: Bits(128)) -> Bits(128):
  out = msg xor key
  return out

// Equivalent braced block (valid anywhere a block is expected)
fn xor_pad_inline(msg: Bits(128), key: Bits(128)) -> Bits(128) {
  out = msg xor key
  return out
}

// Mixed single-line braced action inside an indented loop
fn sum_squares(n: Nat) -> Nat:
  acc = 0
  for i in 0..n { acc += i * i }
  return acc
```

Bindings need **no mandatory `let`, `mut`, or `;`**. Semicolons remain allowed to put multiple short statements on one line (`r <-$ Z_q; A = g^r`), and `let` / `let mut` remain accepted as optional prefixes.

**Compound assignments** (`+=`, `-=`, `*=`, `/=`, `%=`, `xor=`, `&=`, `|=`, `<<=`, `>>=`) work on local variables, array indices, and struct/map fields:

```oven fragment
acc += delta
t[0] xor= Byte(F(2)^(round - 1))
state.mask <<= 1
```

Comments use `//` for line comments, `///` for doc comments (preserved in LaTeX & LSP hover), and `/* ... */` for block comments.

---

## 2. Minimal Hard Keywords (26) vs. Contextual Keywords

Cryptographic code constantly names variables `round`, `key`, `state`, `proof`, `nonce`, `party`, `tag`, `share`, `cost`, and `bound`. To prevent awkward collisions, `.oven` reserves **only 26 hard keywords**:

```text
import   module   fn       if       then     else     match
for      while    loop     break    continue in       return
verify   abort    send     recv     and      or       not
xor      true     false    forall   exists
```

All other declaration and clause words — including `level`, `secparam`, `const`, `type`, `field`, `struct`, `enum`, `algebra`, `sbox`, `scheme`, `impl`, `stub`, `oracle`, `assumption`, `functionality`, `protocol`, `zk_tx`, `contract`, `game`, `simulator`, `scenario`, `detector`, `attack_model`, `test`, `property`, `bench`, `lemma`, `theorem`, `proof`, `refine`, `round`, `state`, `party`, `key`, `nonce`, `share`, `cost`, `bound`, `print`, `log`, `assert`, `yield`, `is` — are **contextual**. They are recognized only in declaration heads or clause positions (for example `const F = GF(2^8, 0x11B)`; the legacy `field F = ...` declaration is parsed as the same constant and is deprecated in favor of `const`), so you can still use them freely as ordinary variable names:

`is` is contextual in exactly two positions: after a scheme header (`scheme S is SymEnc` or `scheme S(params) is Kind`) and between a scheme expression and a notion name inside a `theorem`/`lemma` claim (`claim: S is IND_CPA`). Everywhere else it is an ordinary identifier.

```oven
fn make_header(round: Nat, key: Bits(128), state: Bits(128), nonce: Bits(96)) -> Bits(128):
  field = key xor state
  party = round + 1
  return field xor (nonce || 0x00000000:32)
```

---

## 3. Keyboard-First ASCII & LSP Visual Prettification

**Plain QWERTY keyboard ASCII is always the canonical on-disk syntax** in `.oven` files. You never need to hunt for Unicode characters to write or review ProofOven code.

| Concept | Canonical Keyboard ASCII | LSP Visual Prettification | LaTeX Export (`oven cook --to latex`) |
| :--- | :--- | :---: | :--- |
| Bitwise XOR / symmetric set diff | `xor` | `⊕` | `\oplus` |
| Random sampling | `<-$` | `←$` | `\sample` |
| Return type / party send | `->` | `→` | `\rightarrow` |
| Dataflow pipe | `\|>` | `▷` | `\triangleright` |
| Arrow function / closure | `=>` | `↦` | `\mapsto` |
| Logical implication / iff | `==>`, `<==>` | `⇒`, `⇔` | `\Rightarrow`, `\Leftrightarrow` |
| Rotate left / right | `<<<`, `>>>` | `⋘`, `⋙` | `\lll`, `\ggg` |
| Bitvector concat / parallel | `\|\|` | `‖` | `\mathbin{\|}` |
| Set intersection / union / diff / subset / mem | `inter`, `union`, `-`, `<=`, `in` | `∩`, `∪`, `\`, `⊆`, `∈` | `\cap`, `\cup`, `\setminus`, `\subseteq`, `\in` |
| Tensor / package composition | `tensor`, `after` | `⊗`, `∘` | `\otimes`, `\circ` |
| Indistinguishability | `~=` | `≈` | `\approx` |
| Comparisons | `<=`, `>=`, `!=` | `≤`, `≥`, `≠` | `\le`, `\ge`, `\neq` |
| Common Greek identifiers | `lambda`, `delta`, `alpha` | `λ`, `δ`, `α` | `\lambda`, `\delta`, `\alpha` |

When editing in VS Code, Neovim, or Zed with `oven lsp`, **opt-in visual math prettification** renders these tokens as textbook math symbols on screen without ever modifying the ASCII bytes on disk.

---

## 4. Operator Precedence (Resolving the `^` Ambiguity)

In cryptographic notation, `g^a` and `2^lambda` mean exponentiation — never bitwise XOR. `.oven` enforces this unambiguously:

- **`^` is strictly Exponentiation** (right-associative, high precedence): `a * g^x` parses as `a * (g^x)`, and `2^2^3` parses as `2^(2^3)`.
- **`xor` is strictly Bitwise XOR / Symmetric Set Difference** (lower precedence than `+`, `<<`, `||`, `&`). Using C-style `^` on bitvectors/words raises diagnostic `E_SYN_AMBIGUOUS_XOR` with a quick-fix suggesting `xor`.
- **`||` is Concatenation** (on `Bits`/lists) or **Parallel Composition** (on packages) — completely separate from logical `or`.
- **`=>` is Arrow Function** (`(x) => x xor k`), distinct from **`->`** (return types and party message arrows) and **`==>`** (logical implication).

| Prec | Operators (Canonical ASCII) | Assoc | Meaning |
| :---: | :--- | :---: | :--- |
| **19** | `f(x)`, `a[i]`, `a[lo..hi]`, `a[i : w]`, `a.field`, `x^-1`, `Type { field: value }`, `adjoint(U)` | Left | Postfix call, index, slice, bit-range, field access, postfix inverse (`f^-1(x)` is `(f^-1)(x)`), struct literal, unitary dagger |
| **18** | `^` | Right | Exponentiation (`g^a`, `2^lambda`, `X^256`, `x ^ -2`; exact `^-1` is postfix inverse, not Pow) |
| **17** | `-x`, `~x` | Prefix | Arithmetic negation and bitwise NOT (bind looser than `^`: `-2^2 = -4`, `-x^-1 = -(x^-1)`) |
| **16** | `tensor`, `after` / `@>` | Left | Tensor product, sequential package composition |
| **15** | `*`, `/`, `%`, `clmul` | Left | Multiply, divide, modulo, carry-less multiply |
| **14** | `+`, `-` | Left | Add, subtract (integer, field, ring, modular word, set difference `A - B`) |
| **13** | `<<<`, `>>>`, `<<`, `>>` | Left | Cyclic rotate left/right, logical shift left/right |
| **12** | `inter` | Left | Set intersection (binds tighter than `union` / `\|\|`) |
| **11** | `\|\|`, `union` | Left | Concatenation / parallel composition; set union |
| **10** | `&` | Left | Bitwise AND |
| **9** | `xor` | Left | Bitwise XOR / symmetric set difference (`A xor B`) |
| **8** | `\|` | Left | Bitwise OR (bit exprs) / assumption disjunction (`assuming DDH \| MLWE`) |
| **7** | `\|>` | Left | Dataflow pipe (`x \|> f`, `x \|> g(a, b)`, `x \|> xor(k)`) |
| **6** | `..`, `..=` | Left | Ranges (`0..n`, `1..=n`); chained ranges parse left-associatively |
| **5** | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in`, `~=`, `~=_c`, `~=_s`, `===` | Left | Comparisons (chained comparisons parse left-associatively), set subset (`<=`), membership (`in`), indistinguishability relations |
| **4** | `not x` / `!x` | Prefix | Logical NOT (looser than comparisons, tighter than `and`: `not a == b` is `not (a == b)`) |
| **3** | `and`, `&&` | Left | Logical AND |
| **2** | `or` | Left | Logical OR |
| **1** | `==>`, `<==>` ; `realizes`, `indiff` | Right (`==>`, `<==>`); Left (`realizes`, `indiff`) | Implication and equivalence; contextual realization/indifferentiability relations. All four share the lowest binding level: `A realizes F ==> B` parses `(A realizes F) ==> B`, while `A ==> B realizes F` parses `A ==> (B realizes F)` |

*(The table matches `Parser::parse_expr_bp` / `Parser::infix_op` exactly. `not` is looser than comparisons (`not a == b` is `not (a == b)`), `|>` is tighter than comparisons (`x |> f == y` is `(x |> f) == y`), and comparisons chain left-associatively (`a < b < c` parses `(a < b) < c`). Cardinality `|expr|` and inline sampling `<-$ expr` parse their operand at the next level above `|` (including `xor` and every tighter operator); the closing `|` belongs to the cardinality form. The arrow-function form `(x) => expr` / `x => expr` is a primary expression whose body extends as far right as possible, not an infix operator. Inner product uses `inner(a, b)` so `<` and `>` never collide with comparisons; compound assignments `+=`, `-=`, `*=`, `/=`, `%=`, `xor=`, `&=`, `|=`, `<<=`, `>>=` are statement-level.)*

---

## 5. Types & Bidirectional Literal Inference

Literals infer their numeric, field, or bitvector type from context — eliminating turbofish casts:

| Literal / Type | Examples | Notes |
| :--- | :--- | :--- |
| **Integers & Modular Rings** | `Nat`, `Int`, `Z_26`, `Z_q`, `Z(n)`, `Z_p^*`, `F_p` | `0`, `1`, `0x63`, `3329` infer width/modulus from surrounding type; `Z(n)` creates a modular ring |
| **Bitvectors, Bytes & Hex Literals** | `Bits(n)`, `Bits(*)`, `Byte`, `Word(32)`, `hex"..."` | Explicit width suffix (`0x1b:8`, `0b10110:5`, `0:128`); `hex"0011 22_33"` / `HEX"..."` byte literals. `Bits(n)` and `Int` are distinct types (literal-only comparison; use `int(b)` / `bits(x, n)` conversions) |
| **Extension, Poly & Lattice Types** | `GF(2^k, poly)`, `PolyRing(Z_q, X^256 + 1)`, `Matrix(F, rows)`, `Lattice(rows)` | Integer (`0x11B`) or polynomial (`X^8 + X^4 + X^3 + X + 1`) modulus; exact `BigInt` lattices via `std.lattice.Lattice` with `L1 == L2` (HNF) and `v in L` |
| **Reals & Probabilities** | `Real`, `Rat`, `Float`, `FixedPoint` | Exact rationals (`1/4`, `2^-128`) for bounds & TVD |
| **Collections & Records** | `T[n]`, `T[*]`, `Set(T)`, `Map(K, V)`, `struct`, `enum` | Fixed-length arrays, dynamic lists, finite sets, maps |
| **Quantum & Secret Types** | `Qubit`, `QReg(n)`, `Share(T, t)`, `Circuit(A -> B)` | Linear ownership inferred automatically for `Qubit`/`QReg` |
| **Strings & Domain Tags** | `Str`, `"psica/h2g"` | Automatically typed as `Domain<"psica/h2g">` in oracle positions |

```oven
// Contextual `field` declarations for binary extension fields & modular rings
field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)   // equivalent to GF(2^8, 0x11B)
field Zp = Z(65537)                           // modular ring / prime field mod 65537

const AES_POLY = X^8 + X^4 + X^3 + X + 1
const KEY = hex"00010203 04050607 08090a0b 0c0d0e0f"
const IV  = hex"00_11_22_33_44_55_66_77"
type Block = Bits(128)
type State4x4 = Byte[4][4]

struct Ciphertext:
  iv:  Bits(96)
  ct:  Bits(*)
  tag: Bits(128)

enum Mode:
  ECB
  CTR
  GCM
```

### Arithmetic, Bitwise & Slicing Semantics

- **Division / modulo pairing (floor semantics):** `/` and `%` use floor division and floored modulo, so `(a / b) * b + a % b == a` for all non-zero `b`, and the remainder has the sign of the divisor (e.g. `-7 / 2 == -4`, `-7 % 2 == 1`, `-3 % -5 == -3`). On typed rings (`Z(n)`, `Word(w)`, `GF`), `% n` normalizes within the ring.
- **Width-bounded shifts & rotates:** `<<`, `>>`, `<<<`, `>>>` require a non-negative count no larger than the operand width (`Byte`: 8, `Int`: 128, `Bytes`: `8 * len`, `Word(w)`: `w`); out-of-range counts raise `E_SHIFT_INVALID_COUNT`. Rotating an `Int` uses its full 128-bit width. For unbounded `BigInt` values any non-negative count (up to 1,000,000) is accepted.
- **Explicit byte vs bit slicing:** `a[lo..hi]` is always element/byte slicing (`hex"0102"[0..1] == hex"01"`), never a bit slice. Use the explicit bit-range form `a[i : w]` (start bit `i`, width `w` bits, MSB-first) for bit slices, e.g. `SHA256(x)[0 : 64]` or `block[32 : 32]`.

### Bitvectors vs Integers (`CHK-07`)

`Bits(n)` and `Int` are **distinct types**. A `Bits(n)` value may be compared (`==`, `!=`, `<`, `<=`, `>`, `>=`) with an `Int` literal only when the literal fits in `n` bits; that fit is checked at compile time (too-wide literals are `E_TYPE_MISMATCH`). Everything else is an `E_TYPE_MISMATCH` and needs an explicit conversion:

- `int(b)` — decode a bitvector/byte sequence as an unsigned big-endian integer (matching how `hex"..."` prints; `int(hex"0102") == 0x0102`).
- `bits(x, n)` — encode a non-negative integer as an `n`-bit unsigned big-endian bitvector (zero-padded on the left to `ceil(n/8)` bytes; `bits(0x0102, 16) == hex"0102"`). A value that does not fit, such as `bits(300, 8)`, is an error rather than being silently truncated.

```oven
fn coin() -> Bits(1):
  b <-$ Bits(1)
  return b

// Literal comparison allowed (1 fits in 1 bit) and measured correctly:
p = Pr[coin() == 1]          // ~0.5, never silently 0

// Non-literal comparisons require explicit conversion:
fn is_one(b: Bits(1), x: Int) -> Bool:
  return int(b) == x         // `b == x` is E_TYPE_MISMATCH
```

A function declared `-> Int` cannot return a `Bits` value (nor can `-> Bits(n)` return an `Int` without `bits(x, n)` or a width-suffixed literal). At runtime, `==` / `!=` across incomparable families (for example `Bytes` vs `Int`, `Int` vs `Str`, `Bool` vs `Int`) raises a clear `cannot compare X and Y` error instead of silently returning `false`; this also applies in the VM. Comparing a distribution with a value is the same error: write `Pr[(<-$ uniform(0..2)) == 0]`, not `Pr[uniform(0..2) == 0]`, which compares the distribution object itself. Container operations (`Set`, `Map`, `in`) keep structural inequality across families and do not raise.

### `hex"..."` Byte Literals & Width-Aware `Byte`

- **`hex"..."` / `HEX"..."` literals** decode directly into byte arrays and ignore spaces and `_` separators for readability (`hex"0011 22_33"` equals `hex"00112233"`).
- **Width-aware `Byte`** keeps all bitwise operations (`<<`, `>>`, `<<<`, `>>>`, `xor`, `&`, `|`, `~`) strictly within 8 bits — no manual `& 0xFF` masks are needed:

```oven
b = Byte(0x81)
assert((b << 1) == Byte(0x02))    // 8-bit shift, no `& 0xFF` needed
assert((b <<< 1) == Byte(0x03))   // 8-bit cyclic rotate left
assert((b >>> 1) == Byte(0xc0))   // 8-bit cyclic rotate right
assert((~b) == Byte(0x7e))        // 8-bit bitwise NOT
```

### Inline Conditional Expressions

Alongside indented `if`/`else` blocks, single-line expressions use `if cond then expr1 else expr2`:

```oven fragment
inv = if x == F(0) then F(0) else F(x)^-1
```

---

## 6. Turing-Complete Control Flow

`.oven` is **fully Turing complete** — supporting `if`/`else`, `match`, `for`, `while`, `loop` (`break`/`continue`), mutable local state, and general/mutual recursion:

```oven
enum Mode:
  ECB
  CTR
  GCM

// If / else & match
fn mode_iv_bits(m: Mode) -> Nat:
  match m:
    Mode.ECB => 0
    Mode.CTR => 128
    Mode.GCM => 96
    _ => 0

// General recursion (optional `decreases` measure for L3 totality)
fn gcd_rec(a: Nat, b: Nat) -> Nat decreases b:
  if b == 0:
    return a
  else:
    return gcd_rec(b, a % b)

// Unbounded `loop` with `break` and `continue`
fn find_first_odd_square_gt(limit: Nat) -> Nat:
  i = 0
  loop:
    i = i + 1
    if i % 2 == 0:
      continue
    if i * i > limit:
      break i * i

// Rejection sampling with expected iteration annotation (Las Vegas loop)
fn sample_bounded(q: Nat, bound: Nat) -> Nat:
  x <-$ uniform(0..q)
  while x >= bound @ expected_iters(q / bound):
    x <-$ uniform(0..q)
  return x
```

### How Turing Completeness Lowers Soundly to Lean 4

1. **Statically bounded code** (`for` over finite ranges, `decreases`-checked recursion, and `@ Cost { time: T }` fuel-bounded routines) lowers directly to total `GradedComp` terms in Lean 4.
2. **Unbounded Las Vegas loops** (`while cond @ expected_iters(E):`) run unboundedly in `proofoven-eval` and lower in Lean 4 to `SPMF` fuel-limit semantics (where non-termination contributes mass to `none`). At rigor level `L3`, Gate 5 requires proving termination probability `1` (or `>= 1 - eps_abort`), rejecting unproven infinite loops with `E_LEAN_TERMINATION_UNPROVED`.

---

## 7. Comprehensions (1D / 2D), Slicing & Set Operations

List, matrix, and set comprehensions keep cryptographic transformations concise and readable:

```oven fragment
// 1D list comprehension with optional filter
evens = [ x * 2 | x in 0..8 if x % 2 == 0 ]

// 2D matrix comprehension (AES ShiftRows in a single line)
fn shift_rows(s: Byte[4][4]) -> Byte[4][4]:
  [ [ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4 ]

// Comprehensions accept exactly one generator; multi-generator syntax is a parse error.
// Use `if cond` for filtering (`[x | x in xs if x > 0]`; the comma filter form is legacy).

// Set comprehension & native set algebra (`inter`, `union`, `-`, `xor`, `<=`)
hashed = { SHA256(x) | x in inputs }
common = A inter B
either = A union B
only_a = A - B
symdiff = A xor B
is_sub = common <= A

// Explicit bit slicing (`a[i : w]` = start bit, width); `a[lo..hi]` is byte/element slicing
fn split_block(b: Bits(128)) -> (Bits(64), Bits(64)):
  left  = b[0 : 64]
  right = b[64 : 64]
  return (left, right)

// Ranges are lazy in `for` loops and comprehensions (bounded by `--max-steps`);
// `reversed(range)` iterates in reverse without materializing:
for i in reversed(0..4):
  assert(i <= 3)

// Range forms: exclusive `0..4` => [0, 1, 2, 3], inclusive `1..=4` => [1, 2, 3, 4]
```

## Further Reading

- [Cryptol — Language Reference (Bitvectors, Sequences & Finite Fields)](https://cryptol.net/)
- [Boneh & Shoup — A Graduate Course in Applied Cryptography (Free Textbook)](https://toc.cryptobook.us/)
- [Katz & Lindell — Introduction to Modern Cryptography](https://www.cs.umd.edu/~jkatz/imc.html)

Next: [02 — Functions & Pipelines](02-functions-and-pipelines.md).
