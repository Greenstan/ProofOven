# 01 — Syntax & Basics

`.oven` is designed to read like publication-grade cryptographic pseudocode while compiling to a strictly typed, lossless concrete syntax tree (CST) and a 3-layer Typed IR (`BitWordIR`, `AlgLatQIR`, `ProtoIR`).

---

## 1. Indentation-Clean Blocks vs. Optional `{}` Braces

Significant indentation (`:` followed by an indented suite, as in Python or Lean 4) is the canonical style. Curly braces `{ ... }` are also supported—especially useful for single-line expressions, inline closures, and quick protocol actions. Both lower identically into the same lossless CST.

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
  for i in 0..n { acc = acc + i * i }
  return acc
```

Bindings need **no mandatory `let`, `mut`, or `;`**. Semicolons remain allowed to put multiple short statements on one line (`r <-$ Z_q; A = g^r`), and `let` / `let mut` remain accepted as optional prefixes.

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

All other declaration and clause words—including `level`, `secparam`, `const`, `type`, `struct`, `enum`, `algebra`, `sbox`, `scheme`, `impl`, `stub`, `oracle`, `assumption`, `functionality`, `protocol`, `zk_tx`, `contract`, `game`, `simulator`, `scenario`, `detector`, `attack_model`, `test`, `property`, `bench`, `lemma`, `theorem`, `proof`, `refine`, `round`, `state`, `party`, `key`, `nonce`, `share`, `cost`, `bound`, `print`, `log`, `assert`, `yield`—are **contextual**. They are recognized only in declaration heads or clause positions, so you can use them freely as ordinary variable names:

```oven
fn make_header(round: Nat, key: Bits(128), state: Bits(128), nonce: Bits(96)) -> Bits(128):
  proof = key xor state
  party = round + 1
  return proof xor (nonce || 0x00000000:32)
```

---

## 3. Keyboard-First ASCII & LSP Visual Prettification

**Plain QWERTY keyboard ASCII is always the canonical on-disk syntax** in `.oven` files. You never need to hunt for Unicode characters to write or review ProofOven code.

| Concept | Canonical Keyboard ASCII | LSP Visual Prettification | LaTeX Export (`oven cook --to latex`) |
| :--- | :--- | :---: | :--- |
| Bitwise XOR / direct sum | `xor` (or `^^`) | `⊕` | `\oplus` |
| Random sampling | `<-$` | `←$` | `\sample` |
| Return type / party send | `->` | `→` | `\rightarrow` |
| Arrow function / closure | `=>` | `↦` | `\mapsto` |
| Logical implication / iff | `==>`, `<==>` | `⇒`, `⇔` | `\Rightarrow`, `\Leftrightarrow` |
| Rotate left / right | `<<<`, `>>>` | `⋘`, `⋙` | `\lll`, `\ggg` |
| Bitvector concat / parallel | `\|\|` | `‖` | `\mathbin{\|}` |
| Set intersection / union / mem | `inter`, `union`, `in` | `∩`, `∪`, `∈` | `\cap`, `\cup`, `\in` |
| Tensor / package composition | `tensor`, `after` | `⊗`, `∘` | `\otimes`, `\circ` |
| Indistinguishability | `~=` | `≈` | `\approx` |
| Comparisons | `<=`, `>=`, `!=` | `≤`, `≥`, `≠` | `\le`, `\ge`, `\neq` |
| Common Greek identifiers | `lambda`, `delta`, `alpha` | `λ`, `δ`, `α` | `\lambda`, `\delta`, `\alpha` |

When editing in VS Code, Neovim, or Zed with `oven lsp`, **opt-in visual math prettification** renders these tokens as textbook math symbols on screen without ever modifying the ASCII bytes on disk.

---

## 4. Operator Precedence (Resolving the `^` Ambiguity)

In cryptographic notation, `g^a` and `2^lambda` mean exponentiation—never bitwise XOR. `.oven` enforces this unambiguously:

- **`^` is strictly Exponentiation** (right-associative, high precedence): `a * g^x` parses as `a * (g^x)`, and `2^2^3` parses as `2^(2^3)`.
- **`xor` is strictly Bitwise XOR** (lower precedence than `+`, `<<`, `||`, `&`). Using C-style `^` on bitvectors/words raises diagnostic `E_SYN_AMBIGUOUS_XOR` with a quick-fix suggesting `xor`.
- **`||` is Concatenation** (on `Bits`) or **Parallel Composition** (on packages)—completely separate from logical `or`.
- **`=>` is Arrow Function** (`(x) => x xor k`), distinct from **`->`** (return types and party message arrows) and **`==>`** (logical implication).

| Prec | Operators (Canonical ASCII) | Assoc | Meaning |
| :---: | :--- | :---: | :--- |
| **14** | `f(x)`, `a[i]`, `a[lo..hi]`, `a[i : w]`, `a.field`, `adjoint(U)` | Left | Call, index, slice, bit-range, field access, unitary dagger |
| **13** | `-x`, `~x`, `not x` / `!x`, `\|S\|` | Prefix | Arithmetic negation, bitwise NOT, logical NOT, cardinality |
| **12** | `^` | Right | Exponentiation (`g^a`, `x^-1`, `2^lambda`, `X^256`) |
| **11** | `tensor`, `after` / `@>` | Left | Tensor product, sequential package composition |
| **10** | `*`, `/`, `%`, `clmul` | Left | Multiply, divide, modulo, carry-less multiply |
| **9** | `+`, `-` | Left | Add, subtract (integer, field, ring, modular word) |
| **8** | `<<<`, `>>>`, `<<`, `>>` | Left | Cyclic rotate left/right, logical shift left/right |
| **7** | `\|\|`, `inter`, `union` | Left | Concatenation / parallel comp; set intersection & union |
| **6** | `&` | Left | Bitwise AND |
| **5** | `xor`, `^^` | Left | Bitwise XOR / direct sum |
| **4** | `\|` | Left | Bitwise OR (bit exprs) / hybrid assumption OR (`assuming DDH \| MLWE`) |
| **3** | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in`, `~=` | None | Comparisons, set membership, indistinguishability |
| **2** | `and`, `&&` | Left | Logical AND |
| **1** | `or` | Left | Logical OR |
| **0** | `=>` ; `==>`, `<==>` | Right | Arrow function; logical implication & equivalence |

*(Inner product uses `inner(a, b)` so `<` and `>` never collide with comparison operators.)*

---

## 5. Types & Bidirectional Literal Inference

Literals infer their numeric, field, or bitvector type from context—eliminating turbofish casts:

| Literal / Type | Examples | Notes |
| :--- | :--- | :--- |
| **Integers & Modular Rings** | `Nat`, `Int`, `Z_26`, `Z_q`, `Z_p^*`, `F_p` | `0`, `1`, `0x63`, `3329` infer width/modulus from surrounding type |
| **Bitvectors & Words** | `Bits(n)`, `Bits(*)`, `Byte`, `Word(32)` | Explicit width suffix when needed: `0x1b:8`, `0b10110:5`, `0^lambda` |
| **Extension & Poly Rings** | `GF(2^8)`, `PolyRing(Z_q, X^256 + 1)` | Polynomial literals `X^8 + X^4 + X^3 + X + 1` |
| **Reals & Probabilities** | `Real`, `Rat`, `Float`, `FixedPoint` | Exact rationals (`1/4`, `2^-128`) for bounds & TVD |
| **Collections & Records** | `T[n]`, `T[*]`, `Set(T)`, `Map(K, V)`, `struct`, `enum` | Fixed-length arrays, dynamic lists, finite sets, maps |
| **Quantum & Secret Types** | `Qubit`, `QReg(n)`, `Share(T, t)`, `Circuit(A -> B)` | Linear ownership inferred automatically for `Qubit`/`QReg` |
| **Strings & Domain Tags** | `Str`, `"ipsica/w"` | Automatically typed as `Domain<"ipsica/w">` in oracle positions |

```oven
const AES_POLY = X^8 + X^4 + X^3 + X + 1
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

---

## 6. Turing-Complete Control Flow

`.oven` is **fully Turing complete**—supporting `if`/`else`, `match`, `for`, `while`, `loop` (`break`/`continue`), mutable local state, and general/mutual recursion:

```oven
// If / else & match
fn mode_iv_bits(m: Mode) -> Nat:
  match m:
    Mode.ECB => 0
    Mode.CTR => 128
    Mode.GCM => 96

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

## 7. Comprehensions (1D / 2D) & Slicing

List, matrix, and set comprehensions keep cryptographic transformations concise and readable:

```oven
// 1D list comprehension with optional filter
evens = [ x * 2 | x in 0..8 if x % 2 == 0 ]

// 2D matrix comprehension (AES ShiftRows in a single line)
fn shift_rows(s: Byte[4][4]) -> Byte[4][4]:
  [ [ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4 ]

// Set comprehension over elements
hashed = { SHA256(x) | x in inputs }

// Bit and array slicing
fn split_block(b: Bits(128)) -> (Bits(64), Bits(64)):
  left  = b[0..64]
  right = b[64..128]
  return (left, right)

// Range forms: exclusive `0..4` => [0, 1, 2, 3], inclusive `1..=4` => [1, 2, 3, 4]
```

Next: [02 — Functions & Standard Library](02-functions-and-stdlib.md).
