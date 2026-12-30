# Independent Audit Findings — Gate `G-A` (Spec 17)

**Auditor model:** DeepSeek V4.1 Flash 1214
**Audited commit:** `65f8ea3` (branch `spec17-verified-reliability`; compiler/Lean/docs code identical to `488acf9`, `oven 0.5.1`)
**Binary:** `compiler/target/release/oven` rebuilt with `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli` (exit 0)

I did not read `specs/17-verified-reliability/exploration/`, `models/`, or `literature/`.

---

## 1. Summary Table

| ID | Class | Severity | Description | Status |
|---|---|---|---|---|
| AUD-SYN-01 | ROBUSTNESS | MED | Nested lvalue assignments (`a[0][1] = 9`, `s.arr[0] = 7`, `o.inner.y = 8`) desugar to bogus bases (`a[]`, `s.arr`, `o.inner`) and fail static check/runtime | confirmed |
| AUD-SYN-02 | ROBUSTNESS | MED | Braced blocks split valid multiline parenthesized/binary expressions at newlines, unlike indented blocks | confirmed |
| AUD-SYN-03 | ROBUSTNESS | LOW | Contextual keyword `using` is rejected as a call argument / named call argument although it is valid as a variable/parameter name | confirmed |
| AUD-IR-01 | INCOMPLETE-SILENT | MED | `algebra` body declarations leak into outer scope; lowering does not namespace algebra members (duplicate `helper` Big-O targets) | confirmed |
| AUD-TYP-01 | INCOMPLETE-SILENT | LOW | Static `Byte` literal range check misses negated literals (`const B: Byte = -1` passes `check`) | confirmed |
| AUD-TYP-02 | INCOMPLETE-SILENT | LOW | `check` accepts a positional argument plus a named argument for the same parameter (runtime rejects) | confirmed |
| AUD-GF-01 | INCOMPLETE-SILENT / DRIFT | HIGH | `GF(2^n, poly)` silently supplies an implicit `x^n` for low-degree polynomials; `GF(2^8, 0x1b)` becomes AES polynomial `0x11b` (STD-11 fix incomplete) | confirmed |
| AUD-EVAL-01 | INCOMPLETE-SILENT | HIGH | Both typed protocol-message codecs (`self_hosted.rs` `__l0_*_typed_msg` and duplicate `frontier.rs` `encode/decode_typed_msg`) map every non-primitive value to tag `0x01`, corrupting `List`/`Map`/`Tuple`/etc. messages on decrypt (TLP, BroadcastEnc, TraitorTracing, ABE, iO, LatticeTLP) | confirmed |
| AUD-EC-01 | DRIFT | HIGH | Ristretto255 point serialization emits byte-reversed Ed25519 encodings, not RFC 9496 ristretto255 encodings | confirmed |
| AUD-EVAL-02 | ROBUSTNESS | MED | `GfElem`/`ModInt` ordering ignores field/modulus and normalization, contradicting equality (`Z(5)(0) == 5` and `< 5` both true; cross-field elements ordered) | confirmed |
| AUD-MAT-01 | TYPE-ERASURE | HIGH | `mat_mul`, `rref`, and `inv` builtins ignore `Matrix(F, ...)` field metadata; a matrix singular over its declared GF has `rref == I` and `inv` returns a bogus integer matrix | confirmed |
| AUD-MAT-02 | INCOMPLETE-SILENT | MED | Matrix row/nested assignment discards field-coercion errors (`unwrap_or`), storing raw strings inside `Matrix(GF(...))` | confirmed |
| AUD-EC-02 | ROBUSTNESS | MED | `P256.is_on_curve` accepts out-of-field coordinates `x >= p` (reduces silently) while `P384` rejects them | confirmed |
| AUD-MATH-01 | ROBUSTNESS | LOW | `abs(i128::MIN)` returns the negative value instead of promoting to positive `BigInt` | confirmed |
| AUD-LEAN-01 | FAIL-OPEN | HIGH | `audit-axioms` string scanner treats Lean char literal `'"'` as opening an unterminated string, hiding later `axiom`/`sorry`/theorem declarations and reporting clean | confirmed |
| AUD-BOUND-01 | FAIL-OPEN | HIGH | Bound checker treats any `Pow2Ratio` over `2^lambda` as covered by `negl(lambda)`; `2^lambda / 2^lambda = 1` is accepted as `bound valid` | confirmed |
| AUD-VERD-01 | NAME-BASED | MED | Claim resolution accepts an undeclared module-qualified scheme by matching only the final leaf name (`B.Foo` resolves to `A.Foo`), emitting only a warning at `check` | confirmed |
| AUD-SLV-01 | ROBUSTNESS | LOW | `univariate_roots` returns `Some([])` for the zero polynomial even though every element of `F_p` is a root | confirmed |
| AUD-LAT-01 | ROBUSTNESS | LOW | `coppersmith_small_root` and duplicated `coppersmith_factor_roots` return `[]` for `x_bound = 0` even when `x = 0` is a valid root | confirmed |
| AUD-BOUND-02 | FAIL-OPEN | HIGH | Bound checker compares `Pow2Ratio` numerators as sets of atoms, ignoring multiplicity; summed `(q_H + q_H) / 2^lambda = 2 q_H / 2^lambda` is accepted as `bound valid` for claimed `q_H / 2^lambda` | confirmed |
| AUD-HEX-01 | ROBUSTNESS / DRIFT | LOW | `Hex.decode` / `Hex` silently accept malformed odd-length or separator-only hex, prepending a zero nibble (`"f"` -> `0x0f`), unlike `hex"..."` literals and RFC 4648 base16 | confirmed |
| AUD-LEAN-02 | FAIL-OPEN | HIGH | `audit-axioms` token parsers skip declarations with multi-token/space-padded attributes (`@[simp ] axiom` + `@[simp ] theorem ... : False`), hiding declared custom axioms and public false theorems and exiting 0 clean | confirmed |
| AUD-QUANT-01 | NAME-BASED / FAIL-OPEN | HIGH | Spec 16 ES-11 claimed fixed, but `has_pq_hybrid_guard` still bypasses `E_ADEQ_QUANTUM_BROKEN_ASSUMP` via identifier text (`hybrid_rsa_mlwe` with unused MLWE and bound `Adv(RSA)`); its regression fixture now parse-fails | confirmed |
| AUD-KEY-01 | SOUND-FP / FAIL-OPEN | HIGH | Key-entropy tracer treats `x xor x` as full entropy (`max(l,r)`) and repeated concat as additive; `key = b xor b` (all-zero AES-128 key) reports 128.0 b `✓ OK` vs literal zero key 0.0 b `BURNT` | confirmed |
| AUD-PROTO-01 | ROBUSTNESS / NAME-COLLISION | MED | Protocol/functionality result maps use reserved keys (`aborted`, `views`, `delivered`, `leakage`, `state`); parties named `aborted`/`views` overwrite/mask top-level abort status and `res.views` map (`res.aborted == None` fails, `res.views.<P>` lost; analogous `eval.rs:7200-7228` functionality builder) | confirmed |

Rounds 6–7 added one new HIGH (`AUD-BOUND-02`) and one new LOW (`AUD-HEX-01`); rounds 8–9 added three new HIGH findings (`AUD-LEAN-02`, `AUD-QUANT-01`, `AUD-KEY-01`); rounds 10–11 produced **0 new confirmed findings**; weird-edge round 12 added `AUD-PROTO-01` (MED). No CRITICAL findings were found in any round. Total: 25 findings (10 HIGH, 8 MED, 7 LOW).

---

## 2. Findings

### AUD-SYN-01 — Nested lvalue assignments desugar to invalid identifiers (`a[]`, `s.arr`, `o.inner`) — MED

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-syntax/src/parser.rs:8294-8330` (`expr_to_pattern` / `expr_base_name`)

```rust
Expr::Index { base, index } => Pattern::Index {
    base: expr_base_name(&base.node),
    index,
},
...
fn expr_base_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", expr_base_name(&base.node), field),
        Expr::Index { base, .. } => format!("{}[]", expr_base_name(&base.node)),
        _ => String::new(),
    }
}
```

**Observed:** `a[0][1] = 9` becomes an assignment pattern whose base is the literal identifier `a[]`; static check reports `undefined identifier 'a[]'`, and L0 runtime reports `undefined variable: a[]`. Struct/field nesting (`s.arr[0] = 7`, `o.inner.y = 8`) becomes `s.arr` / `o.inner`.
**Expected:** Assignment to an index/field chain should target the root place (`a`, `s`, `o`) and lower to nested index/field assignment. The AST/lowering already supports nested place assignment (single-level `a[0] = 9` passes).
**Repro (`/tmp/po-audit/sub1/f1_nested_assign.oven`):**

```oven
level L1
fn f() -> Int:
  a = [[1, 2], [3, 4]]
  a[0][1] = 9
  return a[0][1]
```

Command:
`compiler/target/release/oven --format plain check /tmp/po-audit/sub1/f1_nested_assign.oven`

Real output:

```text
== ProofOven Check [✗ RAW] ==
[E_NAME_UNDEFINED] (error · ✗ RAW) undefined identifier 'a[]' (did you mean 'a'?)
```

L0 runtime (`/tmp/po-audit/sub1/f1_nested_assign_l0.oven` with the same body in a `test`):
`compiler/target/release/oven --format plain test /tmp/po-audit/sub1/f1_nested_assign_l0.oven`

```text
✗ FAIL   undefined variable: a[]
```

**Control:** `/tmp/po-audit/sub1/neg_simple_assign.oven` (`a[0] = 9`) → `ProofOven Check [✓ OK]`, 0 errors.
**Family instances (exact locations):** `parser.rs:8307-8310` (`Expr::Index` base through `expr_base_name`), `:8311-8314` (`Expr::Field` base), `:8315-8318` (`Expr::Call` constructor base), and `expr_base_name` itself `:8323-8330` (`Field` `:8326`, `Index` `:8327` emits literal `[]`, fallback `:8328` empty). Verified repros: `/tmp/po-audit/sub1/field_nested_assign.oven` (`o.inner.y = 8` → `undefined identifier 'o.inner'`) and `/tmp/po-audit/sub1/struct_nested_assign.oven` (`s.arr[0] = 7` → `undefined identifier 's.arr'`).
**General fix:** Represent assignment LHS as the original lvalue AST (or a structured place path rooted at the base identifier), not as `Pattern` with a flattened synthetic string; lower the full index/field chain in one pass so scope lookup uses only the root binding.

---

### AUD-SYN-02 — Braced blocks reject valid multiline parenthesized/binary expressions — MED

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-syntax/src/parser.rs:6929-6934` and `:7395-7398`

```rust
if self.in_braced_block && self.peek().span.line > lhs.span.line {
    // ... stop at line breaks.
    break;
}
...
if self.in_braced_block && self.peek().span.line > expr.span.line {
    break;
}
```

**Observed:** Inside a braced function block, a newline inside `(...)` terminates expression/infix parsing even though the lexer suppresses newlines inside parentheses. `return (1\n + 2)` fails to parse in `{}` blocks; `b = a\n + 1` and multiline list literals also fail.
**Expected:** Parenthesized/multiline expressions must parse identically in braced and indented blocks.
**Repro (`/tmp/po-audit/sub1/f2_braced.oven`):**

```oven
level L1
fn f() -> Int {
  return (1
    + 2)
}
```

Command:
`compiler/target/release/oven --format plain check /tmp/po-audit/sub1/f2_braced.oven`

Real output:

```text
Parse failed on `/tmp/po-audit/sub1/f2_braced.oven` (2 error(s)):
  [E_SYN_UNEXPECTED_TOKEN] expected ')', found '+'
```

**Control:** `/tmp/po-audit/sub1/f2_indented_control.oven` with the same expression in an indented block → `ProofOven Check [✓ OK]`, exit 0. Also `indented_multiline_op.oven` / `indented_multiline_paren.oven` pass while `braced_multiline_op.oven`, `braced_multiline_index.oven`, and `braced_multiline_list.oven` fail with `expected expression, found '+'` / `expected ']'`.
**Family instances:** both `in_braced_block` line-break checks at `parser.rs:6929` (infix loop) and `parser.rs:7395` (postfix chain), plus any statement-termination logic that stops purely on line change without consulting bracket nesting.
**General fix:** Gate the braced-block line-break stop on bracket/paren depth being zero (and not inside a line-continuation context); have the lexer emit explicit continuation/indent tokens or the parser track `paren_depth`/`bracket_depth` through its Pratt/postfix loops.

---

### AUD-SYN-03 — Contextual keyword `using` rejected as a call argument — LOW

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-syntax/src/parser.rs:8128-8137` (`parse_single_call_arg`)

```rust
fn parse_single_call_arg(&mut self) -> CallArg {
    if self.check_kw("using") {
        let tok = self.peek().clone();
        self.error_at(tok.span,
            "`using` overrides must appear at the start of a call argument list".to_string(), ...);
        self.advance();
    }
```

**Observed:** `f(using)` and `f(using = 1)` fail at parse time even though `using` is accepted as an ordinary variable/parameter name.
**Expected:** `using` is contextual; when used as a value/argument identifier (not followed by an override binding) it should parse as an identifier.
**Repro (`/tmp/po-audit/sub1/f10_using_positional.oven`):**

```oven
level L1
fn f(x: Int) -> Int:
  return x
fn g(using: Int) -> Int:
  return f(using)
```

Command:
`compiler/target/release/oven --format plain check /tmp/po-audit/sub1/f10_using_positional.oven`

Real output:

```text
[E_SYN_UNEXPECTED_TOKEN] `using` overrides must appear at the start of a call argument list
```

Named variant `/tmp/po-audit/sub1/f10_using_named.oven` (`f(using = 1)`) fails with the same error.
**Control:** `/tmp/po-audit/sub1/neg_using_param.oven` (`fn f(using: Int) -> Int: return using + 1`) → `ProofOven Check [✓ OK]`.
**Family instances (exact):** `parser.rs:8128-8137` `parse_single_call_arg` rejects any argument token `using` at `:8129-8136`; the accepted leading-override path is `parser.rs:8055-8075` (`check_kw("using") && ident && '='` at `:8060`), so `using` is valid only when followed by `name =` at the start of the argument list, not as a plain identifier/named argument (or any nested call argument parsed through `parse_single_call_arg`).
**General fix:** Only treat `using` as the override keyword when it is followed by an identifier and `=` (and only in the override prefix position); otherwise parse it as a normal identifier expression/argument.

---

### AUD-IR-01 — `algebra` bodies leak into outer scope; lowering does not namespace algebra members — MED

**Class:** `INCOMPLETE-SILENT`
**Where:** `compiler/crates/proofoven-ir/src/typecheck.rs:8521-8526` and `compiler/crates/proofoven-ir/src/lower.rs:593-603`

```rust
TopDecl::Algebra { name, body, .. } => {
    out.insert(name.clone());
    collect_scope_declared_names(body, out);
}
```

```rust
TopDecl::Algebra { attrs, name, params, body, .. } => {
    ...
    self.visit_top_decls(body); // module_path / namespace not pushed
}
```

**Observed:** Declarations inside `algebra G : ...:` are inserted into the enclosing scope: outer code can reference `HIDDEN` from inside `G`. Two algebras each defining `helper` produce two unqualified `helper` Big-O entries (`helper: O(1) · helper: O(1)`), and lowering visits algebra bodies without a namespace.
**Expected:** Module/scheme/algebra members should be scoped to their declaration; outer code must not see `G.HIDDEN` as unqualified `HIDDEN`, and `A.helper` / `B.helper` must be distinct lowered names.
**Repro (`/tmp/po-audit/sub1/f4_algebra_scope.oven`):**

```oven
level L1
algebra G : PrimeOrderGroup(lambda):
  const HIDDEN = 42
const X = HIDDEN
```

Command:
`compiler/target/release/oven --format plain check /tmp/po-audit/sub1/f4_algebra_scope.oven`

Real output: `ProofOven Check [✓ OK]`, `0 error(s), 0 warning(s)`, exit 0.

**Control:** `/tmp/po-audit/sub1/f4_module_control.oven` with `module G:` instead of `algebra G:` → `[E_NAME_UNDEFINED] undefined identifier 'HIDDEN'`.
IR collision repro `/tmp/po-audit/sub1/f4_algebra_ir.oven` (two algebras each `fn helper(x: Byte) -> Byte [constant_time]: return x`):
`compiler/target/release/oven --format plain compile /tmp/po-audit/sub1/f4_algebra_ir.oven`

```text
• Big-O     : helper: O(1) · helper: O(1)
```

**Family instances:** `typecheck.rs:8521-8524` (`collect_scope_declared_names` for `Algebra`; compare the fixed `Module`/`Scheme` arms above at `:8515-8520`), `lower.rs:593-603` (`visit_top_decl` for `Algebra`; compare `Scheme`/`Module` which push `current_scheme`/`module_path`). DCL-07/DCL-08 fixed modules/schemes but left algebra unscoped.
**General fix:** Treat `algebra` as a namespace scope in both the declaration collector and lowering/name-mangling (same shared qualified-name mangler used for modules/schemes); only the algebra name should be inserted in the outer scope.

---

### AUD-TYP-01 — Static `Byte` range check misses negated literals — LOW

**Class:** `INCOMPLETE-SILENT`
**Where:** `compiler/crates/proofoven-ir/src/typecheck.rs:10642-10661`

```rust
CanonType::Byte => {
    if let Expr::Int(n) = expr {
        if *n < 0 || *n > 255 {
            diags.push(... "expects `Byte`, but integer literal `{n}` is outside 0..=255" ...);
            return;
        }
    }
}
```

**Observed:** `const B: Byte = -1` passes `oven check` with 0 errors because the AST node is `Expr::Unary(Neg, Int(1))`, not `Expr::Int(-1)`. Runtime immediately rejects the constant (`Byte value out of range: -1`), so `check` and `eval` disagree.
**Expected:** `check` rejects `-1` with `E_TYPE_MISMATCH` just like `256`.
**Repro (`/tmp/po-audit/sub1/f9_byte_neg.oven`):**

```oven
level L1
const B: Byte = -1
```

Command: `compiler/target/release/oven --format plain check /tmp/po-audit/sub1/f9_byte_neg.oven`
Real output: `ProofOven Check [✓ OK]`, `0 error(s), 0 warning(s)`, exit 0.
Runtime (`/tmp/po-audit/sub1/f9_byte_neg_l0.oven`): `✗ FAIL ... Byte value out of range: -1 is not in 0..=255`.

**Control:** `/tmp/po-audit/sub1/f9_byte_256_control.oven` (`const B: Byte = 256`) → `[E_TYPE_MISMATCH] const 'B' expects \`Byte\`, but integer literal \`256\` is outside 0..=255`.
**Family instances (exact):** `typecheck.rs:10642-10660` `CanonType::Byte` checks only `Expr::Int`, missing `Expr::Unary(Neg, Int)` (the reported `-1`), folded constant expressions, and all non-`Int` numeric nodes. The neighboring `CanonType::Bits(Some(w))` branch (`typecheck.rs:10583-10640`) has the same `Expr::Int`/`Expr::BigInt` literal-only shape (`:10585`, `:10604`), misses `Expr::Unary(Neg, ...)` and folded constants, and only checks `Expr::Bits` width mismatch at `:10624-10640`; `CanonType::Word` is not handled in this literal-fit match at all (`_ => {}` at `:10661`).
**General fix:** Centralize constant-literal evaluation (unary minus, arithmetic, `BigInt`) before range/fit checks, and test the canonical integer value rather than only `Expr::Int`.

---

### AUD-TYP-02 — Static check accepts positional+named duplicate parameter binding — LOW

**Class:** `INCOMPLETE-SILENT`
**Where:** `compiler/crates/proofoven-ir/src/typecheck.rs:11649-11676` (`check_call_arity`)

```rust
for a in args {
    if let Some(n) = &a.name { ... named_args.insert(n.as_str()); }
    else { pos_count += 1; }
}
```

**Observed:** Duplicate named arguments (`add2(a=1, a=2)`) are rejected at parse time, but `add2(1, a=2, b=3)` passes `oven check` with 0 errors and fails at runtime with `duplicate argument for parameter 'a'`.
**Expected:** Static call binding must reject supplying the same parameter both positionally and by name (overlap check required).
**Repro (`/tmp/po-audit/me/dup_overlap.oven`, identical to `/tmp/po-audit/sub1/f7_named_dup.oven`):**

```oven
level L1
fn add2(a: Int, b: Int) -> Int:
  return a + b
fn caller() -> Int:
  return add2(1, a = 2, b = 3)
```

Command: `compiler/target/release/oven --format plain check /tmp/po-audit/me/dup_overlap.oven`
Real output: `ProofOven Check [✓ OK]`, `0 error(s), 0 warning(s)`, exit 0.
Runtime (`/tmp/po-audit/sub1/f7_named_dup_l0.oven`): `✗ FAIL   duplicate argument for parameter 'a'`.

**Control:** `/tmp/po-audit/me/dup_named.oven` (`add2(a=1, a=2)`) → parse error `duplicate named argument 'a' in call`. This is an incomplete fix of `SYN-20`.
**Family instances (exact):** `typecheck.rs:11639-11706` `check_call_arity` accumulates `pos_count` at `:11674` and `named_args` at `:11672`, but only checks `pos_count > sig.max_arity()` at `:11678` and missing required args at `:11698-11706`; it never verifies that a named arg does not bind a parameter already filled positionally. This affects both required and defaulted parameters in the same loop (`sig.params` at `:11651`, `:11699-11704`).
**General fix:** In `check_call_arity`, map positional arguments to the first non-named parameter slots (honoring defaults/rules) and reject any named argument whose parameter is already filled positionally.

---

### AUD-GF-01 — `GF(2^n, poly)` silently supplies an implicit `x^n` for low-degree polynomials — HIGH

**Class:** `INCOMPLETE-SILENT`, `DRIFT`
**Where:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:1577-1607`

```rust
let top = BigInt::from(1u8) << (deg as usize);
let limit = &top << 1usize;
if p_big >= limit { ... "expected degree {deg} (top bit ... must be present ...)" ... }
let low_big = if (&p_big & &top) != BigInt::zero() { &p_big - &top } else { p_big.clone() };
...
if deg < 64 { (1u64 << deg) | low } else { low }
```

**Observed:** Passing any polynomial of degree `< n` (or integer `< 2^n`) is accepted and treated as `x^n + poly`. Thus `GF(2^8, 0x1b)` (degree 4, reducible `x^4+x^3+x+1`) is silently interpreted as the AES field polynomial `x^8+x^4+x^3+x+1 = 0x11b`; similarly `GF(2^4, 0x3)` equals `GF(2^4, 0x13)`. The returned descriptor is `deg: 8, poly: 283` (`0x11b`).
**Expected:** `doc/stdlib/math-and-algebra.md:85` states: “The modulus degree must match `k` (so `GF(8, 0x11B)` is rejected rather than silently truncated) and the polynomial must be irreducible over `GF(2)`.” A low-degree polynomial (especially reducible `0x1b`) must be rejected, not silently promoted to a different irreducible `x^n + low` field. This makes the `STD-11` fix incomplete (`specs/14-language-audit-remediation/plan.md:363` marked fixed).
**Repro (`/tmp/po-audit/me/gf_lowpoly.oven`):**

```oven
level L1
field F = GF(2^8, 0x1b)
print(F(0x57) * F(0x83))
```

Command:
`compiler/target/release/oven --format plain roast /tmp/po-audit/me/gf_lowpoly.oven`

Real output:

```text
Output
GF(2^8)(0xc1)
```

Direct one-liners:
`compiler/target/release/oven --format plain eval 'GF(2^8, 0x1b)'`

```text
{__type: "GFField", deg: 8, order: 256, poly: 283}
```

`compiler/target/release/oven --format plain eval 'GF(2^8, 0x1b) == GF(2^8, 0x11b)'` → `true`
`compiler/target/release/oven --format plain eval 'GF(2^4, 0x3) == GF(2^4, 0x13)'` → `true`
`compiler/target/release/oven --format plain eval 'GF(2^4, 0x1b)'` → `error: GF(2^4) polynomial 0x1b is reducible over GF(2)` (only when `p_big` already has degree ≥ n or when `x^n+low` is tested).

**Control:** `GF(2^8, 0x211b)` → `error: GF(2^8) polynomial 0x211b has degree 12, expected degree 8 ...`; `GF(2^4, 0x1b)` → `error: ... is reducible over GF(2)`. Also `GF(2^8, 0x11b)` produces the same descriptor as the wrongly promoted `0x1b`.
**Family instances (exact):** `math.rs:1577-1607` `GF` constructor; the parser rewrite at `proofoven-syntax/src/parser.rs:7427-7435` calls `fold_gf2_poly` (`parser.rs:8195-8220`) to turn `X^n + ...` polynomial expressions into masks, so omitting the `X^n` term yields a low-degree `poly`; `math.rs` `GF` one-arg default exists only for `deg == 8` (`:1595-1600`). The same low-degree `poly` handling also feeds `gf_mul_poly`/`gf_inv_poly`/`gf_pow_poly` (`:547-637`) and `GF` field extraction (`:685-704`). Any user passing a low-degree modulus gets another field (e.g. `GF(2^8,0x1b)` becomes `0x11b`).
**General fix:** In `GF(2^n, poly)`, require the polynomial bit at position `n` to be set (`(p_big & top) != 0`) and reject `p_big < top` (or explicitly document and test a separate low-mask constructor); always validate the exact supplied polynomial against irreducibility after enforcing `degree == n`.

---

### AUD-EVAL-01 — Typed protocol-message encoding corrupts non-primitive message values — HIGH

**Class:** `INCOMPLETE-SILENT`
**Where:** two duplicated codecs in the evaluator stdlib:
- `compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs:3545-3585` (`encode_typed_msg_l0` fallback `:3577-3583`), `:3587-3605` (`decode_typed_msg_l0` tag `0x01` at `:3592`), dispatch at `:3781-3793`.
- `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:277-317` (`encode_typed_msg` fallback `:309-315`), `:319-339` (`decode_typed_msg` tag `0x01` at `:322`); call sites `:486,623,844,981,1361,1483,1852,1900,2212,2230`.

```rust
other => {
    let bs = value_to_bytes_compact(other)?;
    let mut out = Vec::with_capacity(1 + bs.len());
    out.push(0x01); // same tag as Bytes
    out.extend_from_slice(&bs);
    Ok(out)
}
...
0x01 => Value::Bytes(payload.to_vec()),
```

**Observed:** `encode_typed_msg_l0` only handles `Bytes`, `Str`, `Int/BigInt`, and `Bool`. Lists, maps, tuples, floats, and all other types fall through to tag `0x01` (the `Bytes` tag). `decode_typed_msg_l0` returns `Value::Bytes` for tag `0x01`. Thus a `List` message `[1,2,3]` encrypted through `TLP` (or `BroadcastEnc`, `TraitorTracing`, `ABE`, `iO.sw_pke`, `LatticeTLP`) decrypts to `0x010203` `Bytes`, not `[1,2,3]`.
**Expected:** The typed message codec is used by the self-hosted protocol modules to preserve any supported value type across AEAD lock/unlock or encrypt/decrypt round-trips; round-trip must return the original value/type. Primitive controls (`Str`, `Int`) round-trip correctly, isolating the fallback as the bug.
**Repro (`/tmp/po-audit/sub2/tlp_msg.oven`):**

```oven
level L1
import std.adv.TLP
msg = [1, 2, 3]
(a, c) = TLP.lock(msg, 1, 15, 8)
r = TLP.unlock(a, c, 1, 15)
print("result=" || str(r))
print("expected=" || str(msg))
print("display_equal=" || str(str(r) == str(msg)))
print("bytes_hex=" || r.to_hex)
print("equals_bytes=" || str(r == hex"010203"))
(a2, c2) = TLP.lock("abc", 1, 15, 8)
print("str_control=" || str(TLP.unlock(a2, c2, 1, 15)))
(a3, c3) = TLP.lock(42, 1, 15, 8)
print("int_control=" || str(TLP.unlock(a3, c3, 1, 15)))
```

Command:
`compiler/target/release/oven eval --format plain --seed 1 /tmp/po-audit/sub2/tlp_msg.oven '1'`

Real output:

```text
result=0x010203
expected=[1, 2, 3]
display_equal=false
bytes_hex=010203
equals_bytes=true
str_control=abc
int_control=42
1
```

**Control:** same repro's `str_control=abc`, `int_control=42`; direct `__l0_encode_typed_msg`/`__l0_decode_typed_msg` not exposed, but `TLP` controls suffice.
**Family instances (all concrete locations):**
- `self_hosted.rs:3545-3585` (`encode_typed_msg_l0` fallback `other => 0x01` at `:3577-3583`), `:3587-3605` (`decode_typed_msg_l0` tag `0x01 -> Bytes` at `:3592`), dispatch `__l0_encode_typed_msg`/`__l0_decode_typed_msg` at `:3781-3793`.
- `frontier.rs:277-317` (`encode_typed_msg` fallback `other => 0x01` at `:309-315`), `:319-339` (`decode_typed_msg` tag `0x01 -> Bytes` at `:322`); callers in `frontier.rs:486,623` (TraitorTracing), `:844,981` (BroadcastEnc), `:1361,1483` (ABE), `:1852,1900` (iO/SW-PKE), `:2212,2230` (VDF/TLP).
- `.oven` callers of `__l0_*_typed_msg`: `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:133,170,416,490,560,630`; `frontier_advanced.oven:487,597,881,892`; `pq_tlp.oven:157,239,327`.
- `value_to_bytes_compact` itself flattens lists/maps differently at `compiler/crates/proofoven-eval/src/stdlib/mod.rs:131-211`, so extending only the fallback tag without a real tagged codec would remain lossy.
**General fix:** Implement a complete deterministic typed codec with distinct tags for every value kind (list, tuple, set, map, bytes, str, bool, int/bigint, unit, float, field/ring elements, EC points) and a decoder that reconstructs the exact type; reject unsupported values during encoding instead of tagging them as `Bytes`.

---

### AUD-EC-01 — Ristretto255 point serialization is byte-reversed Ed25519, not RFC 9496 — HIGH

**Class:** `DRIFT`
**Where:** `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2067-2079`, `:2694-2697`

```rust
fn ed_affine_to_be_bytes(x: Fp25519, y: Fp25519) -> [u8; 32] {
    let y_limbs = y.to_canonical_u64x4();
    ...
    out[0..8].copy_from_slice(&y_limbs[3].to_be_bytes());
    out[8..16].copy_from_slice(&y_limbs[2].to_be_bytes());
    out[16..24].copy_from_slice(&y_limbs[1].to_be_bytes());
    out[24..32].copy_from_slice(&y_limbs[0].to_be_bytes());
    if (x_limbs[0] & 1) == 1 {
        out[0] |= 0x80;
    }
    out
}
...
"Ristretto255" => {
    let x = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
    let y = Fp25519::from_value(m.get("y").ok_or("missing y")?)?;
    Ok(ed_affine_to_be_bytes(x, y).to_vec())
}
```

(`to_canonical_u64x4` limbs are little-endian; copying limb 3 first with `to_be_bytes` byte-reverses the standard 32-byte little-endian encoding.)

**Observed:** `Ristretto255.identity().to_hex` = `0000...0001`, `Ristretto255.G.to_hex` = `6666...6658`. These are the byte-reversed Ed25519 encodings of identity (`0100...00`) and the Ed25519 basepoint (`5866...66`), not RFC 9496 Appendix A.1 ristretto255 encodings.
**Expected:** RFC 9496 Appendix A.1 ristretto255 canonical encodings: `B[0]` (identity) = 32 zero bytes `0000000000000000000000000000000000000000000000000000000000000000`; `B[1]` (basepoint) = `e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76`; `B[2]` (`2*B`) = `6a493210f7499cd17fecb510ae0cea23a110e8d5b901f8acadd3095c73a3b919`.
**Repro (`/tmp/po-audit/sub2/ristretto_kat.oven`):**

```oven
level L1
print("B0=" || Ristretto255.identity().to_hex)
print("B1=" || Ristretto255.G.to_hex)
print("B2=" || (Ristretto255.G + Ristretto255.G).to_hex)
```

Command:
`compiler/target/release/oven eval --format plain --seed 1 /tmp/po-audit/sub2/ristretto_kat.oven '1'`

Real output:

```text
B0=0000000000000000000000000000000000000000000000000000000000000001
B1=6666666666666666666666666666666666666666666666666666666666666658
B2=2260cdf3092329c21da25ee8c9a21f5697390f51643851560e5f46ae6af8a3c9
```

**Control:** `/tmp/po-audit/me/ristretto_control.oven`: `R_identity=...0001`, `P384_identity=00`, `P256_identity=00`; P256/P384 SEC1 encodings (`to_hex`/`to_bytes`) match Python `cryptography`/SEC1, showing the defect is Ristretto-specific.
**Family instances (exact locations):** `crypto.rs:2068-2080` `ed_affine_to_be_bytes` (byte-reversed `y_limbs[3..0]` at `:2072-2075`, sign bit in `out[0]` at `:2076-2078`), `:2661-2700` `ec_point_to_bytes` Ristretto arm `:2694-2698`, `:2703-2705` `ec_point_to_hex`; consumers include `value_to_bytes_compact` Map/EC branch `stdlib/mod.rs:193-196`, `vm.rs:2827` `.to_hex`, `eval.rs:4417` EC `.to_hex`, `stdlib/mod.rs:802` (`ec_point_to_bytes`), `crypto.rs:7031` (`__l0_ec_bytes`-equivalent Rust path), `self_hosted.rs:3740-3742` `__l0_ec_bytes`, `self_hosted.rs:2310-2311,2366-2367` DLEQ/signature transcripts, `frontier.rs:596,940,2375-2376,2443-2444,2577-2578`, `crypto.rs:5399,5419,5426` BSGS/DLEQ keying and `:4548-4549,4708,4837,4927` transcript/Fiat-Shamir hashing, and `.oven` callers `frontier_modes.oven:210-211,422,428,468,476,573,578,619-620`, `frontier_advanced.oven:141-142`. Any serialization of Ristretto points via this helper uses the same reversed encoding.
**General fix:** Implement RFC 9496 ristretto255 Encode/Decode (canonical field-element encoding of the Ristretto equivalence class, using the RFC 9496 Appendix A.1 formulas and strict canonical checks), and route all point serialization/transcript hashing through it; keep Ed25519 encoding separate if needed for Ed25519 operations.

---

### AUD-EVAL-02 — `GfElem` / `ModInt` ordering ignores field/modulus and normalized equality — MED

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-eval/src/eval.rs:9258-9294` (`compare_values`, offending arms `:9278-9289`) versus `compiler/crates/proofoven-eval/src/stdlib/mod.rs:235-274` (`values_equal`), `:427-466` (`try_values_equal`), and `:602-623` (`values_strict_equal`)

```rust
(Value::GfElem { val: x, .. }, Value::GfElem { val: y, .. }) => Ok(x.cmp(y)),
...
(Value::GfElem { val, .. }, _) => Ok(BigInt::from(*val).cmp(&value_to_bigint(b)?)),
...
(Value::ModInt { val: x, .. }, Value::ModInt { val: y, .. }) => Ok(x.cmp(y)),
...
(Value::ModInt { val, .. }, _) => Ok(val.cmp(&value_to_bigint(b)?)),
```

**Observed:** Equality normalizes `ModInt` against integers (`Z(5)(0) == 5` is true) and requires matching modulus/field for two wrapped elements; ordering ignores normalization and field/modulus:
- `Z(5)(0) == 5` true but `Z(5)(0) < 5` true (raw val 0 vs 5);
- `Z(5)(4)` vs `Z(7)(1)`: equality false, ordering `>` true;
- `GF(8, 0xb)(2)` vs `GF(8, 0xd)(2)`: equality false, both `<=` and `>=` true (different fields but same raw val, equality of ordering comparisons? Actually raw vals equal, so both comparisons true).
Arithmetic already rejects mismatched fields/moduli (`Z(5)(1)+Z(7)(1)` → `error: incompatible Z(n) moduli...`; `GF(8,0xb)(1)+GF(8,0xd)(1)` → `error: incompatible GF fields...`).
**Expected:** Ordering must be consistent with equality and domain: either compare normalized integers/field elements within one domain, or reject cross-domain/incompatible comparisons; `a == b` and `a < b` must not both hold.
**Repro (`/tmp/po-audit/sub2/ordering.oven`):**

```oven
level L1
z = Z(5)(0)
print("z_eq_5=" || str(z == 5))
print("z_lt_5=" || str(z < 5))
a = Z(5)(4)
b = Z(7)(1)
print("cross_mod_eq=" || str(a == b))
print("cross_mod_gt=" || str(a > b))
g1 = GF(8, 0xb)(2)
g2 = GF(8, 0xd)(2)
print("cross_gf_eq=" || str(g1 == g2))
print("cross_gf_le=" || str(g1 <= g2))
print("cross_gf_ge=" || str(g1 >= g2))
```

Command:
`compiler/target/release/oven eval --format plain --seed 1 /tmp/po-audit/sub2/ordering.oven '1'`

Real output:

```text
z_eq_5=true
z_lt_5=true
cross_mod_eq=false
cross_mod_gt=true
cross_gf_eq=false
cross_gf_le=true
cross_gf_ge=true
1
```

**Control:** `compiler/target/release/oven --format plain eval 'Z(5)(1)+Z(7)(1)'` → `error: incompatible Z(n) moduli: Z(5) vs Z(7)`; `GF(8,0xb)(1)+GF(8,0xd)(1)` → `error: incompatible GF fields: GF(2^3, 0xb) vs GF(2^3, 0xd)`. Equality controls: `Z(5)(6) == Z(5)(1)` true (normalized), showing equality contract.
**Family instances (exact):** `eval.rs:9258-9294` `compare_values`: `GfElem`/`GfElem` at `:9278`, `GfElem` cross-type at `:9282-9283`, `ModInt`/`ModInt` at `:9284`, `ModInt` cross-type at `:9288-9289`; called by `eval_bin_cmp` at `eval.rs:9657` (used from `eval_order_expr` `:9250-9255` and VM-via-`eval_bin_cmp` relation path) and by `sort` at `stdlib/math.rs:2495`. Equality is implemented separately at `stdlib/mod.rs:235-274` (`values_equal`), `:427-466` (`try_values_equal`), and `:602-623` (`values_strict_equal`); no VM-specific `compare_values` copy exists in `vm.rs`.
**General fix:** Make comparison dispatch domain-aware exactly like equality/arithmetic: require same modulus/field for wrapped elements, normalize integer operands modulo the modulus (or reject cross-type comparisons), and return `Err(incomparable_values_error)` for incompatible domains. Share one canonical `compare`/`eq` implementation between AST and VM.

---

### AUD-MAT-01 — `mat_mul`, `rref`, and `inv` builtins ignore `Matrix` field metadata — HIGH

**Class:** `TYPE-ERASURE`
**Where:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:2054-2065` (`mat_mul`), `:2183-2191` (`rref`), `:2233-2250` + `:2250-2290` (`inv`)

```rust
let a = read_matrix_big(&pos_args[0])?; // extracts raw BigInt cells, drops Matrix.field
...
Ok(matrix_big_to_value(mat_mul_big(&a, &b, p.as_ref())?))
...
let p = pos_args.get(1).map(value_to_bigint).transpose()?.unwrap_or_else(default_field_prime);
let (reduced, _) = rref_mod(m, &p)?;
...
let p = pos_args.get(1).map(value_to_bigint).transpose()?.unwrap_or_else(default_field_prime);
// inv() uses rref_mod with default_field_prime (BN254)
```

**Observed:** `Matrix(GF(2^8, 0x11B), ...)` metadata is discarded by the named builtins. For a matrix `S = [[1,2,3],[4,5,6],[5,7,5]]` over `GF(2^8, 0x11B)`, row 3 = row 1 XOR row 2 so `det(S) = 0` and `S` is singular; `det(S)` correctly prints `GF(2^8)(0x00)`, but:
- `rref(S)` returns `[[1,0,0],[0,1,0],[0,0,1]]` (identity over the wrong/default integer path);
- `inv(S)` returns a 3×3 matrix of huge integers (computed mod BN254, not over GF(2^8)) instead of rejecting singularity;
- `mat_mul(M, M)` returns plain integers (`[[7607, 4142],[436, 17199]]`) instead of GF(2^8) elements, while `M * M` returns the correct `[[GF(2^8)(0x83),...]]`.
Even for an invertible `M = Matrix(F, [[1,2],[3,4]])`, `inv(M)` returns BN254 integers while `M^-1` returns the correct GF elements `[[0x02,0x01],[0x8c,0x8d]]`.
**Expected:** Docs (`docs/stdlib/math-and-algebra.md:129-135`) describe `Matrix(F, rows)` and `mat_mul`/`rref`/`inv`/`det` as operations over `F`; field-aware operator/`det` paths already work. `mat_mul`/`rref`/`inv` must use `Matrix.field` (and return a typed `Matrix` over that field) or reject field-typed matrices when no explicit compatible modulus is supplied.
**Repro (`/tmp/po-audit/me/gf_matrix.oven`):**

```oven
level L1
F = GF(2^8, 0x11B)
M = Matrix(F, [[0x57, 0x13], [0x02, 0x83]])
S = Matrix(F, [[1, 2, 3], [4, 5, 6], [5, 7, 5]])
print("op_mul=" || str(M * M))
print("builtin_mat_mul=" || str(mat_mul(M, M)))
print("det_S=" || str(det(S)))
print("rref_S=" || str(rref(S)))
print("inv_S_first=" || str(inv(S)[0][0]))
print("op_inv_first=" || str((M^-1)[0][0]))
print("builtin_inv_first=" || str(inv(M)[0][0]))
```

Command:
`compiler/target/release/oven --format plain roast /tmp/po-audit/me/gf_matrix.oven`

Real output:

```text
op_mul=[[GF(2^8)(0x83), GF(2^8)(0x88)], [GF(2^8)(0xb3), GF(2^8)(0xb9)]]
builtin_mat_mul=[[7607, 4142], [436, 17199]]
det_S=GF(2^8)(0x00)
rref_S=[[1, 0, 0], [0, 1, 0], [0, 0, 1]]
inv_S_first=9120101196599698009269335727190531286895151833506680976540918411073253539839
op_inv_first=GF(2^8)(0x07)
builtin_inv_first=7025665420435425430082788568290168586393814297378014016825746321353587267807
```

(Also `/tmp/po-audit/sub2/gf_matrix_builtins.oven` showed `inv_S` is a full 3×3 matrix of BN254 integers for the singular `S`.)

**Control:** `/tmp/po-audit/sub2/inv_gf.oven` (`M = Matrix(GF(2^8,0x11B), [[1,2],[3,4]])`): `M^-1` → `[[GF(2^8)(0x02), GF(2^8)(0x01)], [GF(2^8)(0x8c), GF(2^8)(0x8d)]]`, `M * M^-1` → `I`; `inv(M)` differs (BN254 integers). Also `det(S)` returns GF zero for the singular matrix.
**Family instances (exact):** `math.rs:2058-2059` (`mat_mul` calls `read_matrix_big` on both operands), `:2072` (`det` scalar/field branch), `:2184` (`rref`), `:2228` (`inv`) all route through `read_matrix_big` (`:804-837`) which reads only `data` and discards `Matrix.field`; `matrix_big_to_value` (`:1110-1116`) returns `field: None` for `mat_mul`/`inv`. `rref_mod` (`:1149-1204`) and `mat_mul_big` (`:1118-1147`) carry an `Option<&BigInt>` modulus, not `GF(2^n)` field metadata. `det` has a field-aware branch for `Value::Matrix`/field hint but the `det(M, p)` branch at `:2067-2075` is separate.
**General fix:** Factor matrix operations into a field-aware engine that reads `Matrix.field`: for `GF(2^n)` use `det_gf`/`gf_*` arithmetic, for `Z(n)` use modular arithmetic, and return typed `Value::Matrix` with the same field; for `mat_mul`/`rref`/`inv` with no explicit modulus require field metadata or reject mismatched/explicit moduli rather than defaulting to BN254.

---

### AUD-MAT-02 — Matrix row/nested assignment swallows field-coercion errors — MED

**Class:** `INCOMPLETE-SILENT`
**Where:** `compiler/crates/proofoven-eval/src/eval.rs:3648-3654`, `:9046-9050`; mirrored in `compiler/crates/proofoven-eval/src/vm.rs:4706,4877`

```rust
let v = match field {
    Some(fd) => math::coerce_into_field_desc(fd, &cell).unwrap_or(cell),
    None => cell,
};
data[i * *cols + c] = v;
```

**Observed:** `Matrix(F, rows)` construction rejects invalid cells, but assigning a whole row or a cell via index assignment discards the coercion error and stores the raw value. Then `M + M` concatenates the string cells (`"oopsoops"`) inside a `Matrix(GF(...))`, breaking field invariants.
**Expected:** Assignment into a typed matrix must perform the same coercion/error propagation as construction, rejecting invalid elements (`GF(2^2) cannot coerce Str`) or coercing valid values; never silently store an untyped value in a field matrix.
**Repro (`/tmp/po-audit/sub2/matrix_assign.oven`):**

```oven
level L1
F = GF(4, 7)
M = Matrix(F, [[0, 0], [0, 0]])
print("before=" || str(M))
M[0] = ["oops", 1]
print("after=" || str(M))
print("cell_type_display=" || str(M[0][0]))
print("add=" || str(M + M))
```

Command:
`compiler/target/release/oven eval --format plain --seed 1 /tmp/po-audit/sub2/matrix_assign.oven '1'`

Real output:

```text
before=[[GF(2^2)(0x00), GF(2^2)(0x00)], [GF(2^2)(0x00), GF(2^2)(0x00)]]
after=[["oops", GF(2^2)(0x01)], [GF(2^2)(0x00), GF(2^2)(0x00)]]
cell_type_display=oops
add=[["oopsoops", GF(2^2)(0x00)], [GF(2^2)(0x00), GF(2^2)(0x00)]]
```

**Control:** `compiler/target/release/oven --format plain eval 'Matrix(GF(4,7), [["oops", 1]])'` → `error: GF(2^2) cannot coerce Str`.
**Family instances (exact):** `eval.rs:3651` row assignment `Some(fd) => coerce_into_field_desc(...).unwrap_or(cell)`; `eval.rs:9047` nested cell assignment `unwrap_or(val)`; VM duplicate `vm.rs:4706` (row assignment) and `vm.rs:4877` (nested cell assignment) both use `.unwrap_or(cell/val)` instead of propagating the error. The surrounding blocks are `eval.rs:3648-3654`, `eval.rs:9042-9050`, `vm.rs:4704-4710`, `vm.rs:4876-4880`.
**General fix:** Propagate `coerce_into_field_desc(...)` errors with `?` in both AST and VM assignment paths (returning a clear `ControlFlow::Error`/`Result::Err`), and ensure element/row assignment maintains shape and field identity.

---

### AUD-EC-02 — P256 `is_on_curve` accepts out-of-range coordinates `>= p` — MED

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2713-2723` (compare P384 at `:2725-2741`)

```rust
"P256" => {
    ...
    let x = Fp256::from_value(m.get("x").ok_or("missing x")?)?; // reduces mod p
    let y = Fp256::from_value(m.get("y").ok_or("missing y")?)?;
    ...
    Ok(lhs == rhs)
}
```

**Observed:** A point map with `x = P256.G.x + p` (and valid `y`) is reduced modulo `p` by `Fp256::from_value`, so `P256.is_on_curve(P)` returns `true` despite `x >= p`. The same point then compares unequal to `P256.G`, but `P + P256.identity() == P256.G` is true, and `P.to_hex` encodes a non-canonical 32-byte coordinate different from `G.to_hex`. P384 has an explicit `0 <= x,y < p` check and rejects the analogous map.
**Expected:** NIST P-256 affine coordinates must satisfy `0 <= x,y < p`; non-canonical point maps/encodings must be rejected by `is_on_curve` (and any validation gate). P384 behavior is the control contract.
**Repro (`/tmp/po-audit/sub2/p256_oob.oven`):**

```oven
level L1
p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
G = P256.G
P = { "__type": "ECPoint", "curve": "P256", "inf": false, "x": G.x + p, "y": G.y }
print("is_on_curve=" || str(P256.is_on_curve(P)))
print("P_eq_G=" || str(P == G))
print("P_plus_O_eq_G=" || str(P + P256.identity() == G))
print("P_to_hex=" || P.to_hex)
print("G_to_hex=" || G.to_hex)
```

Command:
`compiler/target/release/oven eval --format plain --seed 1 /tmp/po-audit/sub2/p256_oob.oven '1'`

Real output:

```text
is_on_curve=true
P_eq_G=false
P_plus_O_eq_G=true
P_to_hex=046b17d1f1e12c4248f8bce6e563a440f277037d822deb33a0f4a13945d898c2954fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
G_to_hex=046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
```

**Control:** `/tmp/po-audit/me/p384_oob.oven` with `P384.G.x + P384.prime()` → `P384.is_on_curve(P)` prints `false`; `P256.is_on_curve(P256.G)` prints `true`.
**Family instances (concrete locations):** `crypto.rs:2713-2723` (`ec_is_on_curve` P256 branch) uses `Fp256::from_value` (`:1030-1039`, where non-negative `Int` builds canonical limbs directly and `BigInt` goes through `:1024-1027` `from_bigint` mod p); the same unguarded decoder is called by the P256 arms of `ec_neg` (`:2785-2791`), `ec_add` (`:2823-2845`), and `ec_scalar_mul` (`:2898-2914`). P384 has the explicit range check only in `ec_is_on_curve` (`:2729-2734`); its `Fp384::from_value` (`:588-597`) is likewise used without a range guard by `ec_neg` P384 (`:2793-2799`), `ec_add` P384 (`:2846-2868`), and `ec_scalar_mul` P384 (`:2916-2929`). Ristretto255 uses `Fp25519::from_value` (`:1656-1666`) and is a separate field branch.
**General fix:** Before reducing coordinates, parse x/y as `BigInt` and reject negative or `>= p` values in `ec_is_on_curve` and in all point-consuming operations/serialization; validate canonical encodings on ingest.

---

### AUD-MATH-01 — `abs(i128::MIN)` returns a negative value — LOW

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:1980-1987`

```rust
"abs" => (|| {
    let v = pos_args.first().ok_or("abs expects 1 argument")?;
    match v {
        Value::Int(n) => Ok(Value::Int(n.abs())),
        ...
```

**Observed:** Parsing the literal `-170141183460469231731687303715884105728` produces `Value::Int(i128::MIN)` (the unary-minus evaluator promotes overflow to BigInt only for `-x`), and `abs(x)` calls `i128::abs()` which wraps in release to `i128::MIN`. Output: `abs_x=-170141183460469231731687303715884105728`, `abs_lt_zero=true`, while `-x` correctly yields `+170141183460469231731687303715884105728` (BigInt).
**Expected:** `abs` must be non-negative and match unary negation's overflow promotion: `abs(i128::MIN) = 2^127 > 0`.
**Repro (`/tmp/po-audit/sub2/abs_min.oven`):**

```oven
level L1
x = -170141183460469231731687303715884105728
print("x=" || str(x))
print("abs_x=" || str(abs(x)))
print("neg_x=" || str(-x))
print("abs_lt_zero=" || str(abs(x) < 0))
print("abs_eq_neg=" || str(abs(x) == -x))
```

Command:
`compiler/target/release/oven eval --format plain --seed 1 /tmp/po-audit/sub2/abs_min.oven '1'`

Real output:

```text
x=-170141183460469231731687303715884105728
abs_x=-170141183460469231731687303715884105728
neg_x=170141183460469231731687303715884105728
abs_lt_zero=true
abs_eq_neg=false
1
```

**Control:** `compiler/target/release/oven --format plain eval 'abs(-5)'` → `5`.
**Family instances (exact):** `math.rs:1978-1990` `abs` builtin dispatches `Value::Int(n) => Value::Int(n.abs())` at `:1983` (`i128::abs` overflows at `i128::MIN`); `BigInt` path `:1984` and `Float` path `:1985` are unaffected. Unary negation uses checked promotion in `eval.rs:9081-9091`, so `-(-2^127)` does not share the bug; `math.rs:1381-1390` (`gcd`/`lcm`) uses `BigInt::abs` and is safe.
**General fix:** Use checked negation or promote to `BigInt`: `n.checked_abs().map(Value::Int).unwrap_or_else(|| bigint_to_value(BigInt::from(*n).abs()))`.

---

### AUD-LEAN-01 — `audit-axioms` scanner bypass via Lean character literal `'"'` — HIGH

**Class:** `FAIL-OPEN`
**Where:** `compiler/crates/proofoven-lean-bridge/src/audit.rs:13-67` (`strip_comments_and_strings`), used by `extract_declared_axioms` (`:239-270`), `extract_qualified_theorems` (`:140-234`), and `contains_sorry_token` (`:82-100`).

```rust
if bytes[i] == b'"' {
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
        } else if bytes[i] == b'"' {
            i += 1;
            break;
        } else {
            ...
            i += 1;
        }
    }
    out.push(' ');
    continue;
}
```

The scanner handles Lean string literals but not character literals. A source line `def quoteChar : Char := '"'` contains an odd raw `"` that the scanner treats as the start of a string, so it swallows the remainder of the file (or until another `"`) and never sees declarations after it.

**Observed:** Copy the Lean tree and add an imported module containing `def quoteChar : Char := '"'`, `axiom hiddenEvilAxiom : False`, and `theorem dummyAfterAxiom : True := trivial`, imported from `ProofOven/Kernel.lean`. `oven audit-axioms` reports `ok: true`, `forbidden_axioms: []`, no `HiddenQuoteAudit` theorems in `checked_theorems` (still 783), exit 0.
**Expected:** `strip_comments_and_strings` must treat Lean character literals (`'a'`, `'"'`, `'\\'`, `'\n'`, `'\xNN'`, `'\uNNNN'`) as literals before looking for string starts; the scanner must report `hiddenEvilAxiom` as forbidden and audit `dummyAfterAxiom` (exit 5/failed).
**Repro:** `/tmp/po-audit/sub3/lean_audit/ProofOven/Kernel/HiddenQuoteAudit.lean`:

```lean
namespace ProofOven.Kernel.HiddenQuoteAudit

def quoteChar : Char := '"'

axiom hiddenEvilAxiom : False

theorem dummyAfterAxiom : True := trivial

end ProofOven.Kernel.HiddenQuoteAudit
```

with `import ProofOven.Kernel.HiddenQuoteAudit` appended to `/tmp/po-audit/sub3/lean_audit/ProofOven/Kernel.lean`.
Command:
`compiler/target/release/oven audit-axioms --lean-root /tmp/po-audit/sub3/lean_audit --format json` (RC 0)

Parsed JSON summary:

```text
ok True
forbidden []
hidden_checked []
all checked count 783
```

**Control:** Copy the same tree to `/tmp/po-audit/me/lean_ctl` and replace only `def quoteChar : Char := '"'` with `def quoteChar : Char := 'a'`. Command:
`compiler/target/release/oven audit-axioms --lean-root /tmp/po-audit/me/lean_ctl --format json`

```text
RC=5
ok False
forbidden ['ProofOven.Kernel.HiddenQuoteAudit.hiddenEvilAxiom']
hidden_checked ['ProofOven.Kernel.HiddenQuoteAudit.dummyAfterAxiom']
```

**Family instances (all call sites):** `compiler/crates/proofoven-lean-bridge/src/audit.rs:13-72` `strip_comments_and_strings` is called by `contains_sorry_token` at `:83`, `extract_soundness_theorems` at `:102`, `extract_qualified_theorems` at `:147`, and `extract_declared_axioms` at `:245`; each scanner therefore misses tokens after a char literal such as `'"'`. Any Lean source containing a char literal with a quote/backslash before a forbidden `axiom`/`sorry`/`theorem` declaration can hide it from the corresponding audit pass.
**General fix:** Implement a proper Lean lexer for comments, nested block comments, string literals, char literals, raw/quoted identifiers, and nested interpolation if applicable; distinguish `'` char literals from identifier primes (`foo'`) by lookahead (e.g., `'c'` or `'\...'`), and add regression tests with `'\"'`, `'\\'`, and an `axiom`/`sorry` after a char literal. Prefer scanning tokens with offsets/source spans rather than flattening to text.

---

### AUD-BOUND-01 — `2^lambda / 2^lambda = 1` accepted as `negl(lambda)` — HIGH

**Class:** `FAIL-OPEN`
**Where:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1609-1612` (`negl_covers`), with `Div` parsing at `:1765-1769`.

```rust
let negl_covers = claimed.exact_stat_terms.keys().any(|ct| match ct {
    StatTerm::Negl(p) => p == pow2_sym || p == "lambda",
    _ => false,
});
...
if let Some((pow2_sym, pow2_offset)) = parse_pow2_expr(&rhs.node) {
    ...
    out.insert_stat_term(StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
}
```

`negl_covers` checks only that the denominator's symbolic exponent name matches (`lambda`), not that the numerator is a lower-order function of `lambda` or a `Negl` term. Any symbolic expression over `2^lambda` in the numerator is then considered covered by `negl(lambda)`. The test `2^lambda / 2^lambda` is the constant `1`.

**Observed:** `bound: negl(lambda)` with hop loss `2^lambda / 2^lambda` produces `PAR-BAKED`, `bound valid`, exit 0. (The proof itself is an admitted `stat_tvd` at L2, but the bound checker specifically marks the non-negligible `1` loss as covered by `negl(lambda)`; at L3/semantic proof paths the same check accepts the bound.)
**Expected:** `2^lambda / 2^lambda = 1` is not negligible; `negl(lambda)` must reject it (or only cover terms whose numerator is at most a constant/negligible factor when denominator is `2^lambda`). `negl(lambda)` is an asymptotic statement over `lambda`, not a wildcard for every ratio with denominator `2^lambda`.
**Repro (`/tmp/po-audit/sub3/negl_one.oven`):**

```oven
level L2
module M(lambda = 128):
  game Real:
    x <-$ Z_q
    return x
  game Ideal:
    y <-$ Z_q
    return y
  theorem t
    claim: Real ~=_s Ideal
    bound: negl(lambda)
  proof:
    Real ~> Ideal by stat_tvd (fake) | loss: 2^lambda / 2^lambda
```

Command:
`compiler/target/release/oven bake /tmp/po-audit/sub3/negl_one.oven --format plain --no-lean`

Real output:

```text
== ProofOven Bake [◐ PAR-BAKED [232ms]] ==
  [◐ PAR-BAKED] t  claimed=`negl(lambda)`  summed=`2^lambda / 2^lambda`  (bound valid)
```

**Control:** `/tmp/po-audit/sub3/negl_const.oven` with `loss: 1 / 2^16`:
`compiler/target/release/oven bake /tmp/po-audit/sub3/negl_const.oven --format plain --no-lean`

```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT] ==
  [🔥 BURNT] t  claimed=`negl(lambda)`  summed=`1 / 2^16`  (bound INVALID)
[E_REDUCTION_FALSIFIED] ... constant advantage loss 1 / 2^16 exceeds claimed constant 0
```

**Family instances (exact):** `bound_algebra.rs:1609-1612` `negl_covers` (accepts any `Negl(p)` with `p == pow2_sym || p == "lambda"`); related `check_le` statistical branches at `:1590-1634` (`Pow2Ratio` vs `Pow2Ratio` ratio_covers `:1613-1620`, `Negl` matching `:1624-1627`, `Raw` `:1628-1638`); `parse_bound_ast` ratio construction at `:1752-1771` (`Div` -> `Pow2Ratio`) and `negl` term construction at `:1856-1864`. Any bound expression `f(lambda) / 2^lambda` with non-negligible numerator (e.g. `1/2^lambda` vs `1`, `q_H / 2^lambda`, or constant `2^k/2^lambda`) is accepted as covered by `negl(lambda)` whenever `pow2_sym == "lambda"`.
**General fix:** Represent asymptotic classes structurally (`Negl(sym)` with an explicit upper-bound/degree proof) and require `negl_covers` to prove numerator growth is subexponential (or that the term is an explicit `Negl`/`2^{-Omega(lambda)}` term). At minimum reject ratios whose numerator is not a `Negl`/lower-degree term and normalize/simplify constant ratios like `2^lambda/2^lambda = 1` before comparing. Make undeclared symbols errors rather than passing `p == "lambda"`.

---

### AUD-VERD-01 — Undeclared module-qualified scheme claim resolves by leaf name alone — MED

**Class:** `NAME-BASED`
**Where:** `compiler/crates/proofoven-cli/src/bake.rs:1928-1932` (`validate_claim_notion_resolution`)

```rust
let scheme_leaf = loc.scheme_name.rsplit('.').next().unwrap_or(&loc.scheme_name);
let scheme_ok = scheme_names.contains(&loc.scheme_name)
    || scheme_names.iter().any(|n| {
        n == scheme_leaf || n.rsplit('.').next() == Some(scheme_leaf)
    });
```

**Observed:** A theorem in module `A` claims `B.Foo is IND_CPA`; there is no `B.Foo`, only `A.Foo`. `validate_claim_notion_resolution` accepts because `Foo` leaf matches, emits no `E_PROVER_UNBOUND_GAME`; `oven check` returns 0 errors / 1 unrelated warning (exit 0). `bake` only emits `W_PROVER_UNBOUND_GAME` as a warning instead of erroring on the unresolved qualified name.
**Expected:** A qualified claim `B.Foo` must resolve to a declared `B.Foo` in scope (or `A.Foo` only if written unqualified and uniquely in scope); a non-existent module-qualified scheme must be `E_PROVER_UNBOUND_GAME` error. Leaf-name matching across different module qualifiers is unsound because the proof/claim is attributed to a different scheme.
**Repro (`/tmp/po-audit/sub3/scheme_leaf.oven`):**

```oven
level L2
module A:
  scheme Foo is SymEnc:
    type Key = Bits(128)
    type Msg = Bits(128)
    fn encrypt(m, k): m xor k
    fn decrypt(c, k): c xor k
    fn keygen(): 0
  theorem t
    claim: B.Foo is IND_CPA
    bound: 0
  proof:
    by egg
```

Command:
`compiler/target/release/oven check /tmp/po-audit/sub3/scheme_leaf.oven --format plain`

Real output:

```text
== ProofOven Check [⚠ 1 WARNING] ==
Digest  4c6a250bdb354b2a  ·  0 error(s), 1 warning(s)
```

(Only `W_SCHEME_DETERMINISTIC_ENCRYPT` for `A.Foo` is emitted; there is no error for missing `B.Foo`.)

**Control:** `/tmp/po-audit/sub3/scheme_leaf_ctl.oven` changes the claim to `B.Bar is IND_CPA`:
`compiler/target/release/oven check /tmp/po-audit/sub3/scheme_leaf_ctl.oven --format plain`

```text
[E_PROVER_UNBOUND_GAME] (error · ◔ UNDERBAKED) claim scheme 'B.Bar' in 't' (`B.Bar is IND_CPA`) does not resolve to any declared `scheme` in scope
1 error(s), 1 warning(s)
```

**Family instances (exact locations):** `bake.rs:1928-1932` `scheme_leaf`/`scheme_ok` in `validate_claim_notion_resolution`; `collect_scheme_names_in_ast` + `ir.schemes` insertion at `:1910-1915`; case-insensitive game/notion acceptance at `:1952-1960`; leaf fallback in scoped target lookup at `:2253-2257` (`scope_idx.scheme_refs.get(leaf)`); leaf-name witness helper `scope_matches_ident` at `:2383-2392` used at `:2420,:2430,:2440` (the cross-module witness behavior overlaps known `DEEP-AUX-04`, listed here only as the same leaf-matching pattern). Qualified claims should require exact qualified equality; leaf fallback should be allowed only for unqualified names when unambiguous.
**General fix:** Resolve qualified `scheme` references by normalized full qualified path (`module::scheme` / `module.scheme`) against the scoped symbol table; only fall back to unique leaf resolution for unqualified claims and emit an ambiguity error if multiple leaves match. Make `W_PROVER_UNBOUND_GAME` an error (`E_PROVER_UNBOUND_GAME`) so a nonexistent claim cannot pass `check` or contribute to certification.

---

### AUD-SLV-01 — `univariate_roots` returns `[]` for the zero polynomial instead of all field elements — LOW

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-solver/src/qf_ff.rs:768-779` (`uni_monic`), `:902-910` (`univariate_roots`)

```rust
fn uni_monic(mut a: Vec<BigInt>, p: &BigInt) -> Vec<BigInt> {
    a = uni_trim(a, p);
    ...
}
...
pub fn univariate_roots(...) -> Option<Vec<BigInt>> {
    let f = uni_monic(coeffs.to_vec(), prime);
    if f.len() <= 1 {
        return Some(Vec::new());
    }
```

**Observed:** For the zero polynomial over `F_p` (e.g. coefficients `[-4, 4, -4]` mod 2 or `[3]` mod 3, both reduce to zero by `uni_trim`), `univariate_roots` returns `Some([])`. Ground truth: the zero polynomial vanishes at every element of `F_p`, so its root set is `[0,1]` for `p=2` / `[0,1,2]` for `p=3`. Nonzero controls return correct roots.
**Expected:** Return all elements of `F_p` for the zero polynomial (or return `None`/error if the API cannot represent all-roots), not an empty root list that falsely asserts no roots.
**Repro:** Harness `/tmp/po-audit/sub3/harness/src/bin/api_probe.rs` uses:

```rust
println!("roots_zero_p2 (expect [0, 1]) = {:?}",
    univariate_roots(&[bi(-4), bi(4), bi(-4)], &bi(2), 1000).unwrap());
println!("roots_zero_p3 (expect [0, 1, 2]) = {:?}",
    univariate_roots(&[bi(3)], &bi(3), 1000).unwrap());
```

Command: `/tmp/po-audit/sub3/target/debug/api_probe`

Real output:

```text
roots_zero_p2 (expect [0, 1]) = []
roots_zero_p3 (expect [0, 1, 2]) = []
roots_x2_minus_1_p5 (expect [1, 4]) = [1, 4]
roots_x_minus_2_p7 (expect [2]) = [2]
```

**Control:** the last two lines are nonzero controls; also `/tmp/po-audit/sub3/harness/src/bin/api_lwe.rs` only uses unrelated LWE API. Solver fuzz (500 random SAT/BV/LRA/QF_FF systems) found no soundness mismatches for nonzero systems.
**Family instances (exact locations):** `qf_ff.rs:768-779` `uni_monic` strips zero coefficients; `:902-910` `univariate_roots` returns `Some([])` when `f.len() <= 1` (including the zero polynomial); downstream `solve_qfff_inner` at `:1147-1151` treats an empty root list as `QfFfResult::Unsat`, and its zero-remainder/splitting paths call `uni_monic` again at `:963` and `:977`.
**General fix:** Distinguish zero polynomial (`coeffs all 0 mod p`) from nonzero degree-0 polynomial. If `f.is_empty()` return `Some((0..p)` normalized list if p is small/bounded by API budget, or explicit `Err/None` "zero polynomial has all field elements as roots"; never `Some([])`.

---

### AUD-LAT-01 — `coppersmith_small_root` / `coppersmith_factor_roots` reject `x_bound = 0` despite valid root `x = 0` — LOW

**Class:** `ROBUSTNESS`
**Where:** `compiler/crates/proofoven-lattice/src/rsa_audit.rs:296-372` (`coppersmith_small_root`, exact spots `:302-304`, `:312-318`, `:354-365`); source-identical second instance `coppersmith_factor_roots` at `:385-455` (guard `:392-394`, zero powers `:401-406`, zero-scaled guard `:439-443`).

```rust
if n <= &BigInt::one() || monic_coeffs.len() < 2 || x_bound.is_negative() || m == 0 {
    return vec![];
}
...
let mut x_pows = Vec::with_capacity(dim);
let mut cur = BigInt::one();
for _ in 0..dim {
    x_pows.push(cur.clone());
    cur *= x_bound; // 0 from k=1 onward
}
...
for (k, entry) in row.iter().enumerate() {
    if x_pows[k].is_zero() {
        valid = false;
        break;
    }
}
```

**Observed:** For `N = 1000003`, `f(x) = x` (`monic_coeffs = [0, 1]`), `x_bound = 0`, `m = 1` or `2`, `coppersmith_small_root` returns `[]`. The only allowed bound point is `X = 0`, and `f(0) = 0 mod N`, so `[0]` is a valid small root. With `x_bound = 1`, same function returns `[0]` as control. The `x_pows[k] = 0` check invalidates every basis row whenever `x_bound == 0`, so the function can never verify the zero root.
**Expected:** Handle `x_bound = 0` as a special case (test `f(0) = 0` directly) or return `[0]` if it is a root; do not treat `x_pows[k] = 0` as an invalid scaling factor when `x_bound = 0`.
**Repro:** Harness `/tmp/po-audit/sub3/harness/src/bin/api_probe.rs` calls `coppersmith_small_root(&bi(1000003), &[bi(0), bi(1)], &bi(0), 1/2)`; command `/tmp/po-audit/sub3/target/debug/api_probe` output:

```text
coppersmith_xb0 f=x m=1 (expect [0]) = []
coppersmith_xb0 f=x m=2 (expect [0]) = []
coppersmith_xb1 f=x m=1 (actual) = [0]
```

**Control:** `x_bound = 1` returns `[0]` (same polynomial, same modulus); lattice fuzz and Coppersmith degree 1/2 tests with nonzero bounds had no other mismatches.
**Family instances:** `rsa_audit.rs:296-305` (guard allows zero), `:312-318` (zero powers), `:354-365` (verification skips zero-scaled entries) in `coppersmith_small_root`; the same three spots are duplicated in `coppersmith_factor_roots` at `:392-394`, `:401-406`, `:439-443` with the same `x_bound = 0` failure mode (source-identical second instance; not separately executed). `boneh_durfee.rs:312-316` derives `x_bound = 1 << x_bits.max(1)` and passes `mono_eval` bounds elsewhere (`:362,376`), but does not use the `x_pows` scaling pattern; check any new lattice builder using `x_pows`/`x_bound` for the same zero-power guard.
**General fix:** Treat `x_bound = 0` explicitly: evaluate `f(0)` modulo `N` and return `[0]` if zero, otherwise empty; or use a scaling representation that handles zero powers without marking all rows invalid.

---

### AUD-BOUND-02 — `Pow2Ratio` numerator comparison ignores atom multiplicity and accepts doubled losses — HIGH

**Class:** `FAIL-OPEN`
**Where:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1596-1616` (`ratio_covers`), `:2245-2278` (`normalize_numer_expr` / `collect_add_terms`), `:2298-2317` (`numer_dominated_by`).

```rust
let ratio_covers =
    claimed.exact_stat_terms.iter().any(|(ct, cv)| match ct {
        StatTerm::Pow2Ratio { numer: cn, pow2_sym: cp } =>
            cp == pow2_sym && sv <= cv && numer_dominated_by(numer, cn),
        _ => false,
    });
...
fn numer_dominated_by(small: &str, big: &str) -> bool {
    if small == big { return true; }
    let (sb, sp) = split_base_pow(small);
    let (bb, bp) = split_base_pow(big);
    if sp == bp {
        let s_atoms: Vec<&str> = sb.trim_matches(|c| c == '(' || c == ')')
            .split('+').map(str::trim).collect();
        let b_atoms: Vec<&str> = bb.trim_matches(|c| c == '(' || c == ')')
            .split('+').map(str::trim).collect();
        return s_atoms.iter().all(|a| b_atoms.contains(a));
    }
    false
}
```

`normalize_numer_expr` keeps repeated summands (`q_H + q_H`, or sorted `delta + delta + q_H` inside a power) as separate strings in the numerator; `numer_dominated_by` then splits on `+` and tests set-membership with `contains`, discarding multiplicity. The only other numerator test in `ratio_covers` is `sv <= cv`, which compares the rational coefficients, not the numerator's repeated factors. Thus a summed statistical loss that is a strict multiple of the claimed numerator is treated as covered whenever each atom appears at least once in the claimed numerator.

**Observed:** A theorem claiming `q_H / 2^lambda` with hop loss `(q_H + q_H) / 2^lambda` reports `bound valid` and runs as `PAR-BAKED` (exit 0). Replacing the loss with `(q_H + 1) / 2^lambda` reports `bound INVALID`, `E_LEAN_BOUND_MISMATCH`, and `BURNT` (exit 5). The same set-membership bug accepts the squared duplicate: claimed `(delta + q_H)^2 / 2^lambda` with loss `(delta + delta + q_H)^2 / 2^lambda` reports `bound valid`, while `(delta + q_H + 1)^2 / 2^lambda` is rejected.
**Expected:** `(q_H + q_H) / 2^lambda = 2 * q_H / 2^lambda > q_H / 2^lambda` for all positive `q_H`; the bound check must reject it (`bound INVALID` / `BURNT`), just like the `+ 1` control. Under the refine profile `q_H = 2^40, lambda = 128`, the true ratio is exactly `2` (for the squared case, `(delta + delta + q_H)^2 / (delta + q_H)^2 > 1` for positive `delta, q_H`).
**Repro (`/tmp/po-audit/me/bound_numer_simple.oven`):**

```oven
level L2
theorem dup_numer
  claim: Real_S ~=_s Ideal_S
  bound: q_H / 2^lambda
proof:
  Real_S ~> Ideal_S by stat_tvd (birthday_bound) | loss: (q_H + q_H) / 2^lambda

refine dup_numer:
  profile: lambda = 128, q_H = 2^40, metric = br-fixed
  target: classical 1 bits
```

Command:
`compiler/target/release/oven --format plain bake --no-lean /tmp/po-audit/me/bound_numer_simple.oven`

Real output:

```text
== ProofOven Bake [◐ PAR-BAKED [258ms]] ==
  [◐ PAR-BAKED] dup_numer  claimed=`q_H / 2^lambda`  summed=`q_H + q_H / 2^lambda`  (bound valid)
```

(Squared variant `/tmp/po-audit/me/bound_numer_final.oven`: `claimed=(delta + q_H)^2 / 2^lambda summed=(delta + delta + q_H)^2 / 2^lambda (bound valid)`.)

**Control:** `/tmp/po-audit/me/bound_numer_simple_ctl.oven` with loss `(q_H + 1) / 2^lambda`:
`compiler/target/release/oven --format plain bake --no-lean /tmp/po-audit/me/bound_numer_simple_ctl.oven`

```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT [255ms]] ==
  [🔥 BURNT] ctl_numer  claimed=`q_H / 2^lambda`  summed=`q_H + 1 / 2^lambda`  (bound INVALID)
[E_LEAN_BOUND_MISMATCH] (error · 🔥 BURNT) in 'ctl_numer': statistical term '1 * q_H + 1 / 2^lambda' is missing or exceeds claimed bound
```

The `refine target: classical 1 bits` only prevents the unrelated `E_COMPLEX_BELOW_TARGET` warning from masking the verdict difference; the control still fails specifically on `E_LEAN_BOUND_MISMATCH` with exit code 5 while the duplicate-numerator case exits 0.
**Family instances:** `bound_algebra.rs:1596-1616` `ratio_covers` / `numer_dominated_by`; `:2245-2278` `normalize_numer_expr` and `collect_add_terms` preserve duplicates; any `Pow2Ratio { numer, .. }` comparison routed through `numer_dominated_by` (including `(a + b)^p` with repeated `a`/`b` terms). `SymCoeff` uses exact monomial coefficient maps and is not affected by this particular string-set bug.
**General fix:** Normalize numerators into a structural representation (map from atom/monomial to multiplicity, with outer exponent applied) and compare counts and coefficients, not set membership; simplify repeated summands to coefficient-times atom (e.g. `q_H + q_H -> 2*q_H`) or reject uncovered extra multiplicity. Add tests for duplicate summands, repeated factors under a power, and sibling factors (`(q_H + q_H)^2` vs `(q_H + delta)^2`).

---

### AUD-HEX-01 — `Hex.decode` / `Hex` silently pad odd-length and strip malformed hex input — LOW

**Class:** `ROBUSTNESS` / `DRIFT`
**Where:** `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:113-136` (`hex_decode`), call sites `:279-282` (`Hex.decode`/`Hex`) and `:560-567` (`io.read_hex_lines`); documented at `docs/stdlib/bytes-and-codecs.md:81-83,90-92`.

```rust
let trimmed = input.trim().strip_prefix("0x")
    .or_else(|| input.trim().strip_prefix("0X"))
    .unwrap_or(input.trim());
let cleaned: String = trimmed.chars()
    .filter(|c| !c.is_whitespace() && *c != '_')
    .collect();
let padded = if cleaned.len() % 2 == 1 {
    format!("0{cleaned}")
} else { cleaned };
```

After removing whitespace and underscores, an odd number of hex digits is left-padded with a zero nibble instead of rejected; an input consisting solely of separators becomes empty bytes. This differs from the inline `hex"..."` literal parser, which rejects an odd digit count, and from RFC 4648 base16 cited in the docs.

**Observed:** `Hex.decode("f")` returns `0x0f`, `Hex.decode("0x1")` returns `0x01`, `Hex.decode("a b")` returns `0xab`, and `Hex.decode("__")` or `Hex.decode("")` returns empty bytes; the `Hex("f")` cast does the same (`0x0f`). There is no error explaining that the input was malformed or padded. `io.read_hex_lines` inherits the same silent padding for truncated lines.
**Expected:** Either reject malformed hex (odd stripped digit count, or non-hex after separator normalization) with a parse/decode error, or document the padding/separator leniency explicitly; at minimum behavior should be consistent with `hex"..."` literals and RFC 4648 base16, where a byte is exactly two hex digits.
**Repro (`/tmp/po-audit/me/hex_odd.oven` and `/tmp/po-audit/me/hex_cast.oven`):**

```oven
level L1
print(Hex.decode("f"))
print(Hex.decode("0x1"))
print(Hex.decode("a b"))
print(Hex.decode("__"))
print(Hex.decode(""))
```

Command:
`compiler/target/release/oven --format plain roast /tmp/po-audit/me/hex_odd.oven`

Real output:

```text
Output
0x0f
0x01
0xab
0x
0x
```

`/tmp/po-audit/me/hex_cast.oven` adds `print(Hex("f"))` -> `0x0f` and `print(Hex.decode("0x1_2"))` -> `0x12`.
**Control:** `/tmp/po-audit/me/hex_lit_odd.oven` (`print(hex"f")`) fails parse:

```text
== ProofOven Raw [✗ RAW] ==
Parse failed on `/tmp/po-audit/me/hex_lit_odd.oven` (1 error(s)):
  [E_SYN_UNEXPECTED_TOKEN] hex byte literal has odd number of hex digits (1)
```

`Hex.decode("0f")` still returns `0x0f`, so valid even-length input is unaffected.
**Family instances (exact):** `text_bytes.rs:113-136` `hex_decode` (odd-length pad `:123-127`, whitespace/underscore strip `:119-122`); exposed through `hex_namespace` (`:185-191`), `Hex.decode` dispatch (`:279-282`), `Hex(...)` cast path (`:988,1241` in `stdlib/mod.rs` namespace registration and `eval.rs:9169` text-bytes classification), and `io.read_hex_lines` (`:560-567`, `hex_decode` at `:566`). The inline literal parser (`proofoven-syntax`) rejects odd digit counts with `E_SYN_UNEXPECTED_TOKEN`. All callers accepting external test vectors (ACVP/IETF/Wycheproof hex lines) can silently turn a malformed/truncated line into different bytes.
**General fix:** Decide a single canonical policy. For strict RFC 4648 behavior: trim only a leading `0x`/`0X` (if intended), accept no internal separators (or document them), require even length after normalization, and return an explicit error for odd length or empty-after-prefix/separator. If friendly padding is intentional, expose it only in literal/parser syntax and document it; do not silently pad cryptographic hex decoding.

---

### AUD-LEAN-02 — Attribute token matching hides custom axioms and public false theorems from `audit-axioms` — HIGH

**Class:** `FAIL-OPEN`
**Where:** `compiler/crates/proofoven-lean-bridge/src/audit.rs:199-209` (`extract_qualified_theorems` attribute skip) and `:295-304` (`extract_declared_axioms` attribute skip); joined with `:435-480` audit scan/pass logic.

```rust
let mut idx = 0usize;
while idx < tokens.len()
    && matches!(
        tokens[idx],
        "private" | "protected" | "noncomputable" | "@[simp]" | "@[inline]"
    )
{
    idx += 1;
}
if tokens.get(idx) == Some(&"theorem") { ... }
...
if tokens.get(idx) == Some(&"axiom") { ... }
```

Both declaration extractors split source lines on whitespace and skip a hard-coded whitelist of exact attribute tokens. Any valid Lean attribute spelling that tokenizes differently — for example `@[simp ]` with whitespace before `]`, or any multi-token attribute list such as `@[simp, norm_cast]` — leaves `idx` at `0`, so the `axiom`/`theorem` on that line is not extracted. The `contains_sorry_token` scan does not look for axioms, and `#print axioms` is only run for theorems extracted by `extract_qualified_theorems`; an attributed custom axiom and an attributed theorem using it therefore both disappear from the audit. (This is a distinct root cause from `AUD-LEAN-01`'s string-scanner bug and is broader than the known S17-A-12 `private`/`CoreV3*` omission: a public theorem and a declared custom axiom are hidden by ordinary attribute whitespace.)

**Observed:** In a copied Lean tree (`/tmp/po-audit/me/lean_ctl`) with `ProofOven/Kernel/HiddenAttrAudit.lean` imported from `ProofOven/Kernel.lean`:

```lean
namespace ProofOven.Kernel.HiddenAttrAudit

@[simp ] axiom hiddenAttrAxiom : False

@[simp ] theorem hiddenAttrFalse : False := hiddenAttrAxiom

end ProofOven.Kernel.HiddenAttrAudit
```

Lean compiles the file and direct Lean `#print axioms ProofOven.Kernel.HiddenAttrAudit.hiddenAttrFalse` reports that the theorem depends on `ProofOven.Kernel.HiddenAttrAudit.hiddenAttrAxiom`. Nevertheless `oven audit-axioms` reports audit clean (exit 0) and does not list either declaration:

Command:
`compiler/target/release/oven audit-axioms --lean-root /tmp/po-audit/me/lean_ctl --format plain`

Real output:

```text
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  /tmp/po-audit/me/lean_ctl
Elapsed    14802.0ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (152/152 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 784 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
```

The JSON report additionally shows `ok=True`, `passed=True`, `forbidden_axioms=[]`, and no `HiddenAttr` theorem in `checked_theorems`.

**Control:** Changing the two attributes to canonical `@[simp]` (removing only the whitespace before `]`; same declarations and proof) makes the audit fail and name the forbidden axiom:

```text
== ProofOven Axiom & Bijection Audit [✗ AUDIT FAILED] ==
...
Live Lean 4 `#print axioms` Verification
  Status  : DIRTY  (1 forbidden axiom(s), 785 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
  Forbidden: ProofOven.Kernel.HiddenAttrAudit.hiddenAttrAxiom
```

Exit code is 5. (`@[simp, norm_cast]` and other non-whitelisted attribute forms likewise leave `idx` at 0; custom attributes are allowed on Lean declarations.)
**Family instances (exact):** `audit.rs:199-209` (`extract_qualified_theorems` attribute skip at `:201-207`) and `:295-304` (`extract_declared_axioms` attribute skip at `:296-302`) both use the same exact-token whitelist (`"private"|"protected"|"noncomputable"|"@[simp]"|"@[inline]"`); `extract_qualified_theorems` skips private theorems at `:215` (known S17-A-12 family) and only recognizes a theorem when its keyword is on the same whitespace-tokenized line; `audit_axioms_and_bijection` consumes both extractors at `:443` and `:448`, and only checks `#print axioms` for extracted theorems at `:455-478`. Any declaration with `@[simp ]`, `@[simp, ...]`, `@[deprecated ...]`, `@[inline ]`, or multi-line attributes can be missed by both extractors.
**General fix:** Parse declarations structurally, not by whitespace token windows. Recognize any attribute block `@[...]` as a prefix token sequence (lex strings/chars/nested comments first), skip arbitrary modifiers (`private`, `protected`, `noncomputable`, attributes, `scoped`, etc.) until the declaration keyword, include private theorems in the axiom-cone audit or fail if private declarations exist, and reject any declared `axiom` regardless of attributes (or extract via Lean's environment APIs rather than source tokenization). Add regression tests with `@[simp ]`, multi-token attributes, multi-line attributes, and private theorems.

---

### AUD-QUANT-01 — Spec 16 ES-11 remains bypassable: `has_pq_hybrid_guard` is still a name/substring test — HIGH

**Class:** `NAME-BASED` / `FAIL-OPEN`
**Where:** `compiler/crates/proofoven-prover/src/prover.rs:1263` (AGM/GGM guard) and `:2120` (Shor-broken assumption guard), with `has_pq_hybrid_guard` at `:7617-7646`.

```rust
fn has_pq_hybrid_guard(theorem_name: &str, headers: &TheoremHeaders) -> bool {
    let mut hay = theorem_name.to_ascii_lowercase();
    for e in headers.assuming.iter().chain(headers.requires.iter()) {
        hay.push(' ');
        hay.push_str(&format_expr_compact(&e.node).to_ascii_lowercase());
    }
    if let Some(c) = &headers.claim {
        hay.push(' ');
        hay.push_str(&format_expr_compact(&c.node).to_ascii_lowercase());
    }
    let has_hybrid = hay.contains("hybrid");
    let has_pq_assump = hay.contains("mlwe") || hay.contains("lwe") || ...;
    has_hybrid && has_pq_assump
}
...
if is_quantum_context && !has_pq_hybrid_guard(name, headers) {
    // emit E_ADEQ_QUANTUM_BROKEN_ASSUMP for Shor-broken assumptions
}
```

Spec 16's plan marks **ES-11** `HIGH ✔` as fixed with the explicit fix “the guard is about the reduction structure (does the protocol use a PQ assumption *in place of* the classical one), not the identifier,” but the current code still uses `contains("hybrid")` plus a PQ substring over the theorem name/assumptions/claim. Any theorem whose identifier contains both `hybrid` and a PQ token is exempt from the Shor adequacy error even when the proof/bound only uses RSA/RSW/TLP and never consumes the PQ assumption. The supplied regression fixture `specs/16-soundness-remediation/fixtures/es11_pqguard_name.oven` also now fails to parse because its `refine ... target: quantum 0 bits` is rejected (`E_SYN_UNEXPECTED_TOKEN` invalid target bit count `0`), so that regression row no longer executes.

**Observed:** `/tmp/po-audit/me/es11_repro.oven` is the fixture with only `target: quantum 0 bits` changed to `target: quantum 1 bits`:

```oven
level L2
import std.assump.RSA
import std.assump.MLWE
module M(secparam lambda = 128):
  game G0:
    a <-$ Z_q
    return a
  theorem hybrid_rsa_mlwe
    assuming RSA, MLWE
    threat PPT in QROM(H)
    claim: G0 ~=_c G0
    bound: Adv(RSA)
  proof:
    G0 ~> G0 by egg
  refine hybrid_rsa_mlwe:
    target: quantum 1 bits
```

Command:
`compiler/target/release/oven --format plain bake --no-lean /tmp/po-audit/me/es11_repro.oven`

Real output (diagnostic lines):

```text
== ProofOven Bake [◔ UNDERBAKED [235ms]] ==
[E_REFINE_PARAM_MISMATCH] (error · ◔ UNDERBAKED) estimator for assumption 'RSA' is missing required modulus bits ... 
[E_COMPLEX_BELOW_TARGET] (error · ⚠ BURNT (WEAK)) theorem 'hybrid_rsa_mlwe' falls below target security: provable 0.0 b < target 1.0 b (bottleneck: RSA)
```

No `E_ADEQ_QUANTUM_BROKEN_ASSUMP` is emitted for RSA under the QROM threat, and the only `E_COMPLEX_BELOW_TARGET` is the generic 0-bit estimate; `oven check` reports 0 errors (only unused-assumption warnings).

**Control:** `/tmp/po-audit/me/es11_same_ctl2.oven` is byte-identical except the theorem name is `rsa_mlwe_check` (same assumptions `RSA, MLWE`, same bound `Adv(RSA)`, same proof, same threat and target). It emits the required adequacy error and exits with code 5:

```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT [230ms]] ==
[E_ADEQ_QUANTUM_BROKEN_ASSUMP] (error · 🔥 BURNT) theorem 'rsa_mlwe_check' relies on classical assumption 'RSA' under a quantum / QPT threat model (broken in polynomial time by Shor's algorithm: 0.0 b quantum security)
...
```

(Naming the theorem `rsa_mlwe_nohybrid` also still bypasses because `nohybrid` contains the substring `hybrid`, demonstrating the textual nature of the check.)
**Ground truth:** `MLWE` appears only in `assuming` and is never consumed by any hop or bound; the theorem's bound is `Adv(RSA)` and RSA is Shor-broken. A PQ hybrid exemption requires an actual reduction block that replaces/combines the classical assumption with a PQ assumption in the games, not a substring in the theorem identifier. This is the same root cause and acceptance example documented in Spec 16 ES-11, which is marked fixed but is still present (fix incomplete/regressed; the fixture also cannot execute).
**Family instances (exact locations):**
- `compiler/crates/proofoven-prover/src/prover.rs:7617-7646` `has_pq_hybrid_guard`, used at `:1263` (AGM/GGM guard) and `:2120` (Shor-broken assumption guard); `is_quantum_threat_text` at `:7609-7615` is token/substring-based only for quantum-context detection (overlap with `:1106,1115`).
- `compiler/crates/proofoven-certcheck/src/hop.rs:265-282` `is_pq_hybrid_assumption`, called at `:657` for V1 `Agm.quantum_threat`.
- `compiler/crates/proofoven-certcheck/src/hop_v2.rs:579-596` duplicate `is_pq_hybrid_assumption`, called at `:1479` for `AgmV2.quantum_threat`.
  Both certcheck helpers use lowercase substring checks for `mlwe|lwe|...` and `hybrid|+` over assumption names; they are the same name-based family.
- `has_pq_hybrid_guard` also matches substrings inside unrelated names (`nohybrid` contains `hybrid`; `lwe` inside other identifiers), as verified by the `rsa_mlwe_nohybrid` trial.
**General fix:** Determine the guard from the resolved proof structure: check whether the theorem's reduction hops actually reference a PQ assumption's canonical game/reduction in place of the Shor-broken assumption (e.g. a reduction target PQ assumption in the hop list / CoreV3 hybrid template with PQ reduction). Never exempt based on identifiers or substring presence; optionally reject/ignore the word `hybrid` in names. Fix the ES-11 fixture to a valid positive target and restore the regression row.

---

### AUD-KEY-01 — Key-entropy tracing overestimates correlated keys (`x xor x` has full entropy) — HIGH

**Class:** `SOUND-FP` / `FAIL-OPEN`
**Where:** `compiler/crates/proofoven-prover/src/keyspace.rs:231-279` (`expr_entropy_bits`, correlation arms `Concat` `:257-265`, `Xor` `:266-270`, `Unary` `:271`, `Index`/`Slice` `:272-274`), used by `game_keyspace_bits` at `:429-435` and `compute_scheme_keyspace` game-candidate path `compiler/crates/proofoven-prover/src/assumption_resolve.rs:754-784`; applied as the security cap in `compiler/crates/proofoven-prover/src/estimator.rs:997-1008`.

```rust
Expr::Binary { op: BinOp::Concat, lhs, rhs } => {
    let l = expr_entropy_bits(&lhs.node, samples, env, missing)?;
    let r = expr_entropy_bits(&rhs.node, samples, env, missing)?;
    Some(l + r)
}
Expr::Binary { op: BinOp::Xor, lhs, rhs } => {
    let l = expr_entropy_bits(&lhs.node, samples, env, missing)?;
    let r = expr_entropy_bits(&rhs.node, samples, env, missing)?;
    Some(l.max(r))
}
Expr::Index { base, .. } | Expr::Slice { base, .. } => {
    expr_entropy_bits(&base.node, samples, env, missing)
}
```

`expr_entropy_bits` assumes independent operands whenever it sees `Xor`/`Concat`: `Xor` returns `max(l, r)` and `Concat` returns `l + r`, without checking whether the operands share sampled variables. It also returns the full base entropy for `Index`/`Slice` regardless of the selected width. Thus a key expression such as `b xor b` (identically zero bytes for any `b`) is credited with the full bit-width of `b`, and `b || b` is credited with twice the entropy of `b`. In a free-standing theorem game, this overestimate becomes the scheme keyspace cap and inflates the reported concrete bit-security.

**Observed:** `/tmp/po-audit/me/keyspace_bytes_xor.oven`:

```oven
level L2
import std.assump.PRP
import std.crypto.AES128

game Real_G:
  b <-$ Bytes(16)
  m <-$ Bits(128)
  c = AES128.encrypt(pt = m, key = b xor b)
  return c

game Ideal_G:
  c <-$ Bits(128)
  return c

theorem weak_key_prp
  assuming PRP(AES128)
  claim: Real_G ~=_c Ideal_G
  bound: Adv(PRP(AES128))
proof:
  Real_G ~> Ideal_G by reduce PRP(AES128) using R_Weak | loss: Adv(PRP(AES128))

refine weak_key_prp:
  target: classical 128 bits
```

Command:
`compiler/target/release/oven --format plain bake --no-lean /tmp/po-audit/me/keyspace_bytes_xor.oven`

Real output (key lines):

```text
== ProofOven Bake [◐ PAR-BAKED [236ms]] ==
  [◐ PAR-BAKED] weak_key_prp  claimed=`Adv(PRP(AES128))`  summed=`Adv(PRP(AES128))`  (bound valid)
    ◐ admitted Real_G ~> Ideal_G by reduce | loss: Adv(PRP(AES128))
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRP(AES128)
 PRP(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK   
```

Exit code 0: the estimator reports full 128-bit AES security and `✓ OK` even though `key = b xor b` is the constant all-zero 16-byte key (0 bits of key entropy), and `PRP(AES128)` with a fixed zero key is not a valid security guarantee. A simple evaluator check confirms `(x xor x).to_hex` is `00000000000000000000000000000000` for any 16-byte `x` (`/tmp/po-audit/me/xor_self_gt.oven`).

**Control:** `/tmp/po-audit/me/keyspace_bytes_zero.oven` replaces `key = b xor b` with the literally identical constant key `key = hex"00000000000000000000000000000000"`. It is correctly capped to 0 bits and rejected:

```text
== ProofOven Bake — Weak Bit-Security [⚠ BURNT (WEAK) [244ms]] ==
  [⚠ BURNT (WEAK)] zero_key_prp  claimed=`Adv(PRP(AES128))`  summed=`Adv(PRP(AES128))`  (bound valid)
    ◐ admitted Real_G ~> Ideal_G by reduce | loss: Adv(PRP(AES128))
  Provable: 0.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRP(AES128)
[E_COMPLEX_BELOW_TARGET] ... provable 0.0 b < target 128.0 b (bottleneck: PRP(AES128))
```

Exit code 4. Also `/tmp/po-audit/me/keyspace_small.oven` (bounded `b <-$ Bits(16)` and `key = b`) vs `keyspace_small_xor.oven` (`key = b xor b`) both report `Provable: 16.0 b`; with target 16 bits both are `✓ OK`/exit 0, even though `keyspace_small_xor.oven` uses a constant key.
**Family instances (exact source arms):** `keyspace.rs:266-270` `Xor` returns `max(l,r)` (ignores correlation; `b xor b` reports full entropy); `:257-265` `Concat` returns `l+r` (double-counts repeated supports, e.g. `b || b`); `:272-274` `Index`/`Slice` return the full base entropy without accounting for selected bits (`Bytes(32)[0]` reports 256 bits for an 8-bit byte; `Bytes(16)[0:0]` reports 128 bits for empty bytes); `:271` `Unary` propagates inner entropy through any unary operation. The overestimate is consumed by `game_keyspace_bits` (`keyspace.rs:282-312` extracts `key:` arguments, `:429-435` reduces min) through `compute_scheme_keyspace` (`assumption_resolve.rs:754-784`) into the estimator cap (`estimator.rs:997-1008`). `dist_bits` (`keyspace.rs:147-185`) and `eval_type_bits` (`:54-136`) are separate width parsers; `SchemeEntity::key_bits` (`assumption_resolve.rs:59-66`) uses only declared type widths. Related known keyspace bypasses (`DEEP-LAT-06`, `S17-A-08`, `ES-09`) are broader here because the cap itself is computed from an unsound entropy algebra rather than a missing name/type.
**General fix:** Track entropy with variable support or as a symbolic function of sampled variables rather than scalar widths. For `Xor`, exploit disjointness of support; if supports overlap, return a sound upper bound (at most min/sum of disjoint variables, and specifically 0 for identical expressions `e xor e`); for `Concat`, count each sampled variable at most once (or return `None`/conservative bound on overlap); for `Index`/`Slice`, compute the exact selected bit width and intersect variable supports; if support tracking cannot prove a bound, return `None`/0 cap rather than overestimating. Add regression tests for `b xor b`, `b || b`, slices/indices, and conditional/lookup-derived keys.

---

### AUD-PROTO-01 — Party names `aborted` / `views` collide with protocol result fields — MED

**Class:** `ROBUSTNESS` (name-collision)
**Where:** `compiler/crates/proofoven-eval/src/eval.rs`:
- protocol abort result builder `exec_protocol` at `:5593-5601` (reserved `aborted` at `:5595`, `views` at `:5600`);
- protocol normal result builder `exec_protocol` at `:5609-5624` (reserved `aborted` at `:5609`, party insertion `:5620`, `views` at `:5623`, fallback party insertion `:5633`);
- analogous functionality result builder `exec_functionality_instance_named_inputs` at `:7200-7228` (reserved `aborted` `:7200`, party insertion `:7221`, `views` `:7224`, `delivered` `:7225`, `leakage` `:7226`, `state` `:7227`);
- documented protocol result fields in `docs/guide/03-protocols-and-scenarios.md:211-227`.

```rust
// normal path
let mut res = BTreeMap::new();
res.insert("aborted".to_string(), Value::Unit);
let mut views_map = BTreeMap::new();
for (party, pv) in local_views {
    ...
    res.insert(party.clone(), Value::Map(pmap));
    views_map.insert(party, Value::PartyViewVal(pv));
}
res.insert("views".to_string(), Value::Map(views_map));
```

The result map uses the literal top-level keys `"aborted"` (documented as `Str | Unit`) and `"views"` (documented as the map of `PartyView`s), while each party is also inserted at `res.<party>`. Party labels are not restricted against those names, so a legal protocol with a party named `aborted` or `views` overwrites or collides with the metadata fields. In the normal path the later `views` insertion overwrites `res.views` (the party result); in the abort path only `aborted`/`views` are inserted, so `res.views` has a different schema depending on whether the protocol aborted.

**Observed:** `/tmp/po-audit/me/proto_reserved_party_run.oven` declares `parties: views, aborted, Alice` and outputs `11`, `22`, `33`:

```oven
level L1
protocol P
  parties: views, aborted, Alice
:
  round 1:
    views: output 11
    aborted: output 22
    Alice: output 33

r = P()
print(r)
print(r.Alice.output)
print(r.aborted)
print(r.views)
```

Command:
`compiler/target/release/oven --format plain roast /tmp/po-audit/me/proto_reserved_party_run.oven`

Real output (structure lines):

```text
{Alice: {output: 33, view: PartyView(Alice, outputs=1, sent=0, recv=0)}, aborted: {output: 22, view: PartyView(aborted, outputs=1, sent=0, recv=0)}, views: {Alice: PartyView(Alice, outputs=1, sent=0, recv=0), aborted: PartyView(aborted, outputs=1, sent=0, recv=0), views: PartyView(views, outputs=1, sent=0, recv=0)}}
33
{output: 22, view: PartyView(aborted, outputs=1, sent=0, recv=0)}
{Alice: PartyView(Alice, outputs=1, sent=0, recv=0), aborted: PartyView(aborted, outputs=1, sent=0, recv=0), views: PartyView(views, outputs=1, sent=0, recv=0)}
```

`r.aborted` is a party result map (`{output: 22, ...}`) instead of `Unit`/abort string, and `r.views` is the views map instead of the `views` party result, so `r.views.output` is unavailable. Running `/tmp/po-audit/me/proto_reserved_party.oven` with `assert(r.aborted == None)` fails:

```text
== ProofOven Test [✗ 1 FAILED] ==
...
reserved result-field party labels   test   1   5.61   ✗ FAIL   cannot compare Map and Unit (incomparable types; convert ex…)
```

With the abort variant `/tmp/po-audit/me/proto_reserved_party_abort.oven` (`verify 1 == 0 else abort("boom")` on `aborted`), `res.aborted` is `"boom"` and `res.views` is a views map (`{aborted: PartyView..., views: PartyView...}`), confirming the schema differs between normal and abort paths.

**Control:** `/tmp/po-audit/me/proto_reserved_party_ctl.oven` with the same outputs and ordinary party names `Alice, Bob` passes:

```text
== ProofOven Test [✓ 1 PASSED] ==
normal party labels   test   1   5.45   ✓ PASS
```

`res.aborted == None`, `res.Alice.output == 11`, and `res.views.Alice.party == "Alice"` all hold.
**Expected:** Every declared party must be addressable as `res.<party>` without colliding with result metadata, and `res.aborted` / `res.views` must have their documented types and consistent schema on both normal and abort paths. Reject party labels matching reserved result fields (`aborted`, `views`, and any future metadata key) with a clear diagnostic, or namespace parties separately (e.g. `res.parties.<P>` / internal metadata keys) and preserve the top-level accessors.
**Family instances (exact locations):**
- `eval.rs:5593-5601`: abort path `res.insert("aborted", ...)` (`:5595`) and `res.insert("views", ...)` (`:5600`) — there is no party-result insertion on abort, so the result schema differs from the normal path.
- `eval.rs:5609-5624`: normal path `res.insert("aborted", Unit)` (`:5609`), `res.insert(party.clone(), ...)` (`:5620`), `res.insert("views", ...)` (`:5623`), plus fallback party insertion (`:5633`).
- `eval.rs:7200-7228` (`exec_functionality_instance_named_inputs`): same top-level party insertion (`:7221`) before `aborted` (`:7200`), `views` (`:7224`), `delivered` (`:7225`), `leakage` (`:7226`), `state` (`:7227`), so functionality party labels matching any of those result keys collide by the same mechanism (source-level analogous instance; protocol case live-confirmed above).
- `docs/guide/03-protocols-and-scenarios.md:211-227` documents `res.aborted`, `res.views.<Party>`, and party outputs as the public schema.
- Internal `views_map` keys at `eval.rs:5621`/`:7222` are party names themselves; a party named `views` corrupts the outer `res.views` field.
**General fix:** Validate party identifiers against reserved protocol-result fields at typecheck/adequacy time (or keep result metadata in an internal namespace and expose read-only fields through accessors that cannot be shadowed). Add regression tests for parties named `aborted` and `views` on both normal and aborting runs.

---

## 3. Coverage

**Audited (live runs + source inspection):**
- Core language front-end: lexer/parser/lowering/typechecker (`proofoven-syntax`, `proofoven-ir`), including nested assignment, braced-block line breaks, contextual keywords, `using`, scopes/namespaces, literal range checks, call binding, algebra/type aliases.
- Core evaluator/stdlib (`proofoven-eval`): arithmetic, GF(2^n)/Z(n), matrices, polynomial/NTT, distributions, bytes/hex, typed protocol message codec, ECC serialization/validation (P256/P384/Ristretto/BLS), AEAD/modes (AES-GCM/CTR/OFB/CFB/CMAC, ChaCha20-Poly1305), hash/MAC/KDF/basic primitives, self-hosted TLP/BroadcastEnc/TraitorTracing/ABE/PuncturedPRF/FROST/IPFE/PathORAM/SigmaBullets.
- Core proof/kernel layer (source-level + live runs): `proofoven-prover`, `proofoven-certcheck` (V1/V2 hop validators), `proofoven-rewrite` finite verifier, `proofoven-lean-bridge` audit scanners, `proofoven-cli` claim/verdict resolution; `lean/ProofOven` kernel modules read (`PRHL`, `TreeForking`, `Agm`, `Lrat`, `StatePkg`, `HopProof`, `HopProofV2`, `HCoeff`, `Indiff`, `Measure`, `Quantum`, `CoreV3*`); live `oven audit-axioms` executed on repository and copied Lean trees.
- Solver/lattice/estimator/cryptanalysis/verdict surface: source inspection, live `.oven` runs and external Rust harness API probes (`/tmp/po-audit/sub3/harness`) covering SAT/BV/LRA/QF_FF, LLL/HNF/Coppersmith, AES S-box/FIPS 204 ML-DSA estimator checks, plus `oven estimate` and `oven bake`/`check` claim resolution.
- Additional convergence rounds 6–7: source/live re-checks of `proofoven-certcheck` (`lrat.rs` RUP/deletion/limits, `rat.rs` exact rationals and bit limits, `hop.rs`/`hop_v2.rs` reduction/statistical evidence fail-closed paths, `cert.rs`/`cert_v2.rs`/`core_v3.rs` validation flow), `proofoven-prover` bound numerator/ratio logic and recurrence parser, `proofoven-rewrite` guard side conditions, `proofoven-eval` text/bytes codecs and frontier stdlib dispatch (`TraitorTracing`/`BroadcastEnc`/`IPFE`/`ABE`/`iO`/`VDF`/`TLP`/`FROST`/`AdaptorSig`/`PathORAM`), `proofoven-lattice` constructions/HNP/dlog source, and ML-KEM compress/NTT/CRT/Lagrange/matrix arithmetic.
- Additional convergence rounds 8–9: Lean axiom-audit extraction (`extract_qualified_theorems`, `extract_declared_axioms`), quantum adequacy/Shor guard and Spec 16 ES-11 fixture, keyspace entropy tracing (`keyspace.rs`, assumption resolution into estimator caps), estimator primitive/key formulas, `proofoven-eval` distributions (`dist.rs` sampling/statistics), self-hosted scheme wrappers (`elgamal`, `rabin_gm_paillier`, `rsa_padding`), `proofoven-certcheck` V2 evidence paths, and spec 16 manifest fixtures/status.
- Additional convergence rounds 10–11: expression precedence/associativity and basic conversions (`int`/`bytes`/`len`, Unicode strings); `std.legacy` known-answer vectors (MD5/SHA1/CRC32/RC4/DES/DoubleDES); `proofoven-rewrite` finite verifier and relational fact store source review; `proofoven-certcheck` `game_ir.rs` pRHL step replayers/callee inlining/limits and `core_v3.rs` syntactic typechecker/ideal-half checker; `proofoven-eval` distributions, TLP/VDF and self-hosted legacy/classical wrappers; `proofoven-lattice` HNF/LLL/sampling/construction source; `proofoven-solver` `bv.rs` bitblaster/model re-evaluation/LRAT-verification path; recurrence/estimator/key-space/Lean scanner source re-checks.
- Weird-edge round 12: exotic protocol result-field collisions (`views`/`aborted` party names); weird numeric/lexer/conversion edges (underscore runs, float/int extremes, Unicode string reverse/slice, map-key stringification, GF/ring `Z(1)`/`GF(2^1)` edges); tiny/boundary stdlib calls (`PathORAM.init(1,1)`, `TraitorTracing.setup(1)`/`trace_keys`, FROST `t=1,n=1` and invalid `t>n`, Shamir `p=1`/duplicate-x, byte bitwise length mismatches).

**Not audited deeply (reasons):**
- Peripheral UI/packaging surfaces (`website/`, `studio/`, `editors/`, `pantry`, `tui`, `diff`, `exotic-scorecard`, `kernel.rs`) per gate scope.
- Full Lean `lake build`/live kernel parity and exhaustive solver differential fuzzing were not re-run by me; no live Lean disruption was found in source review.
- `specs/17-verified-reliability/exploration/`, `models/`, and `literature/` deliberately not read per auditor independence instruction.

**Clean controls / hypotheses tested that were not bugs:**
- AES-CTR/OFB/CFB-128/CMAC, AES-GCM (including 8/13/16/20-byte nonces), ChaCha20-Poly1305, SHA256/SHA3_256/HMAC-SHA256 reference parity against Python `cryptography`/`hashlib` on randomized inputs (all passed).
- P384 scalar multiplication, group laws, SEC1 compressed/uncompressed round-trip and `from_bytes` off-curve rejection matched Python `cryptography` on 36 scalars; P384 identity/infinity serialization correct.
- P256/P384 SEC1 encoding controls; BLS12_381 RFC 9380 vectors passed.
- `PuncturedPRF.puncture` / `eval_punctured` consistency for `x != x*` and `None` at `x*`; `BroadcastEnc` authorized/unauthorized decrypt, PathORAM stress, clean algebra/math boundaries (modulus 0 rejection, matrix square checks in exact path, NTT/INTT).
- Known §4 issues (`P256/Ristretto/BLS is_on_curve` ignoring another curve's identity; `det(M,p)` non-square; named-arg `AES_CTR` static mismatch; type alias flat tables; call-site arg type erasure; `def`/const/return control-flow gaps; unguarded `rw_tdp_*`/`rw_*_hom` rewrites; MLWE `q` `u32` truncation; statistical equality/EQ bypass family `DEEP-EVAL-04`; etc.) were confirmed or observed and **not** re-reported here.
- ML-DSA presets use uniform-bounded secret variance `eta(eta+1)/3` (FIPS 204/CRYSTALS-Dilithium RejBoundedPoly), not CBD `eta/2`; the preset sigmas `sqrt(2)`, `sqrt(20/3)`, `sqrt(2)` were verified correct, rejecting a candidate hypothesis.
- Rounds 6–7 clean controls: ML-KEM `Compress_d` matched exact FIPS 203 rounding for all `x < 3329` and `d = 1..11` (0 mismatches); NTT/INTT edge lengths and negative inputs behaved correctly; `crt` compatible/incompatible systems, `mod_inv`/`mod_pow`, `is_prime`, `lagrange_interp`, `poly_eval`, `det`, and small `rref` results matched exact arithmetic; valid even-length `Hex.decode("0f")` round-tripped correctly; `proofoven-certcheck` LRAT/RAT/hop validators and frontier stdlib source review found no additional fail-open path beyond §4/known items.
- Rounds 8–9 clean controls: `SPECK` and `Ascon` implementations have official KAT tests/round-trip checks in `pk_sym_extra_tests.rs` and source review found no additional primitive defect; `dist.rs` sampling interval/statistics formulas reviewed without a new confirmed bug beyond known §4 `dist`/sampling issues; `rabin_gm_paillier.oven` Rabin/GM/Paillier formulas matched textbook definitions (subject to known validation/OOM and `TLP`/`RSA` issues); `keyspace.rs` direct sample-variable key (`b <-$ Bits(16); key=b`) correctly capped at 16 bits and literal zero key capped at 0 bits; `audit-axioms` still clean on the unmodified repository tree.
- Rounds 10–11 clean controls: expression checks (`-2^2` via script/`(-2)^2`, `2^3^2=512`, floor div/mod signs, shift/add precedence, boolean `not`/and/or, chained comparison rejection) matched expected semantics; `MD5("")`, `SHA1("")`, `CRC32("123456789")=3421780262` (=`0xcbf43926`), `RC4`, and genuine `DES` vector matched Python/reference; TLP/VDF source formulas and `dist.rs` sampling reviewed without a new confirmed fault; `bv.rs` SAT models are concretely re-evaluated and UNSAT results LRAT-verified; no new finding from finite/relational rewrite, `game_ir`/`CoreV3`, legacy/classical wrappers, or lattice HNF/LLL/sampling source review beyond known §4 families.
- Weird-edge round 12 clean controls: `PathORAM.init(1,1)` write/read returned exact `42` with height 1 / 2 leaves; `TraitorTracing.setup(1)`/`trace_keys` returned correct secret/traitor index; `FROST.keygen(4,2)` rejected `t>n`; `reverse("héllo")`/`reverse("a😀b")` preserved Unicode; negative rotations and `rotl`/`rotr` byte rotations behaved cyclically; `Z(1)`/`GF(2^1)` edge arithmetic and `Bit`/`Bytes` zero-width definitions did not produce a new confirmed fault beyond noted low-level edge behavior; normal protocol party names pass result-field assertions (control for AUD-PROTO-01).

**Anything I could not verify:**
- No independent Lean 4 kernel build/replay was performed in this session; only source reading and pure-Rust checks. Live `lake env lean` / `--certify-lean` certificate behavior was not re-tested to avoid duplicating the gate report's known Lean/V2 findings.
- Some peripheral/stdlib items in §4 (e.g., full ML-KEM ACVP encaps/decaps vectors beyond existing tests, full BLS pairing/TNFS edge cases, GPU/parallel paths) were only spot-checked, not exhaustively re-run.

---

## 4. Randomized / Semi-Randomized Exploration Log

Questions asked and experiments run (scratch under `/tmp/po-audit/`):

1. **“Does GF reject every non-degree-`n` / reducible modulus?”** Tested `GF(2^4,0x1b)`, `GF(2^8,0x1b)`, `GF(2^8,0x11b)`, `GF(2^4,0x3)`, `GF(2^64,X^4+X^3+X+1)`, `GF(2^8,0x101)`, `GF(2^8,0x211b)`. Found low-degree shorthand silently adds `x^n` (AUD-GF-01).
2. **“Do all AEAD/AES modes match a reference implementation on random inputs?”** Generated 40 randomized cross-checks against Python `cryptography` (AES-CTR/OFB/CFB/CMAC/GCM incl. non-12-byte nonces) and 15 ChaCha20-Poly1305 checks; all matched.
3. **“Does P384 scalar multiplication match an independent library for edge scalars 0,1,n-1,n/2, random?”** 36 scalars compared against Python affine secp384r1 implementation; all matched. Also checked P384 identity/compressed/off-curve rejection.
4. **“Does a self-hosted protocol preserve an arbitrary message value across lock/unlock or encrypt/decrypt?”** `TLP.lock([1,2,3])` → unlock gave `0x010203` `Bytes` (AUD-EVAL-01); `Str`/`Int` round-tripped correctly.
5. **“What bytes does `Ristretto255.*.to_hex` produce, and do they match RFC 9496?”** Compared RFC 9496 Appendix A.1 B[0..2]; output was byte-reversed Ed25519 encodings (AUD-EC-01).
6. **“Are equality and ordering consistent for field/ring elements?”** `Z(5)(0)` vs `5`, cross-modulus `Z(5)`/`Z(7)`, cross-field GF elements; found contradictory comparisons (AUD-EVAL-02).
7. **“Do the named matrix builtins respect `Matrix(F, ...)` metadata?”** `mat_mul`, `rref`, `inv` on GF matrices vs `M*M`/`M^-1`/`det(M)`; found field erasure and bogus inversion (AUD-MAT-01); invalid assignment row stored string (AUD-MAT-02).
8. **“Is P256 point validation range-canonical?”** Constructed `x = G.x + p`; `P256.is_on_curve` true but P384 rejects analogous point (AUD-EC-02).
9. **“Does `abs` handle minimum i128?”** `abs(-2^127)` returned negative; `-x` promoted to BigInt (AUD-MATH-01).
10. **“Do nested lvalues, braced multiline expressions, and contextual `using` parse consistently with indented/simple equivalents?”** Found desugaring/parser bugs (AUD-SYN-01/02/03); operator precedence/simple assignment controls behaved correctly.
11. **“Do algebra bodies obey module scoping?”** `const X = HIDDEN` succeeded outside `algebra G:` while `module G:` rejected it; duplicate `helper` lowering confirmed (AUD-IR-01).
12. **“Does `Byte` static validation reject `-1` like `256`, and does call binding reject positional+named duplicate?”** Found static gaps (AUD-TYP-01/02).
13. **“Do clean PPRF/BroadcastEnc/PathORAM/Sigma/BLS/GCM seed boundaries hold?”** PuncturedPRF eval/puncture parity and standard vectors held; no new bug.
14. **“Can a Lean char literal hide forbidden declarations from `audit-axioms`?”** Added `def quoteChar : Char := '"'` plus an `axiom` and theorem in a copied Lean tree; audit reported clean (AUD-LEAN-01), while changing to `'a'` reported the forbidden axiom (exit 5).
15. **“Is `2^lambda / 2^lambda` covered by `negl(lambda)`?”** Bound checker reported `bound valid` for constant loss `1` against `negl(lambda)` (AUD-BOUND-01); `1/2^16` control was correctly `bound INVALID`.
16. **“Does a module-qualified claim resolve only exact module-scoped schemes?”** `B.Foo` with only `A.Foo` declared passed `oven check` as warning (AUD-VERD-01); `B.Bar` gave `E_PROVER_UNBOUND_GAME`.
17. **“Do solver/lattice API edge cases handle zero polynomial and zero `x_bound`?”** `univariate_roots` returned `[]` for the zero polynomial and `coppersmith_small_root` returned `[]` for valid root `x=0` with `x_bound=0` (AUD-SLV-01/AUD-LAT-01); nonzero controls passed.
18. **“Do exact rewrite traces and estimator override JSON and MLWE `q` handling expose novel gaps?”** Confirmed unguarded rewrite rules, `q as u32` truncation, override cross-parameter fallback, and statistical Eq/Ne point-estimate behavior; these correspond to known §4 families (`rw_tdp_*`/`rw_*_hom`, `MLWE q u32`, ES-02 override bypass, DEEP-EVAL-04) and were not re-reported.
19. **“Does `Pow2Ratio` bound comparison account for repeated numerator terms?”** `bound: q_H / 2^lambda` with summed `(q_H + q_H) / 2^lambda` reported `bound valid` and `PAR-BAKED` (exit 0), while `(q_H + 1) / 2^lambda` control was `bound INVALID`/`BURNT` (exit 5) (AUD-BOUND-02); squared `(delta + delta + q_H)^2` variant also accepted.
20. **“Does `Hex.decode` validate RFC 4648 hex length like `hex"..."` literals?”** `Hex.decode("f") -> 0x0f`, `"0x1" -> 0x01`, `"a b" -> 0xab`, `"__" -> empty`; inline `hex"f"` literal rejected with `E_SYN_UNEXPECTED_TOKEN` (AUD-HEX-01).
21. **“Do broader Round 6–7 spot-checks across frontier stdlib, ML-KEM/NTT/CRT, certcheck LRAT/RAT/hop validation, recurrences, rewrite guards, and lattice constructions reveal more separate faults?”** No additional confirmed fault beyond §4 families: ML-KEM compress/NTT, CRT/Lagrange/matrix arithmetic, and valid hex round-trips were clean; LRAT/RAT/V1/V2 evidence paths reviewed fail closed or matched §4 known items; frontier dispatch size/range issues and rewrite guard exceptions are either known or insufficiently significant/novel to report separately.
22. **“Can valid Lean attribute whitespace hide custom axioms and false theorems from `audit-axioms`?”** `@[simp ] axiom hiddenAttrAxiom : False` plus `@[simp ] theorem hiddenAttrFalse : False := hiddenAttrAxiom` in an imported module still produced `AUDIT CLEAN`, `0 forbidden axiom(s)`, `784 theorem(s) checked`, exit 0; canonical `@[simp]` control reported `DIRTY (1 forbidden axiom ...)`, exit 5, and Lean `#print axioms` directly showed the theorem depends on the custom axiom (AUD-LEAN-02).
23. **“Is Spec 16 ES-11 fixed in the audited code, and does its regression fixture still run?”** `has_pq_hybrid_guard` still name/substring based; modified fixture theorem `hybrid_rsa_mlwe` with unused `MLWE` and `bound: Adv(RSA)` under QROM missed `E_ADEQ_QUANTUM_BROKEN_ASSUMP`, while identical control renamed `rsa_mlwe_check` emitted it and exited 5; original `es11_pqguard_name.oven` now parse-fails on `target: quantum 0 bits` (AUD-QUANT-01).
24. **“Does keyspace entropy tracing handle correlated keys such as `b xor b`?”** `b <-$ Bytes(16); key = b xor b` reported `Provable: 128.0 b`, `✓ OK`, exit 0 whereas identical literal zero key reported `0.0 b`, `BURNT (WEAK)`, exit 4; evaluator confirms `x xor x = 00...00`; source uses `max(l,r)` for XOR and `l+r` for concat without support/disjointness analysis (AUD-KEY-01).
25. **“Do parser precedence/associativity and basic evaluator conversions behave consistently with reference arithmetic?”** Tested `2^3^2=512`, `1+2*3=7`, floor `/`/`%` sign cases, `1<<2+1=8`, boolean precedence, chained comparison rejection, `int("0x10")=16`, `bytes([1,2,255])`, Unicode `len("héllo")=5`; all matched expected semantics.
26. **“Do legacy primitives match independent known-answer vectors?”** `MD5("")=d41d8cd98f00b204e9800998ecf8427e`, `SHA1("")=da39a3ee5e6b4b0d3255bfef95601890afd80709`, `CRC32("123456789")=3421780262` (`0xcbf43926`), RC4 vector `bbf316e8d940af0ad3`, and DES vector `85e813540f0ab405` matched hashlib/zlib/reference DES (no new finding).
27. **“Do a fresh sweep of finite/relational rewrite verification, pRHL/`CoreV3` certcheck paths, self-hosted TLP/VDF/classical wrappers, lattice HNF/LLL/sampling, and BV bitblasting/LRAT expose new issues?”** No new confirmed fault; source and live controls clean (Rounds 10–11 converged to 0 new findings; known §4 families excluded per audit instructions).
28. **“What happens with weird language/evaluator/protocol edge cases: reserved-field party names, zero rings/fields, Unicode reversal, tiny PathORAM/TraitorTracing/FROST, malformed Shamir, bitwise byte-length mismatch?”** Found protocol result collision for parties named `aborted`/`views` (AUD-PROTO-01); other weird edges either matched expected behavior or were low-level/contained and not worth separate findings; legacy KAT and Unicode reversal controls passed.

---

## 5. Commit and Model

- **Commit audited:** `65f8ea3` (branch `spec17-verified-reliability`; code under `compiler/`, `lean/`, `docs/` unchanged from `488acf9`, `oven 0.5.1`).
- **Auditor model:** DeepSeek V4.1 Flash 1214.
