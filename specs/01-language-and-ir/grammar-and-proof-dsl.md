# ProofOven Module 1 — Canonical `.oven` Grammar, Proof/Scenario DSL & Diagnostic Registry (v2)

> **Parent Module:** [`specs/01-language-and-ir/plan.md`](plan.md)  
> **Companion Specs:** [`textbook-and-research-coverage.md`](textbook-and-research-coverage.md) · [`../02-stdlib-primitives-and-assumptions/plan.md`](../02-stdlib-primitives-and-assumptions/plan.md) · [`../04-security-prover-and-complexity/plan.md`](../04-security-prover-and-complexity/plan.md) · [`../06-rust-runtime-and-integrations/cli-plan.md`](../06-rust-runtime-and-integrations/cli-plan.md) · [`../08-verification-and-test-suite/plan.md`](../08-verification-and-test-suite/plan.md)  
> **Canonical File Extensions:** `.oven` (source modules), `.scenario.oven` (optional standalone scenario files), `.pohint` (optional Tier-2 untrusted proof hints), `.oven.layout.json` (GUI sidecar layout), `.oventrace.{jsonl,arrow,parquet}` & `.ovenblobs` (execution traces).

---

## 1. Design Philosophy: Abstract Math-First, Keyboard-First & Turing Complete

This specification defines the **v2 canonical `.oven` surface grammar**, **progressive L0–L3 proof/scenario DSL**, and **Diagnostic Code Registry** consumed by `proofoven-syntax`, `proofoven-ir`, `oven bake`, and Module 08's soundness mutation suite.

Every grammar rule obeys seven design invariants:
1. **Abstract, Crypto-First Ergonomics (Zero Systems Boilerplate):** `.oven` reads like publication-grade IACR / `cryptocode` / Cryptol notation—not low-level Rust. Bindings (`r <-$ Z_p^*`, `y = g^r`) need no `let`/`mut`/`lin`/`;`; first-class arrow functions (`f = (x) => x xor k`, including curried `(k) => (m) => ...`) enable clean functional composition; effects and cost grades are **inferred automatically** (annotated only when constraining or asserting a bound); quantum linearity is inferred from `Qubit`/`QReg` types; dot notation (`ElGamal.ThresholdExp`, `ZKP.verify`) and bidirectional literal inference replace `::<>` turbofish and casts; comprehensions (`[H(x)^a | x in X]`) replace manual index loops; inline party arrows (`L -> S: ...`) replace channel plumbing; `stub`/`using` cleanly swaps real primitives vs. ideal stubs; high-level `zk_tx` models shielded/contract ZKP transactions; `print`/`log`/`assert` and `bench` (`time`/`bigo`) work inline and are stripped cleanly as zero-effect trace/profiling ops during Lean 4 proof lowering; and one-line `threat` headers replace boilerplate structs.
2. **Indentation-Clean Blocks (With Optional `{}`):** Significant indentation (`:` + indent, like Lean 4 / Python) is the clean default; `{ ... }` braces remain valid for inline single-line blocks. Both lower identically into a lossless `rowan` CST preserving all comments and whitespace.
3. **Keyboard-First ASCII Canonical Source + LSP Visual Prettification:** **Plain keyboard ASCII is ALWAYS the canonical on-disk syntax** (`xor`, `<-$`, `->`, `<<<`, `>>>`, `inter`, `union`, `in`, `after`, `||`, `tensor`, `<=`, `>=`, `!=`, `forall`, `exists`, `lambda`, `delta`, `Z_p`, `F_q`). Obscure non-keyboard symbols like `⊕` (`U+2295`) are **never required** to type. Optional Unicode math aliases remain accepted, `oven lsp` supports **non-destructive visual math prettification** (rendering `xor` as `⊕`, `<-$` as `←$`, `->` as `→`, `lambda` as `λ` on screen without modifying the ASCII file on disk), and `oven latex` always emits textbook LaTeX (`\oplus`, `\sample`, `\lll`, `\lambda`, `\mathbb{Z}_p`).
4. **Turing Complete by Design (With Sound Lean 4 Lowering):** `.oven` is **fully Turing complete**—supporting general & mutual recursion, unrestricted `while` / `loop` (`break`/`continue`), mutable local/party state, and dynamic collections (`List`, `Set`, `Map`)—so cryptographers can implement *any* algorithm, rejection sampler, adaptive adversary, simulator, or variable-round protocol freely. See Section 2.4 for how Turing-complete programs lower soundly to Lean 4's `SPMF` kernel.
5. **Manual *and* Loop-Driven Multi-Round Protocols:** Protocols and execution scenarios support **both** explicit manual round-by-round descriptions (`round 1:`, `round 2:`, `round 3:`) **and** loop-driven multi-round schedules (`round r in 1..=delta:`, `for r in 1..=delta:`, `while not converged:`), plus manual or looped stepping inside `scenario` blocks.
6. **Built for Large, Paper-Scale Proofs:** Modular `lemma`s, incremental **game-diff patching** (`game H2 = H1 with:`), multi-case `proof` blocks (`case honest:`, `case corrupt(L):`, `case corrupt(S):`), inline `~>` hop chains with `| loss:`, and automatic `check_bound` ledgers keep 10-hop multi-party proofs concise and readable.
7. **Zero Escape Hatches & Single Diagnostic Contract:** All frontiers (symmetric/masking, lattices, quantum/QROM, ZKP/folding, reactive MPC, DP/PPML, custom `detector`/`attack_model`) share one cohesive syntax and one canonical `E_*`/`W_*` diagnostic registry.

---

## 2. Lexical Grammar, Operator Precedence & Turing Completeness

### 2.1 Minimal Reserved Keywords (26 Hard Keywords)

To prevent collisions with common cryptographic variable names (`round`, `state`, `key`, `msg`, `nonce`, `party`, `proof`, `seed`, `tag`, `share`, `table`, `cost`, `bound`), `.oven` keeps its hard keyword set intentionally small:

**Hard Keywords (26):**
`import`, `module`, `fn`, `if`, `then`, `else`, `match`, `for`, `while`, `loop`, `break`, `continue`, `in`, `return`, `verify`, `abort`, `send`, `recv`, `and`, `or`, `not`, `xor`, `true`, `false`, `forall`, `exists`.

**Contextual Declaration & Clause Keywords** *(recognized only at declaration heads or specific clauses; freely usable as identifiers everywhere else)*:
`level`, `secparam`, `const`, `field`, `type`, `struct`, `enum`, `algebra`, `sbox`, `scheme`, `is`, `impl`, `stub`, `oracle`, `assumption`, `functionality`, `protocol`, `zk_tx`, `contract`, `public`, `private`, `require`, `game`, `simulator`, `scenario`, `detector`, `attack_model`, `test`, `property`, `bench`, `time`, `bigo`, `plot`, `lemma`, `theorem`, `proof`, `refine`, `realizes`, `requires`, `assuming`, `threat`, `oracles`, `channels`, `parties`, `party`, `cohort`, `state`, `leakage`, `round`, `phase`, `on`, `input`, `inputs`, `step`, `corrupt`, `heal`, `sim`, `with`, `replace`, `case`, `using`, `by`, `loss`, `bound`, `claim`, `check_bound`, `admit`, `sketch`, `declassify`, `erase`, `discard`, `apply`, `ctrl`, `adjoint`, `measure`, `measure_proj`, `interactive`, `session_state`, `where`, `decreases`, `expected_iters`, `tensor`, `after`, `inter`, `union`, `sum`, `prod`, `expect`, `attack`, `output`, `leak`, `deliver`, `print`, `log`, `assert`, `yield`.

`is` is recognized only after a scheme header (`scheme S is Kind` / `scheme S(params) is Kind`) or between a scheme expression and a notion name in a theorem/lemma `claim: S is Notion`; it remains an ordinary identifier everywhere else.

### 2.2 Literals & Bidirectional Type Inference

| Literal Class | Examples | Typed Interpretation |
| :--- | :--- | :--- |
| **Int / SymNat / Inferred Field** | `0`, `1`, `256`, `3329`, `0x63` | Inferred bidirectionally as `Nat`, `SymNat`, `Byte`, `Word(w)`, `GF(2^n)`, or `Z_q` from context! |
| **Hex Byte Literal** | `hex"00112233"`, `HEX"0011_2233 4455"` | Exact `Bytes` literal (spaces/`_` allowed as visual separators; even hex-digit count enforced at lex time) |
| **Explicit-Width Bitvector** | `0x1b:8`, `0b10110:5`, `0:128` | Optional `:w` width suffix when unconstrained by context (`^` is exponentiation or postfix `^-1`, never `0^lambda`) |
| **Real / Exact Rational / Prob** | `0.25`, `1/4`, `3.2`, `2^-128` | Exact `Rat` / `Real` (critical for `ReductionFalsifier` & TVD bounds) |
| **Polynomial Literal** | `X^256 + 1`, `X^8 + X^4 + X^3 + X + 1` | Folded directly inside `GF(2^n, ...)` (e.g., `0x11b`) / `PolyRing(...)` |
| **Domain Tag / String** | `"psi_ca/w"`, `"H1"` | Automatically typed as `Domain<"psi_ca/w">` in oracle positions, else `Str` |
| **Attributes & Doc Comments** | `[constant_time, ddt, lat]`, `@latex(fig = "fig:4")`, `/// doc` | Preserved losslessly in CST |

### 2.3 Resolving the Classic Crypto `^` Ambiguity (Precedence Table)

- **`^` is ALWAYS Exponentiation** (right-associative, highest binary precedence): `g^a`, `2^lambda`, `X^256 + 1`, `a * g^x` parses unambiguously as `a * (g^x)`.
- **`xor` (canonical ASCII) / optional `⊕` is ALWAYS Bitwise XOR / Direct Sum** (bitwise precedence): `a xor b` (rendered visually as `a ⊕ b` by `oven lsp` and exported as `\oplus` by `oven latex`).
- **`||` is Concatenation (`Bits`) or Parallel Composition (`Package`)**, cleanly separated from logical `or` and assumption disjunction `|`.

| Prec | Canonical ASCII *(Optional Unicode / LSP Display)* | Assoc | Meaning |
| :---: | :--- | :---: | :--- |
| **19** | `f(x)`, `a[i]`, `a[lo..hi]`, `a[i : w]`, `a.field`, `x^-1`, `Type { field: value }`, `adjoint(U)` *(U†)* | Left | Postfix call, index, slice/bit-range, field access, postfix inverse (`f^-1(x)` = `(f^-1)(x)`), struct literal, projection, unitary dagger |
| **18** | `^` | Right | Exponentiation (`g^a`, `2^lambda`, `X^n`, `x ^ -2`; exact `^-1` is postfix inverse) |
| **17** | `-x`, `~x` | Prefix | Negation, bitwise NOT (looser than `^`: `-2^2 = -4`, `-x^-1 = -(x^-1)`) |
| **16** | `tensor` *(⊗)*, `after` / `@>` *(∘)* | Left | Quantum/vector tensor product; package sequential composition |
| **15** | `*`, `/`, `%`, `clmul` | Left | Multiplication, division, modulo, carry-less mul |
| **14** | `+`, `-` | Left | Addition, subtraction (field, ring, modular word, `SymNat`, set difference) |
| **13** | `<<<` *(⋘)*, `>>>` *(⋙)*, `<<`, `>>` | Left | Cyclic rotate left/right, logical shift left/right |
| **12** | `inter` *(∩)* | Left | Set intersection (binds tighter than `union` / `\|\|`) |
| **11** | `\|\|` *(‖)*, `union` *(∪)* | Left | Bitvector concat; parallel package comp; set union |
| **10** | `&` | Left | Bitwise AND |
| **9** | `xor` *(⊕)* | Left | Bitwise XOR / direct sum (elementwise on matching-shape arrays/matrices) |
| **8** | `\|` | Left | Bitwise OR (bit exprs) / assumption disjunction (`assuming DDH \| MLWE`) |
| **7** | `\|>` | Left | Pipeline application (`x \|> f` → `f(x)`, `x \|> f(a)` → `f(x, a)`, `x \|> xor(k)` → `x xor k`) |
| **6** | `..`, `..=` | Left | Ranges; chained ranges parse left-associatively |
| **5** | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` *(∈)*, `~=` *(≈)*, `~=_c`, `~=_s`, `===` | Left | Comparisons (chained comparisons parse left-associatively), set membership, indistinguishability relations |
| **4** | `not x` / `!x` | Prefix | Logical NOT (looser than comparisons, tighter than `and`) |
| **3** | `and` / `&&` *(∧)* | Left | Logical AND |
| **2** | `or` *(∨)* | Left | Logical OR (distinct from `\|\|` concat) |
| **1** | `==>` *(⇒)*, `<==>` *(⇔)* ; `realizes`, `indiff` | Right (`==>`, `<==>`); Left (`realizes`, `indiff`) | Logical implication/equivalence; contextual realization and indifferentiability. All share the lowest level: `A realizes F ==> B` = `(A realizes F) ==> B`, while `A ==> B realizes F` = `A ==> (B realizes F)` |

*(Matches `Parser::parse_expr_bp` / `Parser::infix_op`. Cardinality `|expr|` and inline sampling `<-$ expr` parse their operand at the next level above `|`. The arrow function `(x) => expr` / `x => expr` is a primary expression whose body extends as far right as possible, not an infix operator. Statement-level compound assignment operators `+=`, `-=`, `*=`, `/=`, `%=`, `xor=`, `&=`, `|=`, `<<=`, `>>=` desugar cleanly on identifier, nested index, and field targets. Inner product uses `inner(a, b)` or optional `⟨a, b⟩` so `<` and `>` never clash with comparisons.)*

### 2.4 Turing Completeness & Sound Lean 4 Lowering Contract

`.oven` is **unrestrictedly Turing complete** for execution, simulation, cryptanalysis, and prototyping:
- Supports arbitrary **`while cond:`**, **`loop:`** (`break` / `continue`), **general & mutual recursion** (`fn f(...)`), **mutable state**, and **dynamic collections** (`List`, `Set`, `Map`, `Bits[*]`).
- **How Turing completeness stays 100% sound in Lean 4 (`ProofOven.Kernel`):**
  1. **Statically Bounded / PPT / QPT Code (Default in Crypto):** `for` loops, `decreases <measure>` structural recursion, and `@ Cost { time: T }` fuel-bounded routines lower directly to **total** `GradedComp` terms in Lean 4.
  2. **Unbounded Las Vegas / Rejection-Sampling Loops (`while cond @ expected_iters(E):`):** Execute unboundedly in `proofoven-eval` (e.g., ML-DSA rejection sampling, Falcon Gaussian sampling, FF1 cycle-walking FPE, rational secret sharing) and lower in Lean 4 to **`SPMF` fuel-limit semantics** ($\bigsqcup_{k \in \mathbb{N}} \text{runFuel}\ k\ c$, where non-termination contributes mass to `none` in `PMF (Option α)`). Under L3, Gate 5 verifies termination probability $\Pr[\text{terminates}] = 1$ (or $\ge 1 - \varepsilon_{\text{abort}}$), rejecting unproven infinite loops with `E_LEAN_TERMINATION_UNPROVED`.

---

## 3. Complete Surface Grammar (v2 Clean EBNF)

*Notation:* `Block` denotes either an indented suite (`':' NEWLINE INDENT Item+ DEDENT`) or a braced block (`'{' Item* '}'`), and `NL` denotes newline or optional `';'`.

```ebnf
(* ====================================================================== *)
(* 1. FILE, LEVEL, IMPORTS & TOP-LEVEL DECLARATIONS                       *)
(* ====================================================================== *)
SourceFile      ::= TopDecl* EOF
Attr            ::= '[' ArgList ']' | '@' Ident ('(' ArgList? ')')?

TopDecl         ::= LevelDecl | ImportDecl | ModuleDecl | SecParamDecl
                  | ConstDecl | TypeDecl | StructDecl | EnumDecl
                  | AlgebraDecl | SBoxDecl | SchemeDecl | ImplDecl | StubDecl
                  | OracleDecl | AssumptionDecl
                  | FunctionalityDecl | ProtocolDecl | ZkTxDecl | GameDecl
                  | SimulatorDecl | ScenarioDecl | DetectorDecl
                  | AttackModelDecl | TestDecl | PropertyDecl | BenchDecl | FnDecl | SketchDecl
                  | LemmaDecl | TheoremDecl | RefineDecl

LevelDecl       ::= 'level' ('L0' | 'L1' | 'L2' | 'L3') NL
ImportDecl      ::= 'import' ImportPath (',' ImportPath)* NL
ImportPath      ::= DotPath ('.' '{' Ident (',' Ident)* '}' | 'as' Ident)?
ModuleDecl      ::= Attr* 'module' Ident ParamDeclList? Block
SecParamDecl    ::= 'secparam' Ident ('=' Expr)? NL
ConstDecl       ::= 'const' Ident (':' Type)? '=' Expr NL
TypeDecl        ::= 'type' Ident ParamDeclList? ('=' Type)? NL     (* opaque if '=' omitted at L0 *)

ParamDeclList   ::= '(' ParamDecl (',' ParamDecl)* ')'
ParamDecl       ::= ('secparam' | 'const')? Ident (':' TypeOrBound)? ('=' Expr)?

(* ====================================================================== *)
(* 2. LAYER 1 & 2: S-BOXES, ALGEBRAS, SCHEMES, FUNCTIONS (TURING-COMPLETE)*)
(* ====================================================================== *)
SBoxDecl        ::= Attr* 'sbox' Ident '(' Ident ':' Type ')' '->' Type Attr?
                    ('where' WhereBindList)? ('=' ArrayLit NL | Block)

AlgebraDecl     ::= Attr* 'algebra' Ident ParamDeclList? (':' TraitBounds)?
                    ('=' Type NL | Block)
SchemeDecl      ::= Attr* 'scheme' Ident ParamDeclList? ('is' KindName ('+' KindName)*)? Block
KindName        ::= 'SymEnc' | 'Aead' | 'AEAD' | 'PKE' | 'KEM' | 'Sig' | 'MAC' | 'Hash' | 'Codec' | 'BlockCipher'
ImplDecl        ::= Attr* 'impl' Path ('for' Type)? ('where' PropExpr)? Block

FnDecl          ::= Attr* 'fn' Ident ParamDeclList? ('->' Type)?
                    ('!' EffectRow)? ('@' CostSpec)? ('decreases' Expr)? Block
SketchDecl      ::= Attr* 'sketch' Ident ParamDeclList? ('->' Type)? NL  (* L0 whiteboard op *)
StubDecl        ::= Attr* 'stub' Ident ParamDeclList? (':' Type)?
                    ('as' DotPath ('(' ArgList? ')')?)? (Block | NL)     (* clean ideal stub swappable via `using` *)
ZkTxDecl        ::= Attr* ('zk_tx' | 'contract') Ident ParamDeclList?
                    ('private' ':' ParamDeclList NL?)?
                    ('state' ':' FieldInitList NL?)?
                    'require' Block                                      (* high-level ZKP contract/tx sugar *)
TestDecl        ::= Attr* 'test' StringLit Block                         (* inline unit test; stripped in Lean proofs *)
PropertyDecl    ::= Attr* 'property' StringLit ('(' KeyValList ')')? Block (* property test w/ shrinking; stripped in proofs *)
BenchDecl       ::= Attr* 'bench' StringLit? Block                       (* local device `time(...)`, `bigo(...)`, `plot(...)` *)

(* ====================================================================== *)
(* 3. ORACLES & FIRST-CLASS HARDNESS ASSUMPTIONS                          *)
(* ====================================================================== *)
OracleDecl      ::= Attr* 'oracle' Ident ParamDeclList? ':' Type (Block | NL)

AssumptionDecl  ::= Attr* 'assumption' Ident ParamDeclList? Block
AssumpClause    ::= 'assuming' AssumpConj NL?
AssumpConj      ::= AssumpDisj (',' AssumpDisj)*                   (* A, B  = both required *)
AssumpDisj      ::= AssumpAtom ('|' AssumpAtom)*                   (* A | B = hybrid OR combiner *)
AssumpAtom      ::= DotPath ('(' ArgList? ')')?

(* ====================================================================== *)
(* 4. LAYER 3: FUNCTIONALITIES, PROTOCOLS (MANUAL & LOOP ROUNDS), GAMES   *)
(* ====================================================================== *)
FunctionalityDecl ::= Attr* 'functionality' Ident ParamDeclList? Block

ProtocolDecl    ::= Attr* 'protocol' Ident ParamDeclList?
                    ProtoHeaderClause* Block
ProtoHeaderClause ::= 'realizes' DotPath ('(' ArgList? ')')? NL?
                    | 'requires' DotPath (',' DotPath)* NL?
                    | AssumpClause
                    | 'threat' ThreatSpec NL?
                    | 'oracles' OracleBind (',' OracleBind)* NL?
                    | 'channels' ChannelBind (',' ChannelBind)* NL?

(* Manual round-by-round OR loop-driven multi-round OR reactive event handlers *)
ProtoStmt       ::= 'state' ':' FieldInitList NL
                  | 'round' IntLit Block                           (* manual round 1, round 2, ... *)
                  | 'round' Ident 'in' RangeExpr Block             (* looped multi-round: round r in 1..=delta: *)
                  | 'phase' StringLit Block
                  | 'party' Ident ParamDeclList? Block
                  | Ident ':' Block                                (* inline party action inside a round *)
                  | Ident '->' Ident ':' Expr NL                   (* inline message arrow: L -> S: (r, C, pi) *)
                  | 'on' Trigger ('when' Expr)? Block
                  | Stmt

Trigger         ::= 'input' '(' Ident (',' Pattern)? ')'
                  | 'recv' '(' Ident ',' Pattern ')'
                  | 'corrupt_msg' '(' Pattern ')'
                  | 'leakage' '(' Pattern ')'
                  | 'round' '(' IntLit ')'
                  | 'corrupt' '(' Ident ')'
                  | 'heal' '(' Ident ')'
                  | 'sim' '(' Pattern ')'

(* Games, Incremental Game-Diff Patching, Interactive Oracles & Simulators *)
GameDecl        ::= Attr* 'game' Ident ParamDeclList? ('->' Type)? Block
                  | Attr* 'game' Ident '=' Expr 'with' GamePatchBlock  (* 2-line diff patching! *)
GamePatchBlock  ::= ':' NEWLINE INDENT GamePatchItem+ DEDENT
                  | '{' GamePatchItem* '}'
GamePatchItem   ::= 'replace' Expr 'by' Expr NL
                  | 'on' Trigger ('when' Expr)? Block
                  | 'interactive' 'oracle' Ident Block             (* concurrent multi-step session oracle *)
                  | Stmt

SimulatorDecl   ::= Attr* 'simulator' Ident 'for' DotPath 'realizing' DotPath
                    (Block | 'by' 'synthesize' ('(' ArgList? ')')? NL)

(* ====================================================================== *)
(* 5. SCENARIOS (EXACT `=` / RANDOM `<-$` INPUTS & MANUAL/LOOP STEPPING)  *)
(* ====================================================================== *)
ScenarioDecl    ::= Attr* 'scenario' StringLit 'for' Expr Attr? Block
ScenarioItem    ::= 'inputs' ':' NEWLINE INDENT InputBind+ DEDENT
                  | 'parties' ':' PartyCorruptList NL
                  | 'network' ':' KeyValList NL
                  | 'attack' Ident Block
                  | 'step' 'round' IntLit ('with' KeyValList)? NL  (* manual round stepping *)
                  | 'for' Ident 'in' RangeExpr Block               (* loop-driven round stepping *)
                  | 'expect' ':' InvariantList NL
InputBind       ::= DotPath ('[' (Expr | Ident 'in' RangeExpr) ']')?
                    ('=' Expr | ('<-$' | '←$') Expr ('where' Expr)? | '<-' Expr) NL
                                                                         (* exact `=`, random `<-$`, or algorithmic generator `<- gen(r)` *)
                  | Ident '.' 'coins' '(' StringLit (',' KeyValList)? ')' '=' Expr NL

(* Open-world extensible vulnerability detectors & attack templates (Phase 3+) *)
DetectorDecl    ::= Attr* 'detector' Ident 'on' ('BitWordIR' | 'AlgLatQIR' | 'ProtoIR') Block
AttackModelDecl ::= Attr* 'attack_model' Ident 'on' ('BitWordIR' | 'AlgLatQIR' | 'ProtoIR') Block

(* ====================================================================== *)
(* 6. LARGE-SCALE THEOREMS, LEMMAS, MULTI-CASE PROOFS & REFINEMENT        *)
(* ====================================================================== *)
LemmaDecl       ::= Attr* 'lemma' Ident ParamDeclList?
                    TheoremHeader* 'proof' ProofBlock
TheoremDecl     ::= Attr* 'theorem' Ident ParamDeclList?
                    TheoremHeader* ('proof' ProofBlock)?
                    ('refine' RefineBlock)?
RefineDecl      ::= 'refine' Ident RefineBlock

TheoremHeader   ::= 'requires' DotPath (',' DotPath)* NL
                  | AssumpClause
                  | 'threat' ThreatSpec NL
                  | 'claim' ':' ClaimExpr NL
                  | 'bound' ':' BoundExpr NL

ProofBlock      ::= ':' NEWLINE INDENT ProofItem+ DEDENT | '{' ProofItem* '}'
ProofItem       ::= 'case' CaseHead ('using' Expr)? ProofBlock     (* honest / corrupt(L) / corrupt(S) *)
                  | GameDecl                                       (* inline `game H2 = H1 with:` *)
                  | HopChain NL
                  | 'by' HopStrategy NL
                  | 'check_bound' Expr '<=' Expr NL
                  | Stmt
CaseHead        ::= 'honest' ('(' IdentList ')')? | 'corrupt' '(' IdentList ')' | Ident

HopChain        ::= Expr ('~>' Expr 'by' HopStrategy ('|' 'loss' ':' BoundExpr)?)+
HopStrategy     ::= 'egg' ('(' ArgList? ')')?
                  | 'rewrite' '(' StringLit ')'
                  | 'bad_event' '(' Ident ')' ('using' DotPath)?
                  | 'stat_tvd' ('(' ArgList? ')')?
                  | 'renyi' '(' 'alpha' '=' Expr ')'
                  | 'reduce' AssumpAtom ('using' Expr)?
                  | 'hybrid' Ident 'in' RangeExpr 'using' Expr
                  | 'qrom_o2h' '(' 'mode' '=' Ident ',' 'queries' '=' Expr ')'
                  | 'forking' '(' 'oracle' '=' Ident ',' 'queries' '=' Expr ')'
                  | 'tree_forking' '(' 'arities' '=' ArrayLit ',' 'oracle' '=' Ident ')'
                  | 'induct' '(' 'measure' '=' Expr ',' 'base' '=' HopStrategy ',' 'step' '=' HopStrategy ')'
                  | 'quantum_rewind' '(' 'mode' '=' Ident ')'
                  | 'sim_synth' '(' Ident ')'
                  | 'admit' '(' StringLit (',' 'bound' '=' BoundExpr)? ')'
                  | 'lean' '(' StringLit ')'

(* ====================================================================== *)
(* 7. STATEMENTS (TURING-COMPLETE CONTROL FLOW + CRYPTO PRIMITIVES)       *)
(* ====================================================================== *)
Stmt            ::= ('let' 'mut'?)? Pattern (':' Type)? '=' Expr NL
                  | Pattern ('<-$' | '←$') Expr NL
                  | Pattern '<-' ('recv' Expr | 'query' Expr | 'measure' Expr ('in' Expr)?) NL
                  | '(' Pattern ',' Pattern ')' '<-' 'measure_proj' Expr ('in' Expr)? NL
                  | 'verify' Expr ('else' 'abort' ('(' StringLit ')')?)? NL
                  | 'declassify' '(' Expr ')' 'by' PropExpr NL
                  | 'apply' Expr 'to' Expr NL
                  | 'ctrl' '(' Expr ')' Block
                  | 'adjoint' Block
                  | 'discard' '(' Expr ')' NL
                  | 'erase' '(' IdentList ')' NL
                  | 'send' Expr 'to' Ident NL
                  | 'output' Expr NL
                  | 'print' '(' ArgList? ')' NL                          (* zero-effect trace print; stripped in Lean proofs *)
                  | 'log' '(' ArgList ')' NL                             (* logs party input/output/view/action to trace *)
                  | 'assert' '(' Expr (',' StringLit)? ')' NL            (* executable runtime assertion *)
                  | 'yield' Expr NL                                      (* algorithmic input generator yield *)
                  | 'time' '(' Expr (',' KeyValList)? ')' NL             (* local device wall-clock benchmark inside `bench` *)
                  | 'bigo' '(' Expr (',' KeyValList)? ')' NL             (* static + empirical Big-O check inside `bench` *)
                  | 'plot' '(' ArgList ')' NL                            (* terminal Braille + PGFPlots/SVG curve inside `bench` *)
                  | 'leak' '(' ArgList ')' NL
                  | 'deliver' '(' Ident ',' Expr ')' NL
                  | 'for' Ident 'in' RangeExpr Block
                  | 'while' Expr ('@' 'expected_iters' '(' Expr ')')? Block
                  | 'loop' Block
                  | 'break' Expr? NL | 'continue' NL
                  | 'if' Expr ('then' Expr 'else' Expr NL | Block ('else' (IfStmt | Block))?)
                  | 'match' Expr Block
                  | 'return' Expr? NL
                  | 'abort' ('(' StringLit ')')? NL
                  | Expr NL

(* First-class arrow functions / closures & concrete-vs-stub `using` calls *)
LambdaExpr      ::= '(' ParamDeclList? ')' '=>' (Expr | Block)           (* e.g. `(x) => x xor k`, `(k) => (m) => enc(m, k)` *)
UsingOverride   ::= 'using' Ident '=' Expr (',' Ident '=' Expr)*         (* e.g. `Proto(using H = SHA256)(...)` *)

Type            ::= 'Bits' '(' (Expr | '*') ')' | 'Byte' | 'Word' '(' Expr ')'
                  | 'Real' | 'Complex' | 'Float' | 'FixedPoint'
                  | 'Share' '(' Type ',' Expr (',' Ident)? ')'
                  | 'Circuit' '(' Type '->' Type ')' | 'Qubit' | 'QReg' '(' Expr ')'
                  | Type '[' Expr? ']'                              (* Array / dynamic List *)
                  | DotPath ('(' ArgList? ')')?
```

### 3.1 External Tier-2 Hint File Grammar (`.pohint`)

For Tier-2 semi-automatic proofs (Module 04 Section 2.4), researchers can supply untrusted advice in a sidecar `.pohint` file (100% kernel-verified by Lean 4):

```ebnf
HintFile        ::= 'hints' 'for' DotPath Block
HintItem        ::= 'invariant' Ident 'across' RangeExpr ':' PropExpr NL
                  | 'milestone' Ident '=' Expr NL
                  | 'match_order' ':' '[' DotPath (',' DotPath)* ']' NL
                  | 'sim_skeleton' Ident Block
                  | 'egg_budget' ':' KeyValList NL
                  | 'falsify_domain' ':' KeyValList NL
```

---

## 4. Progressive Formalization Semantics (L0 → L3)

Every `.oven` file (or `theorem`) carries an effective rigor level (`level L0..L3` or `oven bake --level L0..L3`):

| Level | Permitted Constructs | Blocked Constructs | `oven compile` / `oven bake` Outcome |
| :--- | :--- | :--- | :--- |
| **L0 (Sketch)** | `sketch` ops, opaque `type T`, asymptotic `negl(lambda)`/`PPT`, omitted `threat` | Syntax & basic type mismatches | Mock execution + Overleaf `\PODraft` LaTeX; `oven bake` warns `W_DRAFT_SKETCH` |
| **L1 (Runnable)** | Concrete algebras/params, `threat`, `functionality`, `scenario` (`inputs` exact/random, manual/loop rounds) | `sketch` inside executable targets | Full `oven roast`/`sweep`/`trace`/`bigo`, warning-mode Adequacy Gate, bounded SMT + `ReductionFalsifier` (`🔥 BURNT` on attacks; a clean run is **`◌ PROOFED`**, never `✓ BAKED`) |
| **L2 (Outline)** | `lemma`, `game H2 = H1 with:`, multi-case `proof`, `by admit(...)`, `by lean(...)`, asymptotic bounds | Adequacy Gates 1–5 failures, broken reductions, dropped terms | Structural proof & bound ledger checked; returns **`◐ PAR-BAKED`** if $\ge 1$ `admit` remains, **`🔥 BURNT`** on any failing hop |
| **L3 (Certified)** | Zero `sketch`, zero `admit`, zero unclosed `sorry`, concrete `refine` bounds (for non-IT), termination proven for unbounded loops | Any `admit`, any unverified rewrite, any undocumented Lean axiom, $\lambda_{\text{prov}} < \lambda_{\text{target}}$ | Full Lean 4 kernel certificate + Gate-5 completeness + concrete complexity dossier → **`✓ BAKED`** (or **`⚠ BURNT (WEAK)`** / **`🔥 BURNT`**) |

---

## 5. Manual vs. Loop-Driven Multi-Round Protocols (Clean Examples)

Both styles compile to the exact same canonical `ProtoIR` and `StatePkg` handlers:

```oven
// Style A: Manual Round-by-Round (ideal for 2-3 round protocols like Schnorr / FROST / AKE)
protocol SchnorrID(G: PrimeOrderGroup(lambda))
  round 1:
    P: r <-$ Z_q;  A = g^r
    P -> V: A
  round 2:
    V: c <-$ Z_q
    V -> P: c
  round 3:
    P: z = r + c * sk
    P -> V: z
    V: verify g^z == A * pk^c  else abort("bad_response")
       output true

// Style B: Loop-Driven Multi-Round + Turing-Complete Stopping Condition
protocol AdaptiveQueryProto(delta, max_err)
  round r in 1..=delta:
    L -> S: query_r
    S -> L: resp_r

  // Or data-dependent unbounded loop (Turing complete):
  while not converged and err < max_err:
    L -> S: refine_step()
    S -> L: updated_state
```

### 5.1 Direct Function & Protocol Invocation (`oven eval` / `oven repl`)

Both `fn` and `protocol` definitions are **directly callable as first-class expressions**—inside `.oven` code, in one-liner CLI calls (`oven eval`), or interactively in `oven repl`—without needing to wrap them in a `scenario` block:

```oven
// Call a cipher function directly on concrete or sampled keys:
ct = Caesar.enc(Alpha26("HELLO"), 3)               // => [10, 7, 14, 14, 17] ("KHOOR")
ct2 = AES128.encrypt(pt = pt, key = <-$ uniform(Bits(128)))   // random key draw inline

// Call a multi-party protocol just like a function (named per-party inputs):
res = PSI_CA(S.InitSet = {0x01, 0x02, 0x03}, L.RoundUpdate = [{0x02, 0x99}])
res.L.output                                       // => [RoundCard(1, 1)]
res.views.S                                        // => full PartyView (messages, coins, RO queries, state)
```

### 5.2 Functional Closures, Party Logging, Input Generators, Exact vs. Stub Swaps, `zk_tx` & In-Code `bench`

All six everyday workflow features stay minimal, readable, and non-intrusive—and trace/benchmark constructs (`print`, `log`, `bench`) are automatically stripped as zero-effect ops during Lean 4 proof lowering:

```oven
// 1. First-class arrow functions (normal & curried) + print / assert
shift  = (k, m) => Caesar.enc(m, k)
make_c = (k) => (m) => Caesar.enc(m, k)            // curried: returns a cipher specialized to key k
enc3   = make_c(3)
ct     = enc3(Alpha26("HELLO"))
print("ciphertext =", Alpha26.decode(ct))
assert(Caesar.dec(ct, 3) == Alpha26("HELLO"), "round-trip failed")

// 2. Concrete primitive vs. high-level ideal stub swap (`stub` + `using`)
stub H_ideal : Bits(*) -> Bits(256) as RandomOracle
res_real = PSI_CA(using H = SHA256)(S.InitSet = {1, 2}, L.RoundUpdate = [{2, 9}])
res_stub = PSI_CA(using H = H_ideal)(S.InitSet = {1, 2}, L.RoundUpdate = [{2, 9}])
log(res_real.views.S, res_real.views.L)            // full multi-round inputs, outputs, coins & messages

// 3. Algorithmic input generator (drive ciphers, OT, MPC, garbling, obfuscation, or protocols)
gen_sets = (r) => { SHA256(r || i) | i in 0..(r * 8) }
res_gen  = PSI_CA(S.InitSet = gen_sets(1), L.RoundUpdate = [gen_sets(r) | r in 1..=5])

// 4. High-level ZKP contract-style transaction proof (compiles to R1CS/PLONK + Picus check)
zk_tx ShieldedTransfer(root: Field, nullifier: Field, new_commit: Field)
  private: (sk: Field, note: Note, path: MerklePath)
  require:
    merkle_verify(root, commit(note), path)
    nullifier == Poseidon2(sk || note.nonce)
    new_commit == commit(note.value, note.recipient)

// 5. In-code local wall-clock & Big-O benchmarking (+ optional GPU placement hint)
@device(gpu)                                               // optional Phase 3-5 subroutine/protocol GPU hint (no-op in proofs)
fn batch_exp(xs: Elem[*], a: Z_q) -> G[*]:
  [ H(x)^a | x in xs ]

bench "Caesar & PSI-CA":
  time(enc3(Alpha26("HELLO")), iters = 10_000)             // local device ns/op, p50/p95, MB/s
  time(batch_exp(big_set, a), device = gpu)                // GPU-accelerated timing (auto-falls back to CPU)
  bigo(PSI_CA, vary = (delta: 1..32, n: 16..256))          // static + empirical O(delta * n)
  plot(xs = [16, 32, 64, 128], ys = sweep_times)           // Braille terminal + PGFPlots/SVG export

// 6. Inline unit & property tests (w/ automatic shrinking) + executable distributions
test "AES-128 NIST FIPS 197":
  vecs = io.read_json("vectors/fips197.json")              // sandboxed I/O (allowed in test/roast, forbidden in proofs)
  for v in vecs: assert(AES128.encrypt(pt = Hex(v.pt), key = Hex(v.k)) == Hex(v.ct))

property "Shamir reconstructs any t shares" (trials = 5_000):
  s <-$ F_p; shares = Shamir.split(s, t = 3, n = 5)
  assert(Shamir.reconstruct(choose(shares, 3)) == s)
```

---

## 6. Canonical Paper-Scale Flagship Example: Full Malicious Reactive `PSI-CA` (100% Keyboard ASCII)

This complete example reconciles `docs/reference/case-study-psi-ca.md`, Module 02, Module 03, and Module 04 in clean v2 keyboard-first ASCII—demonstrating a reactive multi-round protocol, exact & random `scenario` inputs with manual/looped stepping, modular `lemma`s, `game ... with:` diffs, multi-case `proof` (`honest`, `corrupt(L)`, `corrupt(S)`), and concrete `refine` bit-security:

```oven
level L3
import std.pk.ElGamal, std.zk.SigmaBullets, std.oracle.ROM
import std.assump.{DDH, DLOG}

module PSI_CA_Suite(secparam lambda = 128, delta, m_max):
  algebra G : PrimeOrderGroup(lambda)
  type Elem = Bits(256)

  // 1. Reactive Multi-Round Stateful Ideal Functionality (PSI-CA)
  functionality F_PSI_CA:
    parties: S, L
    state:   gamma = empty_set, round_idx = 0
    leakage: round_sizes: (Nat, Nat)

    on input(S, InitSet(Y)):
      gamma = Y
      leak(round_sizes = (|Y|, 0))

    on input(L, RoundUpdate(X_r)) when round_idx < delta:
      round_idx = round_idx + 1
      card_r = |X_r inter gamma|
      leak(round_sizes = (|gamma|, |X_r|))
      deliver(L, RoundCard(round_idx, card_r))

  // 2. Concrete Multi-Round Protocol (Loop-Driven Rounds + Inline Arrows)
  @latex(fig = "fig:psi-ca", style = "cryptocode")
  protocol PSI_CA(ZKP: SigmaBullets)
    realizes F_PSI_CA
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT)
    oracles  H: ROM("psi_ca/w")
  :
    enc = ElGamal.ThresholdExp(G, 2-of-2)
    state: last_round = 0, acc = enc.zero()

    round r in 1..=delta:
      L: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
         pi_L       <-$ ZKP.prove("psi_ca/l", (r, C_r), wit)
      L -> S: (r, C_r, pi_L)

      S: verify r == last_round + 1                      else abort("replay")
         verify ZKP.verify("psi_ca/l", (r, C_r), pi_L)   else abort("bad_zkp_l")
         w = H(r, C_r)
         acc = enc.hom_add(acc, enc.rerand_mul(pk, C_r, w))
         last_round = r
         (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, acc)
      S -> L: (r, d_r, pi_S)

      L: verify ZKP.verify("psi_ca/s", (r, d_r), pi_S)   else abort("bad_zkp_s")
         output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, m_max))

  // 3. Executable Scenario (Mix Exact `=`, Random `<-$`, Manual & Looped Rounds)
  scenario "psi_ca_replay_check" for PSI_CA(ZKP = SigmaBullets.Default) [seed = 0xC0FFEE]:
    inputs:
      S.InitSet             = { 0x01, 0x02, 0x03 }               // exact set
      L.RoundUpdate[1]     <-$ uniform(Set(Elem, 8))             // seeded random
      L.RoundUpdate[2..=4] <-$ uniform(Set(Elem, 8))             // constrained random
                               where |L.RoundUpdate inter S.InitSet| == 2
      L.coins("zkp_nonce", round = 2) = 0x0000_0001              // pinned coin tape
    parties: L malicious(replay_r2), S semi-honest
    attack replay_r2:
      on msg(from = L, round = 2) as cap:
        forward cap
        inject cap into (to = S, round = 3)
    step round 1
    for r in 2..=4: step round r
    expect: no_nonce_reuse, abort_on_replay(S, round = 3)

  // 4. Reusable Lemmas + Full Multi-Case Malicious Security Theorem
  lemma ro_collision_bound(q_H)
    bound: Pr[RO_Collision(H, q_H + delta)] <= (q_H + delta)^2 / 2^(lambda + 1)
  proof:
    by stat_tvd (birthday_bound)

  lemma single_round_ddh_rerand
    assuming DDH(G)
    claim:   Real_Rerand(enc) ~= Ideal_DummyCt(enc)
    bound:   Adv(DDH(G))
  proof:
    Real_Rerand
      ~> H_blind       by egg (group_exp_comm, bijective_reparam)
      ~> Ideal_DummyCt by reduce DDH(G) using Red_ElGamalRerand

  theorem psi_ca_malicious_security
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT) in ROM(H)
    claim:   PSI_CA realizes F_PSI_CA
    bound:   delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda
  proof:
    // Gate 5: Non-Vacuity / Completeness
    case honest(S, L):
      by egg (elgamal_hom_correct, zkp_complete)

    // Case 1: Malicious Receiver L
    case corrupt(L) using Sim_L:
      game H1 = Real(PSI_CA) with:
        replace H by LazyRO(H)
      game H2 = H1 with:
        on recv(l2s, (r, C_r, pi_L)):
          X_hat = ZKP.extract(pi_L)
          if not valid_witness(C_r, X_hat): bad_extract = true
      game H3 = H2 with:
        on query H(r, C_r):
          if (r, C_r) in ro_tab: bad_coll = true

      Real(PSI_CA)
        ~> H1            by egg (rw_ro_lazy_eager)
        ~> H2            by reduce ZKP.KnowledgeSoundness using Extract_L  | loss: Adv(DLOG(G))
        ~> H3            by bad_event(bad_coll) using ro_collision_bound   | loss: (q_H + delta)^2 / 2^(lambda + 1)
        ~> Ideal(Sim_L)  by hybrid r in 1..=delta using single_round_ddh_rerand | loss: delta * Adv(DDH(G))

    // Case 2: Malicious Sender S
    case corrupt(S) using Sim_S:
      game G1 = Real(PSI_CA) with:
        replace L.prove by ZKP.sim_prove
      game G2 = G1 with:
        replace L.encrypt_batch(X_r) by [ enc.encrypt(pk, 0) | _ in 1..=|X_r| ]

      Real(PSI_CA)
        ~> G1            by hybrid r in 1..=delta using ZKP.HVZK               | loss: 0
        ~> G2            by hybrid r in 1..=delta using single_round_ddh_rerand | loss: delta * Adv(DDH(G))
        ~> Ideal(Sim_S)  by reduce ZKP.KnowledgeSoundness using Extract_S      | loss: Adv(DLOG(G))

    check_bound max(case corrupt(L), case corrupt(S)) <= claimed_bound

  refine psi_ca_malicious_security:
    profile: delta = 1024, m_max = 64, q_H = 2^40, metric = br-fixed
    target:  classical 128 bits
    params:  G = Curve.P384
    estimators:
      DDH(G)  = PollardRho
      DLOG(G) = PollardRho
```

---

## 7. Canonical Diagnostic Code Registry (`E_*` / `W_*`)

All compiler, adequacy, prover, cryptanalysis, complexity, and Lean kernel diagnostics share **one stable code registry** enforced by `proofoven-cli` (`miette`/`ariadne` + `--format json|sarif`) and Module 08's 14 mandatory soundness mutation operators (`MUT-*`).

### 7.1 Structured Diagnostic Envelope (Rust / JSON / SARIF)

```rust
pub struct DiagnosticEnvelope {
    pub code: &'static str,              // e.g., "E_ADEQ_WEAK_PRIMITIVE"
    pub severity: Severity,              // Error | Warning | Note
    pub verdict_impact: OvenVerdict,     // Raw | Underbaked | BurntWeak | Burnt | ParBaked
    pub primary_span: SourceSpan,
    pub secondary_spans: Vec<(SourceSpan, String)>,
    pub message: String,                 // Crypto-native summary
    pub failing_hop: Option<HopRef>,     // e.g., Some(H1 ~> H2)
    pub burn_cause: Option<BurnCause>,   // CapabilityGap | SecretEscape | BoundFalsified | AttackWitness | ...
    pub witness_artifact: Option<String>,// Path to re-executed .oventrace.jsonl
    pub repair_recipe: Vec<String>,      // Actionable crypto fix steps
}
```

### 7.2 Complete Diagnostic Code Table

| Code | Stage | Verdict (Exit) | Meaning & Mutation Hook (`MUT-*`) |
| :--- | :--- | :--- | :--- |
| **`E_SYN_UNEXPECTED_TOKEN`** | Lexer / Parser | `✗ RAW` (`1`) | Syntax error in `.oven` / `.pohint` source (with recovery & span hint) |
| **`E_SYN_AMBIGUOUS_XOR`** | Lexer / Parser | `✗ RAW` (`1`) | Deprecated C-style `^` used on `Bits`/`Word` (hint: use `xor`; `^` is exponentiation) |
| **`E_TYPE_MISMATCH`** | Typechecker | `✗ RAW` (`1`) | Incompatible classical, algebraic, bit-width, or group/pairing types |
| **`E_TYPE_SYMNAT_UNSAT`** | Typechecker | `✗ RAW` (`1`) | Dependent-lite `SymNat` dimension/width/modulus constraint unsatisfiable |
| **`E_TYPE_LINEAR_USE_AFTER_MOVE`** | Linear Quantum | `✗ RAW` (`1`) | Linear `Qubit`/`QReg` cloned or used twice (**`MUT-QUBIT-CLONE`**) |
| **`E_TYPE_LINEAR_IMPLICIT_DROP`** | Linear Quantum | `✗ RAW` (`1`) | Linear qubit dropped without `measure` or explicit `discard(q)` |
| **`E_TYPE_SECRET_BRANCH`** | Side-Channel | `✗ RAW` (`1`) | `secret` value used in branch condition or table index inside `constant_time` without `declassify` |
| **`E_TYPE_EFFECT_MISMATCH`** | Effect Checker | `✗ RAW` (`1`) | Undeclared effect (`Prob`, `Quantum`, `Oracle`, `Abort`, `DP`) escapes constrained signature |
| **`E_PROOF_IMPURE_IO`** | Effect / Proof Gate | `✗ RAW` (`1`) | Sandboxed external I/O (`std.io.*`) invoked inside a `protocol`/`fn` target of `oven bake` (only permitted in `roast`/`test`/`bench`/`scenario`) |
| **`E_ADEQ_STATEFUL_COLLAPSE`** | Adequacy Gate 1 | `◔ UNDERBAKED` (`3`) | Single-round stateless game attempted on stateful multi-round `Π`/`F` (**`MUT-ROUND-COLLAPSE`**) |
| **`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`** | Adequacy Gate 2 | `◔ UNDERBAKED` (`3`) | Security experiment uses hand-copied `Π_toy` whose BLAKE3 digest ≠ `H(Π)` (**`MUT-TOY-DRIFT`**) |
| **`E_ADEQ_WEAK_PRIMITIVE`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Primitive lacks required capability (e.g., `Soundness` instead of `KnowledgeSoundness`/`Extract`) (**`MUT-WEAKEN-PRIM`**) |
| **`E_ADEQ_QUANTUM_RO_MISMATCH`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Classical `ROM` claimed under `Quantum`/`QPT` threat model (**`MUT-WEAKEN-PRIM`**) |
| **`E_ADEQ_QROM_CLASSICAL_INSPECT`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Classical `RO.query_list` inspection invoked under `QROM` (**`MUT-QUBIT-CLONE`**) |
| **`E_ADEQ_DOMAIN_SEP_COLLISION`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Identical domain tag on nominally independent RO instances (**`MUT-DOMSEP-COLLIDE`**) |
| **`E_ADEQ_SIM_ISOLATION_VIOLATION`** | Adequacy Gate 4 | `◔ UNDERBAKED` (`3`) | Simulator accesses honest party private input or randomness (**`MUT-SIM-LEAK`**) |
| **`E_ADEQ_UNDECLARED_ASSUMPTION`** | Adequacy Gate 4 | `◔ UNDERBAKED` (`3`) | Transitive assumption or idealized model (`ROM`/`AGM`) missing from `assuming` cone |
| **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`** | Adequacy Gate 4 | `◔ UNDERBAKED` (`3`) | `quantum_status = Broken` assumption (`DDH`/`RSA`) used under PQ threat without hybrid `\|` combiner |
| **`E_ADEQ_VACUOUS_PROTOCOL`** | Adequacy Gate 5 | `◔ UNDERBAKED` (`3`) | Non-vacuity / completeness failure: honest execution aborts unconditionally or never produces valid `F` outputs |
| **`E_PROVER_UNSAT_OBLIGATION`** | Proof Search | `🔥 BURNT` (`5`) | Reduction hop cannot be discharged under declared assumptions (**`MUT-ASSUMP-DROP`**) |
| **`E_PROVER_SECRET_ESCAPE`** | Proof Search | `🔥 BURNT` (`5`) | Secret variable inside assumption pattern $L_A$ leaks into reduction context $\mathcal{R}$ |
| **`E_PROVER_BUDGET_EXHAUSTED`** | Proof Search | `◔ UNDERBAKED` (`3`) | Deterministic E-graph / CEGIS / solver time or node limit reached (`Inconclusive`) |
| **`E_PROOF_SIM_FAIL`** | Prover / Falsifier | `🔥 BURNT` (`5`) | Malicious simulation fails; adversary distinguishes `Real` from `Ideal ∘ Sim` (**`MUT-ZKP-DROP`**) |
| **`E_REDUCTION_FALSIFIED`** | `ReductionFalsifier` | `🔥 BURNT` (`5`) | Finite-domain adversary counterexample strictly violates claimed hop bound (**`MUT-PSICA-QUARTER`**) |
| **`E_PROTO_REPLAY_FOUND`** | `po-proto-falsify` | `🔥 BURNT` (`5`) | Re-executed multi-session replay trace accepted by honest party (**`MUT-REPLAY-GUARD`**) |
| **`E_PROTO_REFLECTION_FOUND`** | `po-proto-falsify` | `🔥 BURNT` (`5`) | Re-executed cross-session reflection / MITM trace |
| **`E_PROTO_ROS_CONCURRENT_LINEAR`** | `po-proto-falsify` | `🔥 BURNT` (`5`) | Concurrent multi-session linear challenge vulnerability (ROS / Wagner $k$-sum forgery in blind/threshold sigs) |
| **`E_ZK_UNDERCONSTRAINED`** | `po-proto-falsify` | `🔥 BURNT` (`5`) | `Picus`-style `cvc5` `QF_FF` witness-collision counterexample: distinct valid witnesses break circuit determinism |
| **`E_FS_WEAK_TRANSCRIPT`** | `po-proto-falsify` | `🔥 BURNT` (`5`) | Frozen Heart: public statement/CRS/commitment omitted from Fiat–Shamir hash (**`MUT-FS-OMIT`**) |
| **`E_NONCE_REUSE`** | `po-proto-falsify` | `🔥 BURNT` (`5`) | Nonce/IV reused across distinct invocations (**`MUT-NONCE-REUSE`**) |
| **`E_CA_ATTACK_VERIFIED`** | `proofoven-cryptanalysis` | `🔥 BURNT` (`5`) | Re-executed concrete break (Håstad, Coppersmith, Wiener, HNP, differential/linear trail, IND-CPAᴰ) |
| **`E_COMPLEX_BELOW_TARGET`** | Complexity Engine | `⚠ BURNT (WEAK)` (`4`) | Valid proof, but concrete classical or quantum $\lambda_{\text{prov}} < \lambda_{\text{target}}$ |
| **`E_COMPLEX_TIGHTNESS_COLLAPSE`** | Complexity Engine | `⚠ BURNT (WEAK)` (`4`) | Direct assumption meets target, but non-tight hop loss ($q_H$, $\delta$, $\sqrt{\cdot}$) drops $\lambda_{\text{prov}}$ below target |
| **`E_LEAN_UNKNOWN_ASSUMP`** | Lean 4 Kernel | `🔥 BURNT` (`5`) | Emitted Lean certificate references an undeclared hypothesis (**`MUT-ASSUMP-DROP`**) |
| **`E_LEAN_BOUND_MISMATCH`** | Lean 4 Kernel | `🔥 BURNT` (`5`) | Lean kernel rejects claimed concrete bound algebra / dropped term (**`MUT-PSICA-QUARTER`**) |
| **`E_LEAN_COST_MISMATCH`** | Lean 4 Kernel | `🔥 BURNT` (`5`) | Exported `ResourceGrade` undercounts `tick`s or oracle queries (**`MUT-COST-UNDERCOUNT`**) |
| **`E_LEAN_TERMINATION_UNPROVED`** | Lean 4 Kernel | `◔ UNDERBAKED` (`3`) | Unbounded `while`/`loop`/recursion at L3 lacks `decreases`, fuel bound, or `Pr[terminates] = 1` proof |
| **`E_LEAN_LRAT_INVALID`** | Lean 4 LRAT | `🔥 BURNT` (`5`) | Corrupt SAT LRAT proof rejected by Lean kernel (`Std.Tactic.BVDecide.LRAT`) (**`MUT-LRAT-CORRUPT`**) |
| **`E_LEAN_AXIOM_AUDIT_FAIL`** | `AxiomAudit` | `🔥 BURNT` (`5`) | Forbidden `sorryAx` or unwhitelisted axiom found by `#print axioms` |
| **`E_L3_ADMIT_FORBIDDEN`** | Rigor Gate | `◔ UNDERBAKED` (`3`) | `admit` or `sketch` encountered under `--level L3` / `--strict` |
| **`W_DRAFT_SKETCH`** | Rigor Gate | *(Warning)* | L0 `sketch` present; LaTeX output tagged `\PODraft` |
| **`W_ADMIT_HOP`** | Rigor Gate | `◐ PAR-BAKED` (`0`/`2`) | L2 `admit` open; proof outline structurally valid but not L3-certified |
| **`W_MISSING_ZKP_VFY`** | Static / Falsifier | *(Warning/Error)* | Untrusted proof/group element reaches state update without dominating `verify` (**`MUT-ZKP-DROP`**) |
| **`W_KEY_OR_AUTH_BROKEN`** | Cryptanalysis | *(Paired w/ Error)* | Downstream concrete key/authentication recovery confirmed (**`MUT-NONCE-REUSE`**) |
| **`W_UNUSED_ASSUMPTION`** | Assumption Cone | *(Warning)* | Declared assumption never consumed by any reduction hop |
| **`W_EVOLVING_ASSUMPTION`** | Assumption Cone | *(Warning)* | Theorem depends on an `Evolving` or `Heuristic` assumption status |
| **`W_BROKEN_PRIMITIVE`** | `PrimitiveMeta` Guardrail | *(Warning / `🔥 BURNT` in bake)* | Educational or cryptanalytically broken primitive (`std.classical.*`, `std.legacy.{md5,sha1,des,rc4,textbook_rsa,ecb_mode}`) used without `@allow(legacy_primitive)` |
| **`W_LEGACY_PRIMITIVE`** | `PrimitiveMeta` Guardrail | *(Warning / `⚠ BURNT (WEAK)` in bake)* | Deprecated/legacy primitive (`std.legacy.3des`, legacy modes) used without `@allow(legacy_primitive)` |
| **`W_BIGO_MISMATCH`** | Big-$O$ Analyzer | *(Warning)* | Declared `@ Cost { time: O(...) }` disagrees with static recurrence inference or empirical `oven bigo --empirical` scaling |
| **`W_GPU_FALLBACK_CPU`** | Execution (`proofoven-eval`) | *(Warning)* | Explicit `@device(gpu)` or `--device gpu` requested on unavailable hardware or non-offloadable sequential/stateful code; fell back cleanly to CPU `rayon` + `pulp` |

---

## 8. Open-World Extensibility Roadmap (Tier B & Tier C — Strictly Phased Against Scope Creep)

To keep V0.1–V1.0 (Phases 0–2) razor-focused on the daily-driver core loop while preserving a clean, non-breaking path to every cryptographic frontier, advanced domain extensions are strictly gated to **Phases 4–5** (see [`../ROADMAP.md`](../ROADMAP.md)):

### Tier B — Phase 4–5 Protocol & Physical-Security Extensions
- **Global UC (GUC) Shared Setups:** `global functionality G` (`NonProgrammable` | `RestrictedProg(sid)`) + `GUC_Realizes(Π, F, G, sim)` exporting `G`'s environment port outside `Sim`.
- **Stake-Weighted BFT Consensus & Partial Synchrony:** `CorruptionConstraint::Weighted { weight_fn, max_ratio, dynamic_epoch }`, `PartiallySynchronous { gst, delta }` lifted into `ProtoIR` with `OnTimeout`/`SetTimer`, plus `Safety`, `Liveness`, and `AccountableSafety` trace claims.
- **Hardware Physical Security:** `FreshRand` & flip-flop `RegBarrier { stage }` in `BitWordIR` (glitches/transitions), active `Fault<Model, Budget>` (DFA/SIFA), and adaptive `Leak<Model, Budget>` + `active_mem(vars)` Only-Computation-Leaks (OCL) scoping.
- **Unknown-Order & Non-Commutative Algebras:** Generalizing `CyclicGroup` → `Group { order: Known | Unknown, abelian, canonical_rep }` (Class Groups $\mathrm{Cl}(\Delta)$), `NonCommAlgebra`/`Order`/`Ideal` + `correspondence` (SQIsign/Deuring), and `Canonicalize`/`Equiv`.
- **Quantum-Accessible Classical Oracles (`qIND-CPA` / `BZ`):** `QLiftOracle { callee, mode }` + `ProofOven.Quantum.QInterface` with linear quantum register ports.
- **Rational Crypto, ASA Firewalls & Anonymous Mixnets:** `CorruptionBehavior::Rational { utility_fn }` + `ExpectedPayoff`, `CorruptionBehavior::Subverted` + `firewall W wraps Party`, `ChannelKind::Anonymous`/`MixNetwork` + `SendTo { delay_dist }` + discrete `Poisson`/`Geometric` cover traffic, `MinEntropy` DRBG sources, and `LinearToken` PUF handles.

### Tier C — Phase 5+ Frontier / Meta-Theoretic Extensions
- **Preprocessing / Non-Uniform Adversaries (`AI-ROM`/`AI-QROM`):** `AdversaryClass::Preprocessing { offline, advice_bits, online }` + `offline` / `online(advice)` games.
- **Non-Black-Box Simulation & Impossibility Proofs:** `IrType::Code(T)` + `Simulator::NonBlackBox(code(adv))` + `BlackBoxSeparation` / relativized oracle claims.
- **CV-QKD & Dynamic/Hybrid Symmetric Ciphers:** Symplectic covariance-matrix `CVReg(m)` in `ProofOven.Quantum`; runtime shifts `RotLDyn`, `DynTableLookup`, and `FieldBitDecomp` for $\mathbb{F}_p$+bit hybrid AO ciphers (Tip5, Reinforced Concrete).
