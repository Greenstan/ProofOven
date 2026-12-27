# ProofOven Module 1 — Canonical `.oven` Grammar, Proof/Scenario DSL & Diagnostic Registry

> **Parent Module:** [`specs/01-language-and-ir/plan.md`](plan.md)  
> **Companion Specs:** [`textbook-and-research-coverage.md`](textbook-and-research-coverage.md) · [`../02-stdlib-primitives-and-assumptions/plan.md`](../02-stdlib-primitives-and-assumptions/plan.md) · [`../04-security-prover-and-complexity/plan.md`](../04-security-prover-and-complexity/plan.md) · [`../06-rust-runtime-and-integrations/cli-plan.md`](../06-rust-runtime-and-integrations/cli-plan.md) · [`../08-verification-and-test-suite/plan.md`](../08-verification-and-test-suite/plan.md)  
> **Canonical File Extensions:** `.oven` (source modules), `.scenario.oven` (optional standalone scenario files), `.pohint` (optional Tier-2 untrusted proof hints), `.oven.layout.json` (GUI sidecar layout), `.oventrace.{jsonl,arrow,parquet}` & `.ovenblobs` (execution traces).

---

## 1. Design Goals for Full Cryptographic Expressibility

This specification closes the gap between Module 01's high-level language sketch and an implementable **lossless CST parser (`proofoven-syntax`)**, **progressive L0–L3 elaborator (`proofoven-ir`)**, **proof/scenario DSL**, and **machine-checkable Diagnostic Code Registry** shared with `oven bake` and Module 08's mutation suite.

Every grammar rule is designed around six hard requirements:
1. **Elegance, Minimality & Abstract Crypto-First Ergonomics:** `.oven` should read like clean, publication-grade mathematics—never low-level Rust/systems boilerplate. Bindings (`r <-$ Z_p^*`, `y = g^r`) require no `let`/`let mut`/`let lin`/`;`; effects and cost grades are **inferred automatically** (annotated only when constraining or asserting a bound); quantum linearity is inferred from `Qubit`/`QReg` types; dot notation (`ElGamal.ThresholdExp`, `ZKP.verify`) and bidirectional literal inference replace `::<>` turbofish and casts; comprehensions (`{H(x)^alpha | x in X}`) replace manual index loops; inline party arrows (`L -> S: ...`) replace verbose channel plumbing; and one-line `threat` headers replace boilerplate structs. Braces `{}` and semicolons `;` remain optional for single-line/braced blocks, desugaring 1-to-1 into the exact same canonical `TypedIR`.
2. **Unambiguous, Context-Free Parsing (`LL(k)` + Pratt Expressions):** Every construct parses deterministically into a lossless `rowan` CST with zero type-directed parse hacks and full comment/whitespace preservation (guaranteeing `.oven` ↔ CST ↔ Visual Composer ↔ LaTeX lossless round-tripping).
3. **Keyboard-First ASCII Canonical Source + LSP Visual Math Prettification:** **Plain keyboard ASCII is ALWAYS the canonical on-disk syntax** (`xor`, `<-$`, `->`, `<<<`, `>>>`, `inter`, `union`, `in`, `after`/`@>`, `||`, `tensor`, `<=`, `>=`, `!=`, `forall`, `exists`, `lambda`, `delta`, `Z_p`, `F_q`). Obscure non-keyboard symbols like `⊕` (`U+2295`) are **never required** to type. Optional Unicode math aliases remain accepted, `oven fmt --style ascii|unicode` converts losslessly, `oven lsp` supports **non-destructive visual math prettification** (rendering `xor` as `⊕`, `<-$` as `←$`, `->` as `→`, `lambda` as `λ` on screen while keeping files on disk 100% plain ASCII), and `oven latex` always emits textbook LaTeX (`\oplus`, `\sample`, `\lll`, `\lambda`, `\mathbb{Z}_p`).
4. **Zero Escape Hatches Across All Crypto Frontiers:** Symmetric bit-level ciphers & masking, finite fields & pairings, PQC module lattices & Rényi smudging, linear quantum registers & QROM, ZKP/SNARK/IOP/folding, reactive multi-round UC/MPC/PSI, adaptive erasures & mobile healing, hybrid classical+PQ combiners (`A | B`), sequential-depth VDFs/TLPs, reified circuits for iO/FE/WE, FHE noise tracking, and graded differential privacy (`DP<ε, δ>`) all share one cohesive syntax.
5. **First-Class Progressive Formalization (L0 → L3):** The same `.oven` file evolves cleanly from an L0 whiteboard sketch (`sketch_op`, `negl(λ)`) → L1 runnable & falsifiable spec (`scenario` with exact or random `inputs`) → L2 proof outline (`hybrid_chain`, `admit_hop`) → L3 Lean-certified concrete theorem (`refine`).
6. **Single Canonical Diagnostic Contract:** Every compile, adequacy, reduction, cryptanalysis, complexity, and Lean kernel failure carries a stable code (`E_*` / `W_*`), deterministic `OvenVerdict` mapping, and structured repair payload.

---

## 2. Lexical Grammar & Unambiguous Operator Precedence

### 2.1 Tokens & Keywords

**Hard Keywords (Reserved):**
`module`, `use`, `as`, `secparam`, `const`, `type`, `struct`, `enum`, `algebra`, `table`, `synthesize`, `scheme`, `impl`, `for`, `while`, `oracle`, `oracle_model`, `assumption`, `functionality`, `protocol`, `realizes`, `requires`, `uses`, `game`, `simulator`, `scenario`, `detector`, `attack_model`, `theorem`, `proof`, `refine`, `fn`, `let`, `mut`, `lin`, `in`, `if`, `else`, `match`, `return`, `verify`, `assert`, `abort`, `declassify`, `send`, `recv`, `output`, `leak`, `delay_deliver`, `apply`, `to`, `ctrl`, `adjoint`, `measure`, `discard`, `erase`, `corrupt`, `sketch_op`, `admit_hop`, `where`, `forall`, `exists`, `assuming`, `true`, `false`, `xor`, `tensor`.

**Contextual Keywords** *(only special in their specific declaration heads, freely usable as variable names like `round`, `state`, `key`, `msg`, `nonce`, `party`, `proof` elsewhere)*:
`parties`, `party`, `cohort`, `state`, `leakage`, `channels`, `phase`, `round`, `on`, `input`, `inputs`, `heal`, `interactive`, `session_state`, `step`, `corruption_model`, `component`, `experiment`, `advantage`, `implies`, `family`, `class`, `model`, `idealized`, `falsifiable`, `status`, `quantum_status`, `hybrid_chain`, `hop`, `by`, `attack`, `monitor`, `invariants`, `network`, `seed`, `protocol`, `secret`, `public`, `bot`.

### 2.2 Literals & Crypto-Specific Tokens

| Literal Class | Examples | Typed Interpretation |
| :--- | :--- | :--- |
| **Unsized Int / SymNat** | `0`, `256`, `3329`, `1_000_000` | `Nat` / `SymNat` / coerced to `Zq<q>` or `Word<w>` |
| **Sized Bitvector** | `0x1b:8`, `0b10110:5`, `0x6a09e667:32`, `0^λ` | `Bits<n>` (exact compile-time width) |
| **Real / Rational / Prob** | `0.25`, `1/4`, `3.2`, `2^-128` | `Real` / exact `Rat` (critical for `ReductionFalsifier` & TVD bounds) |
| **Polynomial Literal** | `poly(X^256 + 1)`, `poly(X^8 + X^4 + X^3 + X + 1)` | Formal polynomial modulus for `PolyRing` / `GF2` |
| **Domain Tag / String** | `"ipsica/w"`, `tag("H1")` | `Domain<"ipsica/w">` / `Str` |
| **Attributes & Doc Comments** | `#[level(L2)]`, `#[latex(fig_label = "fig:4")]`, `@constant_time`, `/// doc` | Preserved in CST (`@attr` and `#[attr]` are equivalent; `#[...]` preferred for structured key-value args) |

### 2.3 Resolving the Classic Crypto `^` Ambiguity (Precedence Table)

In cryptographic notation, `g^a` (exponentiation, binds tighter than `*`) and `a ^ b` (C-style XOR, binds looser than `+`) conflict if mapped to the same token. ProofOven resolves this cleanly at the lexical level so the parser is **100% context-free**:

- **`^` is ALWAYS Exponentiation** (right-associative, highest binary precedence): `g^a`, `2^lambda`, `X^256 + 1`, `a * g^x` parses unambiguously as `a * (g^x)`.
- **`xor` (canonical ASCII) / `^^` / optional `⊕` is ALWAYS Bitwise XOR / Direct Sum** (bitwise precedence): `a xor b` (visually rendered as `a ⊕ b` by `oven lsp` when prettification is enabled, and exported as `\oplus` by `oven latex`).
- **`||` / optional `‖` is Concatenation (`Bits`) or Parallel Composition (`Package`)**, cleanly separated from logical OR (`or` / optional `∨` in expressions, `|` in assumption disjunction `assuming DDH | MLWE`).

| Prec | Canonical ASCII (Optional Unicode / LSP Display) | Assoc | Meaning |
| :---: | :--- | :---: | :--- |
| **14** | `f(x)`, `a[i]`, `a[lo..hi]`, `a[i : w]`, `a.field`, `T.item`, `adjoint(U)` (`U†`) | Left | Call, index, bit-slice, projection, path, unitary dagger |
| **13** | `-x`, `~x`, `!x`, `adjoint(U)` | Prefix | Negation, bitwise NOT, logical NOT, unitary adjoint |
| **12** | `^` | Right | Exponentiation (`g^a`, `x^-1`, `2^lambda`, `X^n`) |
| **11** | `tensor` (`⊗`), `after` / `@>` (`∘`) | Left | Quantum/vector tensor product; package sequential composition |
| **10** | `*`, `/`, `%`, `clmul` | Left | Multiplication, division, modulo, carry-less mul |
| **9** | `+`, `-` | Left | Addition, subtraction (field, ring, modular word, `SymNat`) |
| **8** | `<<<` (`⋘`), `>>>` (`⋙`), `<<`, `>>` | Left | Cyclic rotate left/right, logical shift left/right |
| **7** | `\|\|` (`‖`), `inter` (`∩`), `union` (`∪`) | Left | Bitvector concat; package parallel comp; set ops |
| **6** | `&` | Left | Bitwise AND |
| **5** | `xor` / `^^` (`⊕`) | Left | Bitwise XOR / direct sum |
| **4** | `\|` | Left | Bitwise OR (in bit expressions) / Assumption disjunction (`assuming DDH \| MLWE`) |
| **3** | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` (`∈`), `~=` (`≈`) | None | Comparisons, set membership, indistinguishability relation |
| **2** | `and` / `&&` (`∧`) | Left | Logical AND |
| **1** | `or` (`∨`) | Left | Logical OR (distinct from `\|\|` concat!) |
| **0** | `=>` (`⇒`), `<=>` (`⇔`) | Right | Logical implication / equivalence (in specs & theorems) |

*(Inner product uses explicit brackets `⟨a, b⟩` or `inner(a, b)` so `<` and `>` never clash with comparisons or generic type arguments `<T>`.)*

---

## 3. Complete Surface Grammar (Canonical EBNF)

```ebnf
(* ====================================================================== *)
(* 1. TOP-LEVEL FILE & MODULE STRUCTURE                                   *)
(* ====================================================================== *)
SourceFile      ::= FileAttr* (ModuleDecl | TopDecl*) EOF
FileAttr        ::= '#![' AttrBody ']'
Attr            ::= '#[' AttrBody ']' | '@' Ident ('(' ArgList? ')')?

ModuleDecl      ::= Attr* 'module' Ident GenericParams? '{' TopDecl* '}'
TopDecl         ::= ImportDecl | SecParamDecl | ConstDecl | TypeDecl
                  | StructDecl | EnumDecl | AlgebraDecl | TableDecl
                  | SchemeDecl | ImplDecl | OracleDecl | OracleModelDecl
                  | AssumptionDecl | FunctionalityDecl | ProtocolDecl
                  | GameDecl | SimulatorDecl | ScenarioDecl
                  | DetectorDecl | AttackModelDecl
                  | FnDecl | SketchOpDecl | TheoremDecl

ImportDecl      ::= 'use' Path ('::' '{' ImportItem (',' ImportItem)* '}' | 'as' Ident)? ';'
SecParamDecl    ::= 'secparam' Ident ('=' SymNatExpr)? ';'
ConstDecl       ::= 'const' Ident ':' Type '=' Expr ';'
TypeDecl        ::= 'type' Ident GenericParams? ('=' Type)? ';'  (* opaque if '=' omitted in L0 *)

GenericParams   ::= '<' GenericParam (',' GenericParam)* '>'
GenericParam    ::= 'secparam' Ident ('=' SymNatExpr)?
                  | 'const' Ident ':' Type ('=' Expr)?
                  | Ident ':' KindOrBound ('=' TypeOrExpr)?
KindOrBound     ::= 'Nat' | 'Type' | 'QType' | 'Alg' | 'Eff' | 'Role'
                  | Path GenericArgs? ('+' Path GenericArgs?)*   (* trait/capability bounds *)

(* ====================================================================== *)
(* 2. LAYER 1 & 2 DECLARATIONS (S-BOXES, ALGEBRAS, SCHEMES, FUNCTIONS)    *)
(* ====================================================================== *)
TableDecl       ::= Attr* 'table' Ident ':' 'SBox' '<' SymNatExpr ',' SymNatExpr '>'
                    '=' (ArrayLit | 'synthesize' '(' Ident ':' Type ')' Block) ';'

AlgebraDecl     ::= Attr* 'algebra' Ident GenericParams? (':' TraitBounds)?
                    ('=' Type | '{' AlgebraMember* '}') ';'?
AlgebraMember   ::= 'type' Ident ('=' Type)? ';'
                  | 'const' Ident ':' Type ';'
                  | 'op' Ident '(' ParamList? ')' '->' Type ';'
                  | 'axiom' Ident ':' PropExpr ';'

SchemeDecl      ::= Attr* 'scheme' Ident GenericParams? (':' TraitBounds)? '{' SchemeMember* '}'
SchemeMember    ::= 'type' Ident (':' TraitBounds)? ';'
                  | 'capability' Ident (':' PropExpr)? ';'        (* e.g., KnowledgeSoundness *)
                  | FnSig ';'
                  | GameDecl
ImplDecl        ::= Attr* 'impl' GenericParams? Path GenericArgs? 'for' Type WhereClause?
                    '{' (TypeDecl | FnDecl)* '}'

FnDecl          ::= Attr* FnSig Block
FnSig           ::= 'fn' Ident GenericParams? '(' ParamList? ')'
                    ('->' Type)? ('!' EffectRow)? ('@' CostExpr)? WhereClause?
SketchOpDecl    ::= Attr* 'sketch_op' Ident GenericParams? '(' ParamList? ')'
                    ('->' Type)? ('!' EffectRow)? ('@' CostExpr)? ';'   (* L0 whiteboard op *)

(* ====================================================================== *)
(* 3. ORACLES & FIRST-CLASS HARDNESS ASSUMPTIONS                          *)
(* ====================================================================== *)
OracleDecl      ::= Attr* 'oracle' Ident GenericParams? ':' OracleModeSpec
                    ('{' OracleMember* '}' | ';')
OracleModelDecl ::= Attr* 'oracle_model' Ident '{' OracleMember* '}'

AssumptionDecl  ::= Attr* 'assumption' Ident GenericParams? '{' AssumpMember* '}'
AssumpMember    ::= ('family' | 'class' | 'model' | 'idealized' | 'falsifiable' | 'status') ':' Ident ';'?
                  | 'quantum_status' ':' Ident ('(' ArgList ')')? ';'?
                  | 'experiment' Ident '(' ParamList? ')' Block
                  | 'advantage' Ident '(' ParamList? ')' '->' Type Block
                  | 'implies' ':' '[' ImpliesEdge (',' ImpliesEdge)* ']' ';'?
                  | 'textbook' ':' '{' KeyValList '}' ';'?
ImpliesEdge     ::= Path GenericArgs? ('(' KeyValList ')')?

AssumpClause    ::= 'uses' 'assumption' AssumpConj
AssumpConj      ::= AssumpDisj (',' AssumpDisj)*                  (* A, B  = requires both *)
AssumpDisj      ::= AssumpAtom ('|' AssumpAtom)*                  (* A | B = hybrid combiner *)
AssumpAtom      ::= Path GenericArgs?

(* ====================================================================== *)
(* 4. LAYER 3: FUNCTIONALITIES, PROTOCOLS, GAMES, SIMULATORS, SCENARIOS   *)
(* ====================================================================== *)
FunctionalityDecl ::= Attr* 'functionality' Ident GenericParams? '{' FuncMember* '}'
FuncMember      ::= 'parties' '{' RoleDecl (',' RoleDecl)* ','? '}' ';'?
                  | 'state' '{' FieldDecl* '}' ';'?
                  | 'leakage' '{' FieldDecl* '}' ';'?
                  | HandlerDecl | FnDecl

ProtocolDecl    ::= Attr* 'protocol' Ident GenericParams?
                    ('realizes' Path GenericArgs?)?
                    ('requires' CapabilityList)?
                    AssumpClause?
                    WhereClause?
                    '{' ProtoMember* '}'
ProtoMember     ::= 'corruption_model' '{' KeyValList '}' ';'?
                  | 'uses' Ident ':' Type ';'                     (* subcomponents / oracles *)
                  | 'component' Ident '=' Expr ';'                (* circuit-builder block *)
                  | 'channels' '{' ChannelDecl* '}' ';'?
                  | 'party' Ident ('(' ParamList? ')')? '{' PartyMember* '}'
                  | 'phase' StringLit '{' PhaseItem* '}'
                  | 'for' Ident 'in' RangeExpr '{' PhaseItem* '}'
                  | OracleHandlerDecl | FnDecl
PartyMember     ::= 'state' '{' FieldDecl* '}' ';'?
                  | 'round' IntLit ('!' EffectRow)? ('@' CostExpr)? Block
                  | HandlerDecl | FnDecl
HandlerDecl     ::= 'on' Trigger ('when' Expr)? ('!' EffectRow)? ('@' CostExpr)? Block
Trigger         ::= 'input' '(' Ident (',' Pattern)? ')'
                  | 'recv' '(' Ident ',' Pattern ')'
                  | 'round' '(' IntLit ')'
                  | 'corrupt' '(' Ident ')'
                  | 'heal' '(' Ident ')'                          (* mobile adversary / PCS healing *)
                  | 'sim' '(' Pattern ')'

GameDecl        ::= Attr* 'game' Ident GenericParams? '(' ParamList? ')'
                    '->' Type ('!' EffectRow)? ('@' CostExpr)? '{' GameMember* Stmt* '}'
GameMember      ::= 'interactive' 'oracle' Ident '{'
                      ('session_state' '{' FieldDecl* '}' ';'?)?
                      ('step' IntLit '(' ParamList? ')' ('->' Type)? ('!' EffectRow)? Block)+
                    '}'                                           (* concurrent multi-step oracles: Blind Schnorr / FROST *)

SimulatorDecl   ::= Attr* 'simulator' Ident GenericParams?
                    'for' Path GenericArgs? 'realizing' Path GenericArgs?
                    ('{' PartyMember* '}' | 'by' 'synthesize' '(' KeyValList? ')' ';')

ScenarioDecl    ::= Attr* 'scenario' StringLit '{' ScenarioItem* '}'
ScenarioItem    ::= 'protocol' ':' Expr ';'?
                  | 'seed' ':' IntLit ';'?
                  | 'network' ':' '{' KeyValList '}' ';'?
                  | 'inputs' '{' InputBind* '}'                   (* exact `=` OR random `<-$` / `←$` inputs! *)
                  | 'parties' '{' PartyCorruptBind* '}'
                  | 'attack' Ident '{' AttackRule* '}'
                  | 'monitor' 'invariants' '{' InvariantExpr* '}'
InputBind       ::= Ident '.' Ident ('[' (Expr | Ident 'in' RangeExpr) ']')?
                    ('=' Expr | ('<-$' | '←$') Expr ('where' Expr)?) ';'
                  | Ident '.' 'coins' '(' StringLit (',' KeyValList)? ')' '=' Expr ';'  (* optional coin-tape pin *)

(* Open-world user-defined vulnerability detectors & cryptanalytic attack templates *)
DetectorDecl    ::= Attr* 'detector' Ident 'on' ('BitWordIR' | 'AlgLatQIR' | 'ProtoIR')
                    '{' DetectorRule+ '}'
DetectorRule    ::= 'match' Pattern ('where' Expr)? '=>'
                    'emit' Ident '(' StringLit ')' ('with' Expr)? ';'

AttackModelDecl ::= Attr* 'attack_model' Ident 'on' ('BitWordIR' | 'AlgLatQIR' | 'ProtoIR')
                    '{' AttackModelItem+ '}'
AttackModelItem ::= ('target' | 'encode' | 'solve' | 'verify') ':' Expr ';'

(* ====================================================================== *)
(* 5. THEOREMS, PROOF-SCRIPT DSL & ASYMPTOTIC-TO-CONCRETE REFINEMENT      *)
(* ====================================================================== *)
TheoremDecl     ::= Attr* 'theorem' Ident GenericParams?
                    AssumpClause?
                    WhereClause?
                    '{' ClaimExpr '}'
                    ('proof' '{' ProofStmt* '}')?
                    ('refine' '{' RefineItem* '}')?

ClaimExpr       ::= 'UC_Realizes' '(' Expr ',' Expr (',' Expr)? ')' ('with' BoundClause)?
                  | 'Sim_Secure' '(' Expr ',' Expr (',' Expr)? ')' ('with' BoundClause)?
                  | 'Game_Indist' '(' Expr ',' Expr ')' ('with' BoundClause)?
                  | 'Advantage' '(' Expr ')' '<=' BoundExpr
                  | 'Cryptanalytic_Bound' '(' Path ',' Ident ',' Expr ')'
                  | PropExpr
BoundClause     ::= 'bound' '<=' BoundExpr | 'perfect' | 'stat' '<=' BoundExpr

ProofStmt       ::= 'hybrid_chain' '{' HybridDef+ '}'
                  | 'hop' Ident '~>' Ident 'by' HopStrategy ';'
                  | 'define' 'game' Ident '=' Expr ';'
                  | 'define' 'sim' Ident '=' Expr ';'
                  | 'assert_bound' BoundExpr '<=' BoundExpr ';'
HybridDef       ::= Ident '=' Expr ';'

HopStrategy     ::= 'equiv' '(' ('egg' | 'auto') (',' KeyValList)? ')'
                  | 'rewrite' '(' StringLit (',' KeyValList)? ')'
                  | 'bad_event' '(' Ident ',' 'bound' '=' BoundExpr ')'
                  | 'stat_tvd' '(' 'bound' '=' BoundExpr ')'
                  | 'renyi' '(' 'alpha' '=' Expr ',' 'bound' '=' BoundExpr ')'
                  | 'reduce' '(' Path GenericArgs? (',' 'wrapper' '=' Expr)? ')'
                  | 'hybrid_lift' '(' Ident 'in' RangeExpr ',' 'by' '=' HopStrategy ')'
                  | 'qrom_o2h' '(' 'mode' '=' Ident ',' 'queries' '=' Expr ')'
                  | 'forking' '(' 'oracle' '=' Ident ',' 'queries' '=' Expr ')'
                  | 'tree_forking' '(' 'arities' '=' '[' Expr (',' Expr)* ']' ',' 'oracle' '=' Ident ')'  (* AFK21 IPA/FRI *)
                  | 'induct' '(' 'measure' '=' Expr ',' 'base' '=' HopStrategy ',' 'step' '=' HopStrategy ')' (* IVC/Nova *)
                  | 'quantum_rewind' '(' 'mode' '=' Ident (',' KeyValList)? ')'  (* Watrous / Unruh *)
                  | 'sim_synth' '(' 'template' '=' Ident (',' KeyValList)? ')'
                  | 'admit_hop' '(' 'reason' '=' StringLit (',' 'claimed_bound' '=' BoundExpr)? ')'
                  | 'lean_escape' '(' StringLit ')'

RefineItem      ::= 'params' '{' KeyValList '}' ';'?
                  | 'profile' '{' KeyValList '}' ';'?             (* δ, q_H, q_S, U, MAXDEPTH *)
                  | 'target' ':' ('classical' | 'quantum' | 'both') IntLit 'bits' ';'?
                  | 'estimator' Path '=' Ident ('(' KeyValList ')')? ';'?
                  | 'concrete_bound' '<=' BoundExpr ';'?

(* ====================================================================== *)
(* 6. STATEMENTS, EFFECTS, COST GRADES & TYPES                            *)
(* ====================================================================== *)
Stmt            ::= 'let' ('mut' | 'lin')? Pattern (':' Type)? '=' Expr ';'
                  | Pattern ('<-$' | '←$') Expr ';'
                  | Pattern '<-' 'measure' Expr ('in' Expr)? ';'
                  | '(' Pattern ',' Pattern ')' '<-' 'measure_proj' Expr ('in' Expr)? ';'  (* projective: returns residual QReg *)
                  | 'apply' Expr 'to' Expr ';'
                  | 'ctrl' '(' Expr ')' Block
                  | 'adjoint' Block
                  | 'discard' '(' Expr ')' ';'
                  | 'erase' '(' Ident (',' Ident)* ')' ';'        (* forward-secret erasure *)
                  | 'verify' Expr ('else' 'abort' ('(' StringLit ')')?)? ';'
                  | 'assert' Expr ('else' 'abort' ('(' StringLit ')')?)? ';'
                  | 'declassify' '(' Expr ')' 'by' PropExpr ';'   (* proof-obligated CT rejection sampling *)
                  | 'send' Ident ',' Expr ';'
                  | Pattern '<-' 'recv' Ident ';'
                  | 'output' '(' Ident ',' Expr ')' ';'
                  | 'leak' '(' ArgList ')' ';'
                  | 'delay_deliver' '(' Ident ',' Expr ')' ';'
                  | 'for' Ident 'in' RangeExpr Block
                  | 'while' Expr ('@' 'expected_iters' '(' Expr ')')? Block   (* streaming / cycle-walking / rejection *)
                  | 'if' Expr Block ('else' (IfExpr | Block))?
                  | 'match' Expr '{' MatchArm* '}'
                  | 'return' Expr? ';'
                  | 'abort' ('(' StringLit ')')? ';'
                  | Expr ';'?

TypeAtom        ::= 'Bits' '<' (SymNatExpr | '*') '>'             (* fixed-width OR dynamic `Bits<*>` *)
                  | 'Word' '<' SymNatExpr '>' | 'Real' | 'Complex' | 'Float' | 'FixedPoint'
                  | 'Share' '<' Type ',' SymNatExpr (',' Ident)? '>'
                  | 'Circuit' '<' Type ',' Type '>' | 'Qubit' | 'QReg' '<' SymNatExpr '>'
                  | Path GenericArgs?

EffectRow       ::= Effect (',' Effect)* ('|' Ident)?
Effect          ::= 'Pure' | 'Prob' | 'QuantumPure' | 'Quantum' | 'Abort'
                  | 'State' '<' Type '>'
                  | 'Oracle' '<' Ident (',' OracleModeSpec)? '>'
                  | 'Net' '<' Ident (',' Ident)* '>'
                  | 'Leak' '<' Type '>'
                  | 'DP' '<' Expr ',' Expr '>'
                  | Path GenericArgs?                             (* open-world custom effect *)

CostExpr        ::= 'Cost' '{' KeyValList '}'                     (* time, seq_depth, par_width, queries, max_concurrency, comm_bits, rounds, space, qubits, t_depth; accepts exact exprs or O(...)/Θ(...)/Ω(...) *)
```

### 3.1 External Tier-2 Hint File Grammar (`.pohint`)

For Tier-2 semi-automatic proofs (Module 04 Section 2.4), researchers can supply untrusted advice in a sidecar `.pohint` file without cluttering the protocol `.oven` file. Every hint is still 100% kernel-verified by Lean 4:

```ebnf
HintFile        ::= 'hints' 'for' Path '{' HintItem* '}'
HintItem        ::= 'invariant' Ident 'across' RangeExpr ':' PropExpr ';'
                  | 'milestone_game' Ident '=' Expr ';'
                  | 'match_order' ':' '[' Path (',' Path)* ']' ';'
                  | 'sim_skeleton' Ident '{' PartyMember* '}'
                  | 'egg_budget' '{' KeyValList '}' ';'
                  | 'falsify_domain' '{' KeyValList '}' ';'       (* e.g. group_order: [3, 5, 7] *)
```

---

## 4. Progressive Formalization Semantics (L0 → L3)

Every `.oven` module (or individual `theorem`) carries an effective rigor level (from `#[level(L0..L3)]` or CLI flag `oven bake --level L0..L3`):

| Level | Permitted Constructs | Blocked Constructs | `oven compile` / `oven bake` Outcome |
| :--- | :--- | :--- | :--- |
| **L0 (Sketch)** | `sketch_op`, opaque `type T;`, asymptotic `negl(λ)`/`PPT`, omitted `corruption_model` | Syntax & basic type mismatches | Mock execution + Overleaf `\PODraft` LaTeX; `oven bake` warns `W_DRAFT_SKETCH` |
| **L1 (Runnable)** | Concrete algebras/params, `corruption_model`, `functionality`, `scenario`, `monitor invariants` | `sketch_op` inside executable targets | Full `oven run`/`sweep`/`trace`, warning-mode Adequacy Gate, bounded SMT + `ReductionFalsifier` (`🔥 BURNT` on attacks) |
| **L2 (Outline)** | `hybrid_chain`, `hop ... by ...`, `admit_hop(...)`, `lean_escape(...)`, asymptotic bounds | Adequacy Gate 1–4 failures, broken reductions, dropped assumption terms | Structural proof & bound algebra checked; returns **`◐ PAR-BAKED`** if $\ge 1$ `admit_hop` remains, **`🔥 BURNT`** on any failing hop |
| **L3 (Certified)** | Zero `sketch_op`, zero `admit_hop`, zero unclosed `sorry`, concrete `refine` bounds (for non-IT) | Any `admit_hop`, any unverified rewrite, any undocumented Lean axiom, $\lambda_{\text{prov}} < \lambda_{\text{target}}$ | Full Lean 4 kernel certificate + concrete complexity dossier → **`✓ BAKED`** (or **`⚠ BURNT (WEAK)`** / **`🔥 BURNT`**) |

---

## 5. Full Crypto-Expressibility Matrix (Zero Compiler Escape Hatches)

To guarantee that frontier research protocols never require forking `proofoven-syntax` or `proofoven-ir`, every domain maps cleanly onto general grammar constructs:

| Cryptographic Domain | Canonical `.oven` Grammar Idiom |
| :--- | :--- |
| **Symmetric (SPN, Feistel, ARX, Sponge) & Side-Channel** | `table AesSBox : SBox<8,8> = synthesize(...)`, `GF2<8, poly(X^8+X^4+X^3+X+1)>`, `a ⊕ (b <<< 7)`, `secret<Mask<Bits<128>, 2>>`, `@constant_time`, `@cryptanalysis(ddt, lat, bct, milp_sbox = "convex_hull")` |
| **Classical Public-Key & Bilinear Pairings** | `algebra G : CyclicGroup<order = p, gen = g>`, `algebra Pair : BilinearPairing<G1, G2, GT, e, type = 3>`, `e(g1^a, g2^b) == e(g1, g2)^(a * b)` |
| **PQC (LWE / MLWE / SIS / Codes / Isogenies)** | `algebra Rq = PolyRing<Zq<3329>, poly(X^256 + 1)>`, `Module<Rq, 3>`, `CBD<2>`, `DiscreteGaussian<σ>`, `ntt`/`inv_ntt`, `hop H1 ~> H2 by renyi(alpha = 8, bound = ...)` |
| **Linear Quantum, QKD & QROM** | `let lin q: Qubit = qalloc_zero();`, `ctrl(c) { apply U to t; }`, `adjoint { ... }`, `b <- measure q in Basis::Hadamard;`, `discard(q);`, `oracle H : QROM<Bits<λ>, Bits<λ>>`, `hop H1 ~> H2 by qrom_o2h(mode = semi_classical, queries = q_H)` |
| **ZKP / SNARK / STARK / IOP / Folding (Nova)** | `scheme NIZK { capability KnowledgeSoundness; capability StraightLineExtract; }`, `hop H1 ~> H2 by forking(oracle = FS, queries = q_H)`, recursive `fn ipa_prove<n: Nat>(...) where power_of_two(n)` |
| **Multi-Round Reactive MPC / UC / PSI** | `functionality F { state { ... } leakage { ... } delay_deliver(...) }`, `protocol Π realizes F { uses ro: F_RO; on recv(...) { verify ... else abort; } }`, `hop H0 ~> H_delta by hybrid_lift(r in 1..=δ, by = reduce(DDH<G>))` |
| **Adaptive Corruptions & Forward-Secret Erasures** | `corruption_model { behavior: Malicious, timing: Adaptive(erasures = true) }`, `erase(eph_sk, rand_r);`, `on corrupt(P_i) { ... }` |
| **Hybrid Classical + PQ Combiners** | `uses assumption DDH<X25519> \| MLWE<768>` (disjunction: theorem holds if *either* assumption survives!) |
| **Time-Lock Puzzles & VDFs** | `Adversary<DepthBounded(seq_depth = T, par_width = poly(λ))>`, `@ Cost { seq_depth: T }`, `uses assumption RSW<N, T>` |
| **iO, Functional Encryption & Witness Encryption** | First-class reified `Circuit<In, Out>` type with `eval_circuit(C, x)`, `pad_circuit::<S>(C)`, `uses assumption iO<CircuitClass>` |
| **FHE Noise & IND-CPAᴰ** | `State<NoiseBudget>`, `NormCheck`, `DiscreteGaussian` smudging via `renyi(...)` hop; `oracle DecApprox` exposes approximate decryption leakage for IND-CPAᴰ falsification |
| **Privacy-Preserving ML (PPML)** | Graded effect `! Prob, DP<ε, δ>` composing across batches/epochs alongside FHE/MPC subcomponents |

---

## 6. Canonical Flagship Example: Reactive $\delta$-Round Malicious `I-PSI-CA-E`

This unified example reconciles `docs/case-study-i-psi-ca.md`, Module 02, Module 03, and Module 04 into **one canonical `.oven` specification** showing progressive L1 (`scenario`) + L2/L3 (`theorem` / `proof` / `refine`) syntax:

```oven
#![level(L3)]

module IPSICA_E_Canonical<secparam λ = 128, δ: Nat> {
    use std::alg::{PrimeOrderGroup, Zq};
    use std::pk::ElGamal;
    use std::zk::SigmaBullets;
    use std::oracle::ROM;
    use std::assump::{DDH, DLOG};

    algebra G : PrimeOrderGroup<λ>;
    type Elem = Bits<256>;
    type Ct   = ElGamal::Ciphertext<G>;

    // 1. Reactive Multi-Round Stateful Ideal Functionality (Fig. 2 of I-PSI-CA)
    functionality F_I_PSI_CA<m_max: Nat> {
        parties { S, L };
        state {
            gamma: Set<Elem> = {},
            round_idx: Nat   = 0,
            history: Map<Nat, Nat> = {},
        };
        leakage { round_sizes: (Nat, Nat) };

        on input(S, InitSet(Y: Set<Elem>)) {
            state.gamma = Y;
            leak(round_sizes = (|Y|, 0));
        }

        on input(L, RoundUpdate(X_r: Set<Elem>)) when state.round_idx < δ {
            state.round_idx = state.round_idx + 1;
            let card_r: Nat = |X_r ∩ state.gamma|;
            state.history[state.round_idx] = card_r;
            leak(round_sizes = (|state.gamma|, |X_r|));
            delay_deliver(L, RoundCard(state.round_idx, card_r));
        }
    }

    // 2. Concrete Multi-Round Protocol Sharing Exact IR with Security Experiment
    #[latex(fig_label = "fig:ipsica-e", style = "cryptocode")]
    protocol I_PSI_CA_E<m_max: Nat, ZKP: SigmaBullets::Relation>
        realizes F_I_PSI_CA<m_max>
        requires ZKP::KnowledgeSoundness + ZKP::HVZK   // Bare Soundness rejected by Adequacy Gate 3!
        uses assumption DDH<G>, DLOG<G>
    {
        corruption_model {
            behavior: Malicious,
            timing: Static,
            threshold: 1,
            adversary_class: PPT,
        };

        uses H: ROM::Oracle<Domain<"ipsica/w">, Bits<*>, Zq<G::order>>;
        component enc = ElGamal::ThresholdExp<G>(n = 2, t = 2);
        component pf  = ZKP::instantiate(enc.rel_reenc_mul);

        channels {
            l2s: AuthChan<L -> S, (Nat, Array<Ct, m_max>, pf::Proof)>,
            s2l: AuthChan<S -> L, (Nat, Ct, pf::Proof)>,
        };

        party S {
            state { sk_s: enc::Share, pk: enc::PubKey, acc: Ct, last_round: Nat = 0 };

            on recv(l2s, (r, cts_r, pi_l)) ! Prob, Oracle<H, ProgROM>, Net<s2l>, Abort {
                verify r == state.last_round + 1 else abort("replay_or_out_of_order");
                verify pf.verify(tag("ipsica/l"), (r, cts_r), pi_l) else abort("invalid_zkp_l");
                let w = H.query(tag("ipsica/w"), encode(r, cts_r));
                state.acc = enc.hom_add(state.acc, enc.rerand_mul(state.pk, cts_r, w));
                state.last_round = r;
                let (pdec, pi_s) <-$ enc.partial_dec_with_proof(state.sk_s, state.acc);
                send s2l, (r, pdec, pi_s);
            }
        }

        party L {
            state { sk_l: enc::Share, pk: enc::PubKey, round_idx: Nat = 0 };

            on input(RoundUpdate(X_r)) ! Prob, Net<l2s> {
                state.round_idx = state.round_idx + 1;
                let (cts_r, wit) <-$ enc.encrypt_batch(state.pk, X_r);
                let pi_l <-$ pf.prove(tag("ipsica/l"), (state.round_idx, cts_r), wit);
                send l2s, (state.round_idx, cts_r, pi_l);
            }

            on recv(s2l, (r, pdec, pi_s)) ! Abort {
                verify pf.verify(tag("ipsica/s"), (r, pdec), pi_s) else abort("invalid_zkp_s");
                let card_r = enc.combine_dlog_small(state.sk_l, pdec, m_max);
                output(L, RoundCard(r, card_r));
            }
        }
    }

    // 3. L1 Executable Adversarial Scenario (Exact `=` & Random `<-$` Inputs!)
    scenario "ipsica_e_replay_check" {
        protocol: I_PSI_CA_E<m_max = 16, ZKP = SigmaBullets::Default>
        seed: 0xC0FFEE_2026
        network: { timing: sync, security: authenticated, rushing: true }
        inputs {
            // Mix exact concrete values and deterministically seeded random draws seamlessly:
            S.InitSet = { 0x01:256, 0x02:256, 0x03:256 };
            L.RoundUpdate[1] <-$ Uniform<Set<Elem, 8>>;
            L.RoundUpdate[r in 2..=4] <-$ Uniform<Set<Elem, 8>>
                where |L.RoundUpdate[r] ∩ S.InitSet| == 2;
        }
        parties {
            L: malicious(strategy: "replay_r2")
            S: semi_honest
        }
        attack replay_r2 {
            on msg(from: L, round: 2) as cap {
                forward cap;
                inject cap into (to: S, round: 3);
            }
        }
        monitor invariants {
            no_nonce_reuse(all_honest);
            abort_on_replay(S, round: 3);
        }
    }

    // 4. L2 -> L3 Formal Security Theorem, Structured Proof & Concrete Refinement
    theorem ipsica_e_malicious_sim
        uses assumption DDH<G>, DLOG<G>
    {
        exists sim: Simulator<PPT>,
            UC_Realizes(I_PSI_CA_E, F_I_PSI_CA, sim)
            with bound <= δ * Adv(DDH<G>) + Adv(DLOG<G>) + (q_H^2 + δ^2) / 2^λ
    }
    proof {
        hybrid_chain {
            H0 = Real(I_PSI_CA_E);
            H1 = LazyRO(H0);
            H2 = ExtractedInput(H1);
            H3 = Ideal(F_I_PSI_CA ∘ Sim_IPSICA);
        }
        hop H0 ~> H1 by equiv(egg);
        hop H1 ~> H2 by reduce(ZKP::KnowledgeSoundness, wrapper = ExtractL);
        hop H2 ~> H3 by hybrid_lift(r in 1..=δ, by = reduce(DDH<G>));
    }
    refine {
        params  { G = Curve::P384 }
        profile { δ = 1024, q_H = 2^40, U = 1 }
        target  : classical 128 bits;
        estimator DDH<G>  = PollardRho;
        estimator DLOG<G> = PollardRho;
    }
}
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
| **`E_SYN_AMBIGUOUS_XOR`** | Lexer / Parser | `✗ RAW` (`1`) | Deprecated C-style `^` used on `Bits<n>`/`Word<w>` (hint: use `⊕` or `xor`; `^` is exponentiation) |
| **`E_TYPE_MISMATCH`** | Typechecker | `✗ RAW` (`1`) | Incompatible classical, algebraic, bit-width, or group/pairing types |
| **`E_TYPE_SYMNAT_UNSAT`** | Typechecker | `✗ RAW` (`1`) | Dependent-lite `SymNat` dimension/width/modulus constraint unsatisfiable |
| **`E_TYPE_LINEAR_USE_AFTER_MOVE`** | Linear Quantum | `✗ RAW` (`1`) | Linear `Qubit`/`QReg<n>` cloned or used twice (**`MUT-QUBIT-CLONE`**) |
| **`E_TYPE_LINEAR_IMPLICIT_DROP`** | Linear Quantum | `✗ RAW` (`1`) | Linear qubit dropped without `measure` or explicit `discard(q)` |
| **`E_TYPE_SECRET_BRANCH`** | Side-Channel | `✗ RAW` (`1`) | `secret<T>` value used in branch condition or table index inside `@constant_time` |
| **`E_TYPE_EFFECT_MISMATCH`** | Effect Checker | `✗ RAW` (`1`) | Undeclared effect (`Prob`, `Quantum`, `Oracle`, `Abort`, `DP`) escapes function signature |
| **`E_ADEQ_STATEFUL_COLLAPSE`** | Adequacy Gate 1 | `◔ UNDERBAKED` (`3`) | Single-round stateless game attempted on stateful multi-round `Π`/`F` (**`MUT-ROUND-COLLAPSE`**) |
| **`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`** | Adequacy Gate 2 | `◔ UNDERBAKED` (`3`) | Security experiment uses hand-copied `Π_toy` whose BLAKE3 digest ≠ `H(Π)` (**`MUT-TOY-DRIFT`**) |
| **`E_ADEQ_WEAK_PRIMITIVE`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Primitive lacks required capability (e.g., `Soundness` instead of `KnowledgeSoundness`/`Extract`) (**`MUT-WEAKEN-PRIM`**) |
| **`E_ADEQ_QUANTUM_RO_MISMATCH`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Classical `ROM` claimed under `Quantum`/`QPT` threat model (**`MUT-WEAKEN-PRIM`**) |
| **`E_ADEQ_QROM_CLASSICAL_INSPECT`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Classical `RO.query_list` inspection invoked under `QROM` (**`MUT-QUBIT-CLONE`**) |
| **`E_ADEQ_DOMAIN_SEP_COLLISION`** | Adequacy Gate 3 | `◔ UNDERBAKED` (`3`) | Identical domain tag on nominally independent RO instances (**`MUT-DOMSEP-COLLIDE`**) |
| **`E_ADEQ_SIM_ISOLATION_VIOLATION`** | Adequacy Gate 4 | `◔ UNDERBAKED` (`3`) | Simulator accesses honest party private input or randomness (**`MUT-SIM-LEAK`**) |
| **`E_ADEQ_UNDECLARED_ASSUMPTION`** | Adequacy Gate 4 | `◔ UNDERBAKED` (`3`) | Transitive assumption or idealized model (`ROM`/`AGM`) missing from `uses assumption` cone |
| **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`** | Adequacy Gate 4 | `◔ UNDERBAKED` (`3`) | `quantum_status = Broken` assumption (`DDH`/`RSA`) used under PQ threat without hybrid `\|` combiner |
| **`E_ADEQ_VACUOUS_PROTOCOL`** | Adequacy Gate 5 | `◔ UNDERBAKED` (`3`) | Non-vacuity / completeness failure: honest execution aborts unconditionally or never produces valid `F` outputs |
| **`E_PROVER_UNSAT_OBLIGATION`** | Proof Search | `🔥 BURNT` (`5`) | Reduction hop cannot be discharged under declared assumptions (**`MUT-ASSUMP-DROP`**) |
| **`E_PROVER_SECRET_ESCAPE`** | Proof Search | `🔥 BURNT` (`5`) | Secret variable inside assumption pattern $L_A$ leaks into reduction context $\mathcal{R}$ |
| **`E_PROVER_BUDGET_EXHAUSTED`** | Proof Search | `◔ UNDERBAKED` (`3`) | Deterministic E-graph / CEGIS / solver time or node limit reached (`Inconclusive`) |
| **`E_PROOF_SIM_FAIL`** | Prover / Falsifier | `🔥 BURNT` (`5`) | Malicious simulation fails; adversary distinguishes `Real` from `Ideal ∘ Sim` (**`MUT-ZKP-DROP`**) |
| **`E_REDUCTION_FALSIFIED`** | `ReductionFalsifier` | `🔥 BURNT` (`5`) | Finite-domain adversary counterexample strictly violates claimed hop bound (**`MUT-IPSICA-QUARTER`**) |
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
| **`E_LEAN_BOUND_MISMATCH`** | Lean 4 Kernel | `🔥 BURNT` (`5`) | Lean kernel rejects claimed concrete bound algebra / dropped term (**`MUT-IPSICA-QUARTER`**) |
| **`E_LEAN_COST_MISMATCH`** | Lean 4 Kernel | `🔥 BURNT` (`5`) | Exported `ResourceGrade` undercounts `tick`s or oracle queries (**`MUT-COST-UNDERCOUNT`**) |
| **`E_LEAN_LRAT_INVALID`** | Lean 4 LRAT | `🔥 BURNT` (`5`) | Corrupt SAT LRAT proof rejected by Lean kernel (`Std.Tactic.BVDecide.LRAT`) (**`MUT-LRAT-CORRUPT`**) |
| **`E_LEAN_AXIOM_AUDIT_FAIL`** | `AxiomAudit` | `🔥 BURNT` (`5`) | Forbidden `sorryAx` or unwhitelisted axiom found by `#print axioms` |
| **`E_L3_ADMIT_FORBIDDEN`** | Rigor Gate | `◔ UNDERBAKED` (`3`) | `admit_hop` or `sketch_op` encountered under `--level L3` / `--strict` |
| **`W_DRAFT_SKETCH`** | Rigor Gate | *(Warning)* | L0 `sketch_op` present; LaTeX output tagged `\PODraft` |
| **`W_ADMIT_HOP`** | Rigor Gate | `◐ PAR-BAKED` (`0`/`2`) | L2 `admit_hop` open; proof outline structurally valid but not L3-certified |
| **`W_MISSING_ZKP_VFY`** | Static / Falsifier | *(Warning/Error)* | Untrusted proof/group element reaches state update without dominating `verify` (**`MUT-ZKP-DROP`**) |
| **`W_KEY_OR_AUTH_BROKEN`** | Cryptanalysis | *(Paired w/ Error)* | Downstream concrete key/authentication recovery confirmed (**`MUT-NONCE-REUSE`**) |
| **`W_UNUSED_ASSUMPTION`** | Assumption Cone | *(Warning)* | Declared assumption never consumed by any reduction hop |
| **`W_EVOLVING_ASSUMPTION`** | Assumption Cone | *(Warning)* | Theorem depends on an `Evolving` or `Heuristic` assumption status |
| **`W_BIGO_MISMATCH`** | Big-$O$ Analyzer | *(Warning)* | Declared `@ Cost { time: O(...) }` disagrees with static recurrence inference or empirical `oven bigo --empirical` scaling |

---

## 8. Open-World Extensibility Roadmap (Tier B & Tier C — Strictly Phased Against Scope Creep)

To keep V0.1–V1.0 (Phases 0–2) razor-focused on the daily-driver core loop while preserving a clean, non-breaking path to every cryptographic frontier, advanced domain extensions are strictly gated to **Phases 4–5** (see [`../ROADMAP.md`](../ROADMAP.md)):

### Tier B — Phase 4–5 Protocol & Physical-Security Extensions
- **Global UC (GUC) Shared Setups:** `global functionality G { access_policy: NonProgrammable | RestrictedProg(sid) }` + `GUC_Realizes(Π, F, G, sim)` exporting `G`'s environment port outside `Sim`.
- **Stake-Weighted BFT Consensus & Partial Synchrony:** `CorruptionConstraint::Weighted { weight_fn, max_ratio, dynamic_epoch }`, `PartiallySynchronous { gst, delta }` lifted into `ProtoIR` with `OnTimeout`/`SetTimer`, plus `Safety`, `Liveness`, and `AccountableSafety` trace claims.
- **Hardware Physical Security:** `FreshRand` & flip-flop `RegBarrier { stage }` in `BitWordIR` (glitches/transitions), active `Fault<Model, Budget>` (DFA/SIFA), and adaptive `Leak<Model, Budget>` + `active_mem(vars) { ... }` Only-Computation-Leaks (OCL) scoping.
- **Unknown-Order & Non-Commutative Algebras:** Generalizing `CyclicGroup` → `Group { order: Known | Unknown, abelian, canonical_rep }` (Class Groups $\mathrm{Cl}(\Delta)$), `NonCommAlgebra`/`Order`/`Ideal` + `correspondence` (SQIsign/Deuring), and `Canonicalize`/`Equiv`.
- **Quantum-Accessible Classical Oracles (`qIND-CPA` / `BZ`):** `QLiftOracle { callee, mode }` + `ProofOven.Quantum.QInterface` with linear quantum register ports.
- **Rational Crypto, ASA Firewalls & Anonymous Mixnets:** `CorruptionBehavior::Rational { utility_fn }` + `ExpectedPayoff`, `CorruptionBehavior::Subverted` + `firewall W wraps Party`, `ChannelKind::Anonymous`/`MixNetwork` + `SendTo { delay_dist }` + discrete `Poisson`/`Geometric` cover traffic, `MinEntropy<T, k>` DRBG sources, and `LinearToken` PUF handles.

### Tier C — Phase 5+ Frontier / Meta-Theoretic Extensions
- **Preprocessing / Non-Uniform Adversaries (`AI-ROM`/`AI-QROM`):** `AdversaryClass::Preprocessing { offline, advice_bits, online }` + `offline {} online(advice) {}` games.
- **Non-Black-Box Simulation & Impossibility Proofs:** `IrType::Code(T)` + `Simulator::NonBlackBox(code(adv))` + `BlackBoxSeparation` / relativized oracle claims.
- **CV-QKD & Dynamic/Hybrid Symmetric Ciphers:** Symplectic covariance-matrix `CVReg<m>` in `ProofOven.Quantum`; runtime shifts `RotLDyn`, `DynTableLookup`, and `FieldBitDecomp` for $\mathbb{F}_p$+bit hybrid AO ciphers (Tip5, Reinforced Concrete).
