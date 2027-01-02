export interface KeywordEntry {
  name: string
  kind: 'hard' | 'contextual'
  category:
    | 'Modules'
    | 'Control Flow'
    | 'Logic & Operators'
    | 'Protocols'
    | 'Declarations'
    | 'Proofs & Verification'
    | 'Testing & Analysis'
    | 'Clauses'
    | 'Debug & I/O'
  summary: string
  whenToUse: string
  example: string
  guidePath?: string
  guideLabel?: string
}

export const KEYWORD_REFERENCE: Record<string, KeywordEntry> = {
  // ── 26 Hard Keywords ────────────────────────────────────────────────────────
  import: {
    name: 'import',
    kind: 'hard',
    category: 'Modules',
    summary: 'Brings stdlib primitives or local .oven modules into scope.',
    whenToUse:
      'Place at the top of a file to access built-in cryptographic primitives (AES, P-256, ML-KEM, Alpha26) or shared local definitions.',
    example: `import std.sym
import std.math.{crt, egcd, mod_inv}`,
    guidePath: '/stdlib',
    guideLabel: 'Stdlib reference',
  },
  module: {
    name: 'module',
    kind: 'hard',
    category: 'Modules',
    summary: 'Declares a named namespace, optionally parameterized by security parameters.',
    whenToUse:
      'Group related types, functions, protocols, and proofs together under one parameterized scope (e.g. secparam lambda = 128).',
    example: `module ElGamalProof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)
  fn keygen():
    x <-$ Z_q
    return (G.g^x, x)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  fn: {
    name: 'fn',
    kind: 'hard',
    category: 'Declarations',
    summary: 'Defines a pure function, cipher round, helper, or algorithm.',
    whenToUse:
      'Use for any deterministic or randomized computation that returns a value. Supports both indented (:) and braced ({ }) bodies.',
    example: `fn xor_pad(msg: Bits(128), key: Bits(128)) -> Bits(128):
  return msg xor key`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  if: {
    name: 'if',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Conditional branch evaluating a boolean expression.',
    whenToUse:
      'Use for branching logic in functions, protocols, or inline expressions (if cond then a else b).',
    example: `fn abs_diff(a: Int, b: Int) -> Int:
  if a >= b:
    return a - b
  else:
    return b - a`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  then: {
    name: 'then',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Introduces the true branch in single-line conditional expressions.',
    whenToUse:
      'Pair with if and else when writing compact expression-level conditionals inside returns, assignments, or math formulas.',
    example: `fn clamp_byte(x: Int) -> Int:
  return if x < 0 then 0 else if x > 255 then 255 else x`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  else: {
    name: 'else',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Fallback branch paired with if (or if-then).',
    whenToUse:
      'Always provide an else branch for expression conditionals and when handling rejected verification or protocol checks.',
    example: `fn check_tag(ok: Bool) -> Str:
  if ok:
    return "accept"
  else:
    return "reject"`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  match: {
    name: 'match',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Pattern-matches against enum variants, tuples, or literals.',
    whenToUse:
      'Use when dispatching on protocol message variants, algebraic outcomes, or structured states.',
    example: `enum Msg:
  Ping
  Echo(Bits(64))

fn handle(m: Msg) -> Bits(64):
  match m:
    Ping => 0x0:64
    Echo(x) => x`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  for: {
    name: 'for',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Iterates over a range (0..n), list, or set.',
    whenToUse:
      'Use for fixed-round cipher loops, S-box/array transforms, and protocol batching over party indices.',
    example: `fn sum_range(n: Nat) -> Nat:
  acc = 0
  for i in 0..n:
    acc += i
  return acc`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  while: {
    name: 'while',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Repeats a block as long as a boolean condition holds.',
    whenToUse:
      'Use for rejection sampling, Euclidean loops, or convergence loops where iteration count is data-dependent.',
    example: `fn gcd_loop(a: Nat, b: Nat) -> Nat:
  x = a
  y = b
  while y != 0:
    t = x % y
    x = y
    y = t
  return x`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  loop: {
    name: 'loop',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Infinite loop terminated explicitly with break or return.',
    whenToUse:
      'Use for event-driven protocol handlers or retry/rejection loops where the exit condition is checked mid-body.',
    example: `fn find_nonzero(seed: Nat) -> Nat:
  x = seed
  loop:
    if x % 17 == 1:
      break
    x += 1
  return x`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  break: {
    name: 'break',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Exits the innermost for, while, or loop immediately.',
    whenToUse:
      'Use inside loops to stop searching once a match, witness, or valid sample is found.',
    example: `for k in 0..26:
  if (k + 3) % 26 == 0:
    break`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  continue: {
    name: 'continue',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Skips the remainder of the current loop iteration and jumps to the next.',
    whenToUse:
      'Use to filter invalid candidates or bypass edge cases inside for/while/loop bodies.',
    example: `acc = 0
for i in 0..10:
  if i % 2 == 0:
    continue
  acc += i`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  in: {
    name: 'in',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Iterates over collections in for loops, or tests set membership.',
    whenToUse:
      'Use in for i in 0..n, list comprehensions ([f(c) | c in pt]), and set-membership predicates (x in S).',
    example: `fn double_all(xs: Nat[*]) -> Nat[*]:
  return [ x * 2 | x in xs ]`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  return: {
    name: 'return',
    kind: 'hard',
    category: 'Control Flow',
    summary: 'Returns a value immediately from the enclosing function.',
    whenToUse:
      'Use for explicit returns or early exits. Note that the final expression of a function block is also returned implicitly.',
    example: `fn add(a: Int, b: Int) -> Int:
  return a + b`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  verify: {
    name: 'verify',
    kind: 'hard',
    category: 'Protocols',
    summary: 'Checks a cryptographic condition and aborts the party/session on failure.',
    whenToUse:
      'Use inside protocols, receivers, and ZKP verifiers to enforce MAC tags, signatures, proof equations, or point-validation checks.',
    example: `fn check_proof(lhs: Int, rhs: Int) -> Bool:
  verify lhs == rhs else abort("invalid Schnorr proof")
  return true`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  abort: {
    name: 'abort',
    kind: 'hard',
    category: 'Protocols',
    summary: 'Immediately halts execution or a protocol party with an error label.',
    whenToUse:
      'Pair with verify (verify cond or abort "reason") to model fail-stop behavior and malicious-security aborts.',
    example: `if tag_ok == false:
  abort "bad_mac_tag"`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  send: {
    name: 'send',
    kind: 'hard',
    category: 'Protocols',
    summary: 'Transmits a message from the current party to another party over a channel.',
    whenToUse:
      'Use inside protocol party blocks (send msg to Peer) to record transcript messages and expose them to PartyView and attack models.',
    example: `protocol SendDemo:
  round 1:
    Alice:
      msg = 0x42:8
      send msg to Bob`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  recv: {
    name: 'recv',
    kind: 'hard',
    category: 'Protocols',
    summary: 'Receives a message sent by another party or channel in a protocol round.',
    whenToUse:
      'Use inside protocol party blocks as x <- recv ch to bind the received message from a channel.',
    example: `protocol RecvDemo:
  party Bob:
    msg <- recv ch
    output msg`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  and: {
    name: 'and',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Logical conjunction (short-circuiting boolean AND).',
    whenToUse:
      'Use to combine boolean checks in if conditions, verify statements, assertions, and logical claims.',
    example: `assert(a > 0 and b > 0, "inputs must be positive")`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  or: {
    name: 'or',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Logical disjunction (short-circuiting boolean OR).',
    whenToUse:
      'Use for alternative boolean conditions in if branches, verify guards, and assertions.',
    example: `fn is_bit(x: Int) -> Bool:
  verify x == 0 or x == 1 else abort("expected bit")
  return true`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  not: {
    name: 'not',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Logical negation on booleans.',
    whenToUse:
      'Use to invert boolean flags, predicates, and assertion conditions.',
    example: `assert(not (a == b), "values must differ")`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  xor: {
    name: 'xor',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Bitwise exclusive-OR (prettified as ⊕ in LSP and \\oplus in LaTeX).',
    whenToUse:
      'Use for stream ciphers, one-time pads, Feistel rounds, AEAD masking, and symmetric set difference.',
    example: `fn otp(m: Bits(128), k: Bits(128)) -> Bits(128):
  return m xor k`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  true: {
    name: 'true',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Boolean literal representing truth.',
    whenToUse: 'Use for boolean constants, flags, return values, and test assertions.',
    example: `ok = true
assert(ok == true)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  false: {
    name: 'false',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Boolean literal representing falsity.',
    whenToUse: 'Use for boolean constants, failure branches, and negative tests.',
    example: `rejected = false
assert(rejected == false)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  forall: {
    name: 'forall',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Reserved universal quantifier keyword for formal property specifications (planned in parser).',
    whenToUse:
      'Reserved now so future quantified theorem syntax won’t break variable names. Today, express parameterized claims using lemma arguments (e.g., lemma f(x: Nat) claim: ...).',
    example: `lemma xor_involution(m: Bits(128), k: Bits(128))
  claim: (m xor k) xor k == m
proof:
  by egg (xor_involution)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  exists: {
    name: 'exists',
    kind: 'hard',
    category: 'Logic & Operators',
    summary: 'Reserved existential quantifier keyword for soundness and extractability claims (planned in parser).',
    whenToUse:
      'Reserved now so future quantified witness syntax won’t break variable names. Today, model extraction with ZKP.extract(...) or parameterized lemmas.',
    example: `lemma has_inverse(a: Z_26)
  claim: (a + (26 - a)) % 26 == 0
proof:
  by admit("witness b = 26 - a")`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },

  // ── Contextual Keywords ─────────────────────────────────────────────────────
  level: {
    name: 'level',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Declares the target verification rigor level (L0, L1, L2, or L3) for a file.',
    whenToUse:
      'Place at the top of a spec: L0 (sketch), L1 (executable + falsifier), L2 (e-graph/reduction proof), or L3 (Lean 4 kernel certificate).',
    example: `level L2
import std.assump.DDH`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  secparam: {
    name: 'secparam',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares a symbolic security parameter (typically lambda = 128).',
    whenToUse:
      'Use in module headers or top-level specs so asymptotic Big-O bounds and concrete estimators share one parameter.',
    example: `secparam lambda = 128`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  const: {
    name: 'const',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares an immutable compile-time constant.',
    whenToUse:
      'Use for fixed round counts, S-box tables, domain-separation tags, and public curve/field constants.',
    example: `const ROUNDS: Nat = 10
const DOMAIN_TAG = "ProofOven-v1"`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  type: {
    name: 'type',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Defines a type alias for clarity and stronger domain typing.',
    whenToUse:
      'Use to give meaningful cryptographic names to bit vectors, keys, nonces, or field elements.',
    example: `type Key = Bits(256)
type Nonce = Bits(96)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  field: {
    name: 'field',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares a finite field GF(p) or binary extension field GF(2^n).',
    whenToUse:
      'Use when specifying AES/GHASH binary fields, ZKP prime fields, or Shamir secret-sharing arithmetic.',
    example: `field AES_GF = GF(2^8, 0x11B)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  struct: {
    name: 'struct',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Defines a product type with named fields.',
    whenToUse:
      'Use to bundle keypairs, ciphertexts, headers, protocol transcripts, or ZKP public inputs cleanly.',
    example: `struct KeyPair:
  pk: Bits(256)
  sk: Bits(256)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  enum: {
    name: 'enum',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Defines a tagged union (sum type) matched with match.',
    whenToUse:
      'Use for protocol message types, state machine phases, or explicit Ok/Err results.',
    example: `enum Status:
  Pending
  Verified
  Rejected`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  algebra: {
    name: 'algebra',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares an abstract algebraic structure (group, ring, or pairing) inside a proof or module.',
    whenToUse:
      'Use when stating assumptions like DDH(G) or proving schemes generically over a PrimeOrderGroup(lambda).',
    example: `module Demo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  sbox: {
    name: 'sbox',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares a substitution box lookup table for symmetric cryptanalysis.',
    whenToUse:
      'Use in block ciphers and permutations so oven attack can automatically compute DDT, LAT, and BCT tables.',
    example: `sbox S4(x: Bits(4)) -> Bits(4) = [
  0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
  0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2
]`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  scheme: {
    name: 'scheme',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares a first-class cryptographic scheme, optionally bound to a kind contract (SymEnc, PKE, KEM, Sig, MAC, Hash, Codec, BlockCipher).',
    whenToUse:
      'Group keygen/encrypt/decrypt or other methods under one namespace; add `is Kind` for contract checks and round-trip testing, and state security with `claim: S is Notion` in a theorem.',
    example: `scheme ShiftCipher is SymEnc:
  keygen() -> Z_26:
    k <-$ uniform(Z_26)
    return k
  encrypt(k: Z_26, pt: Z_26) -> Z_26:
    return (pt + k) % 26
  decrypt(k: Z_26, ct: Z_26) -> Z_26:
    return (ct + 26 - k) % 26`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  impl: {
    name: 'impl',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Legacy implementation block; parses but its body is ignored with W_IMPL_IGNORED.',
    whenToUse:
      'Prefer `scheme ... is Kind` for contracts; keep `impl` only while migrating older code (it has no lowering or runtime effect).',
    example: `impl SymmetricEnc for XorCipher:
  fn enc(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m xor k
  fn dec(k: Bits(128), c: Bits(128)) -> Bits(128):
    return c xor k`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  stub: {
    name: 'stub',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Declares an ideal placeholder or mocked dependency during incremental modeling.',
    whenToUse:
      'Use while sketching L0/L1 protocols before filling in the full sub-protocol or primitive implementation.',
    example: `stub H_ideal : Bits(*) -> Bits(256) as RandomOracle`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  oracle: {
    name: 'oracle',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Declares a stateful or random oracle (ROM, signing, decryption) accessible to parties and adversaries.',
    whenToUse:
      'Use to model hash functions in the Random Oracle Model, Fiat-Shamir transcripts, or IND-CCA decryption oracles.',
    example: `oracle H(x: Bits(256)):
  return x`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  assumption: {
    name: 'assumption',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Declares a computational hardness assumption (e.g., DDH, CDH, MLWE, LPN).',
    whenToUse:
      'Use inside theorems and proofs to track which classical or post-quantum assumptions a security bound relies on.',
    example: `assumption DDH(G)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  functionality: {
    name: 'functionality',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Defines an ideal UC functionality (F_OT, F_PSI, etc.) that a real protocol aims to realize.',
    whenToUse:
      'Use in simulation-based proofs to state exact inputs, outputs, and permitted leakage of an ideal specification.',
    example: `functionality F_Echo:
  parties: S, R
  state:   msg = 0
  leakage: none
  on input(S, Send(x)):
    msg = x
    deliver(R, msg)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  protocol: {
    name: 'protocol',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Defines an interactive multi-party protocol with parties, rounds, sends, recvs, and verifications.',
    whenToUse:
      'Use for Schnorr, DH key exchange, OT, PSI-CA, MPC, and any interactive multi-round construction.',
    example: `protocol SchnorrID(G: PrimeOrderGroup(lambda))
  threat malicious static (1-of-2, PPT)
:
  round 1:
    P: r <-$ Z_q
       A = g^r
    P -> V: A
  round 2:
    V: c <-$ Z_q
    V -> P: c`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  zk_tx: {
    name: 'zk_tx',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares a zero-knowledge transaction / circuit specification with public and private inputs.',
    whenToUse:
      'Use to model SNARK/STARK circuits so oven attack --pillar zk can check for under-constrained witnesses and missing range checks.',
    example: `zk_tx SafeWithdraw(root: Field, nullifier: Field)
  private: (sk: Field, amount: Field)
  require:
    amount >= 0 and amount < 1000000
    nullifier == sk + amount`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  contract: {
    name: 'contract',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares an on-chain verifier or stateful smart contract interacting with ZKP transactions.',
    whenToUse:
      'Pair with zk_tx to model nullifier sets, replay guards, and public state transitions.',
    example: `contract Pool(nf: Field):
  state: nullifiers = empty_set
  require:
    not (nf in nullifiers)`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  game: {
    name: 'game',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Defines a security game (e.g., Real vs. Ideal or IND-CPA) for game-hopping proofs.',
    whenToUse:
      'Use when expressing indistinguishability proofs as a sequence of games checked by oven bake.',
    example: `game ElGamal_Real:
  x <-$ Z_q
  return G.g^x`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  reduction: {
    name: 'reduction',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Defines a verifiable reduction block mapping an assumption challenge or oracle to adjacent proof games.',
    whenToUse:
      'Pair with by reduce Assump using RedName so oven bake mechanically proves G_from === Red(Assump.Real) and Red(Assump.Ideal) === G_to with zero-TCB CryptoExpr replay.',
    example: `reduction Red_ElGamal_DDH(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  simulator: {
    name: 'simulator',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Defines an ideal-world simulator showing a protocol reveals no more than allowed leakage.',
    whenToUse:
      'Use in UC / MPC / ZK proofs to simulate a corrupted party’s view without knowing honest secrets.',
    example: `simulator Sim_Echo for Echo realizing F_Echo:
  output true`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  scenario: {
    name: 'scenario',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Instantiates parties, inputs, and adversary behavior to simulate a protocol run.',
    whenToUse:
      'Use to test honest runs, aborts, or active tampering with oven roast and generate PartyView transcripts.',
    example: `scenario "honest_run" for SchnorrID [seed = 0xC0FFEE]:
  inputs:
    P.sk = 42`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  detector: {
    name: 'detector',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Defines a custom cryptanalysis detector plugin run by oven attack.',
    whenToUse:
      'Use to encode project-specific invariants or custom attack heuristics alongside built-in pillars.',
    example: `detector NoWeakSecParam on proto:
  code = "E_POLICY_NO_WEAK_SECPARAM"
  severity = "error"
  min_secparam = 128
  require_verify = true
  repair_hint = "Raise secparam lambda to at least 128."`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  attack_model: {
    name: 'attack_model',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Defines a custom adversary capability model for oven attack.',
    whenToUse:
      'Use when specifying non-standard threat models (e.g., forbidden primitives or custom audit rules).',
    example: `attack_model CustomAudit on all:
  code = "E_ATK_CUSTOM_AUDIT"
  severity = "error"
  forbid = ["ECB_encrypt", "MD5"]
  repair_hint = "Replace ECB_encrypt with AES-GCM or ChaCha20-Poly1305."`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  test: {
    name: 'test',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Defines a deterministic unit test or known-answer vector (KAT).',
    whenToUse:
      'Use right alongside your cipher or protocol to verify round-trips, edge cases, and RFC/NIST vectors with oven test or oven roast.',
    example: `test "xor round-trip":
  k = 0xAA:8
  m = 0x55:8
  assert((m xor k) xor k == m)`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  property: {
    name: 'property',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Defines a randomized property-based test with automatic counterexample shrinking.',
    whenToUse:
      'Use when checking algebraic laws or round-trip properties over many sampled inputs instead of one hardcoded vector.',
    example: `property "xor is self-inverse":
  m <-$ Bits(128)
  k <-$ Bits(128)
  assert((m xor k) xor k == m)`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  bench: {
    name: 'bench',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Defines a micro-benchmark or asymptotic sweep target for oven bigo / bench.',
    whenToUse:
      'Use to measure wall time and verify empirical scaling against static Big-O bounds.',
    example: `bench "aes_batch":
  for i in 0..100:
    acc += i`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  lemma: {
    name: 'lemma',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'States a reusable helper claim proved on the way to a main theorem.',
    whenToUse:
      'Break large game-hopping reductions into smaller, readable lemmas that check faster in L2 and Lean 4.',
    example: `lemma xor_cancel(x: Bits(128))
  claim: x xor x == 0
proof:
  by egg (xor_cancel)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  theorem: {
    name: 'theorem',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'States a top-level security claim with assumptions, threat model, claim, and bound.',
    whenToUse:
      'Use for the primary security properties verified by oven bake and exported to Lean 4 certificates.',
    example: `theorem elgamal_ind_cpa
  assuming DDH(G)
  threat   passive (1-of-2, PPT)
  claim:   ElGamal_Real ~= ElGamal_Ideal
  bound:   Adv(DDH(G))`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  proof: {
    name: 'proof',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Introduces the proof body clause inside a theorem or lemma (not a top-level declaration).',
    whenToUse:
      'Follow a theorem or lemma header with proof: and chain ~> game-hop steps with by reduce ... | loss: ...',
    example: `theorem demo
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real
    ~> Ideal by reduce DDH(G) using Red_Demo | loss: Adv(DDH(G))`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  sketch: {
    name: 'sketch',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Declares an unimplemented L0 function signature placeholder during early design.',
    whenToUse:
      'Use when outlining a protocol or scheme interface before filling in executable function bodies.',
    example: `sketch kdf(ikm: Bits(256), info: Str) -> Bits(256)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  refine: {
    name: 'refine',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Attaches concrete parameters, target security bits, and estimators to a theorem.',
    whenToUse:
      'Use after an abstract theorem to turn symbolic bounds (Adv(DDH(G))) into concrete classical/quantum bit counts via oven estimate.',
    example: `refine elgamal_ind_cpa:
  profile: q_H = 1, metric = br-fixed
  target:  classical 128 bits
  params:  G = P256`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  round: {
    name: 'round',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Groups messages and computations executed in a single synchronous protocol round.',
    whenToUse:
      'Use inside protocol definitions. Because round is contextual, you can still name a variable round in ordinary functions.',
    example: `protocol RoundDemo:
  round 1:
    Prover:
      r <-$ Z_q
      A = g^r
    Prover -> Verifier: A`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  state: {
    name: 'state',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Declares persistent mutable state inside a contract, oracle, or protocol party.',
    whenToUse:
      'Use inside contract or oracle declarations; remains freely usable as a variable name in cipher code.',
    example: `contract Counter:
  state count: Nat = 0`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  party: {
    name: 'party',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Refers to or declares a participating role inside a protocol.',
    whenToUse:
      'Use in protocol definitions to separate each participant’s local secrets, computation, and PartyView transcript.',
    example: `protocol Echo:
  party Alice:
    m = 0x01:8
    send m to Bob`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  key: {
    name: 'key',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Contextual keyword used in key-schedule clauses while staying usable as a normal variable name.',
    whenToUse:
      'Freely name secret/public keys key in functions without shadowing issues.',
    example: `fn encrypt(msg: Bits(128), key: Bits(128)) -> Bits(128):
  return msg xor key`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  nonce: {
    name: 'nonce',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Contextual keyword marking unique-per-message nonces while remaining usable as a variable name.',
    whenToUse:
      'Use in AEAD/signature definitions so nonce-reuse detectors can reason cleanly about freshness.',
    example: `fn tag_input(nonce: Bits(96), msg: Bits(128)) -> Bits(224):
  return nonce || msg`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  share: {
    name: 'share',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Contextual keyword for secret-sharing definitions and MPC clauses.',
    whenToUse:
      'Use in threshold/MPC specs while remaining freely usable as a variable name for a share value.',
    example: `share = secret xor mask`,
    guidePath: '/stdlib/mpc-2pc-and-garbling',
    guideLabel: 'MPC & secret sharing',
  },
  cost: {
    name: 'cost',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Contextual clause word for complexity annotations (@Cost) and analysis.',
    whenToUse:
      'Use with @Cost annotations for oven bigo; still usable as an ordinary variable name.',
    example: `@Cost(time = "O(n)", rounds = "O(1)")
fn scan(n: Nat) -> Nat:
  return n`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  bound: {
    name: 'bound',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Declares the claimed advantage or error bound inside a theorem block.',
    whenToUse:
      'Pair with claim: and proof: inside theorem declarations so oven bake verifies the reduction loss stays within the bound.',
    example: `theorem ind_cpa
  claim: Real ~= Ideal
  bound: Adv(DDH(G))`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  print: {
    name: 'print',
    kind: 'contextual',
    category: 'Debug & I/O',
    summary: 'Prints formatted values during oven roast, repl, or unit tests.',
    whenToUse:
      'Use to inspect intermediate ciphertexts, shared secrets, or round outputs without affecting proof semantics.',
    example: `pt = "hello"
print("Value:", pt)`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  log: {
    name: 'log',
    kind: 'contextual',
    category: 'Debug & I/O',
    summary: 'Emits a structured diagnostic/trace log entry during simulation.',
    whenToUse:
      'Use for trace logging inside protocol runs; automatically suppressed during randomized property-test trials.',
    example: `log("round completed")`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  assert: {
    name: 'assert',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Checks a condition in tests/properties and fails with left/right values on mismatch.',
    whenToUse:
      'Use inside test and property blocks; pass an optional message string as the second argument.',
    example: `assert(2 + 2 == 4, "basic arithmetic")`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  yield: {
    name: 'yield',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Outputs an intermediate event or value from a protocol/generator step.',
    whenToUse:
      'Use in streaming or interactive protocol steps when surfacing an output without terminating the whole session.',
    example: `yield msg`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  Lattice: {
    name: 'Lattice',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'First-class exact BigInt integer lattice type and builder namespace from std.lattice.',
    whenToUse:
      'Import Lattice to construct exact integer bases, q-ary/NTRU/knapsack/Kannan/HNP lattices, run LLL/BKZ reduction, check HNF equality (L1 == L2) or membership (v in L), solve SVP/CVP, or draw Klein/GPV discrete Gaussian samples.',
    example: `
L = Lattice([[1, 1, 1], [-1, 0, 2], [3, 5, 6]])
(L_red, U) = L.lll_with_transform()
assert(L == L_red and U * L.basis == L_red.basis)
assert(L_red.basis[0] in L)`,
    guidePath: '/stdlib/lattices',
    guideLabel: 'Lattices & Reduction',
  },

  // ── Contextual `is` & Scheme Kinds (Spec 13 §3.1, Spec 15 D12) ──────────────
  is: {
    name: 'is',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Binds a scheme to a contract kind in scheme heads, or asserts a security notion in theorem claims.',
    whenToUse:
      'Recognized only after a scheme head (scheme S is SymEnc) or inside a theorem claim (claim: S is IND_CPA). Remains a normal variable name everywhere else.',
    example: `scheme Shift(n: Nat = 26) is SymEnc:
  fn encrypt(m: Bits(8), k: Bits(8)) -> Bits(8):
    return m xor k
  fn decrypt(c: Bits(8), k: Bits(8)) -> Bits(8):
    return c xor k

theorem shift_cpa
  claim: Shift is IND_CPA`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  SymEnc: {
    name: 'SymEnc',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for symmetric encryption (encrypt, decrypt, optional keygen).',
    whenToUse:
      'Write scheme S is SymEnc: to enforce symmetric key sharing, ciphertext shape alignment, and automatic round-trip properties.',
    example: `scheme OneTimePad is SymEnc:
  fn encrypt(m: Bits(128), k: Bits(128)) -> Bits(128):
    return m xor k
  fn decrypt(c: Bits(128), k: Bits(128)) -> Bits(128):
    return c xor k`,
    guidePath: '/stdlib/symmetric-encryption',
    guideLabel: 'Symmetric encryption',
  },
  PKE: {
    name: 'PKE',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for public-key encryption (keygen, encrypt, decrypt).',
    whenToUse:
      'Write scheme S is PKE: when keygen returns (pk, sk), encrypt takes pk, and decrypt takes sk.',
    example: `scheme MyPKE is PKE:
  fn keygen():
    sk <-$ Z_q
    return (g^sk, sk)`,
    guidePath: '/stdlib/public-key-and-ec',
    guideLabel: 'Public-key & EC',
  },
  KEM: {
    name: 'KEM',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for key encapsulation mechanisms (keygen, encapsulate, decapsulate).',
    whenToUse:
      'Write scheme S is KEM: to check that encapsulate produces (ct, ss) and decapsulate recovers ss from (sk, ct).',
    example: `scheme MyKEM is KEM:
  fn keygen():
    sk <-$ Z_q
    return (g^sk, sk)`,
    guidePath: '/stdlib/public-key-and-ec',
    guideLabel: 'Public-key & EC',
  },
  Sig: {
    name: 'Sig',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for digital signatures (keygen, sign, verify).',
    whenToUse:
      'Write scheme S is Sig: to check that sign uses sk and verify returns Bool given pk, message, and signature.',
    example: `scheme MySig is Sig:
  fn verify(pk: Bits(256), m: Bits(256), sig: Bits(256)) -> Bool:
    return sig == pk xor m`,
    guidePath: '/stdlib/public-key-and-ec',
    guideLabel: 'Public-key & EC',
  },
  MAC: {
    name: 'MAC',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for message authentication codes (tag, verify, optional keygen).',
    whenToUse:
      'Write scheme S is MAC: to enforce shared key typing and Bool verification over tag outputs.',
    example: `scheme MyMAC is MAC:
  fn tag(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m xor k
  fn verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
    return (m xor k) == t`,
    guidePath: '/stdlib/symmetric-encryption',
    guideLabel: 'Symmetric encryption',
  },
  Hash: {
    name: 'Hash',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for deterministic one-way hash functions (hash).',
    whenToUse:
      'Write scheme S is Hash: to require a deterministic hash method with no randomness calls.',
    example: `scheme MyHash is Hash:
  fn hash(m: Bits(256)) -> Bits(256):
    return m`,
    guidePath: '/stdlib/hashing-and-kdf',
    guideLabel: 'Hashing & KDF',
  },
  Commitment: {
    name: 'Commitment',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for hiding/binding commitment schemes (commit, open/verify).',
    whenToUse:
      'Write scheme S is Commitment: when defining a commitment scheme with randomized commit and verification/opening.',
    example: `scheme ToyCommit is Commitment:
  fn commit(m: Bits(128), r: Bits(128)) -> Bits(128):
    return m xor r
  fn verify(c: Bits(128), m: Bits(128), r: Bits(128)) -> Bool:
    return c == (m xor r)`,
    guidePath: '/stdlib/zkp-and-commitments',
    guideLabel: 'ZKP & commitments',
  },
  Codec: {
    name: 'Codec',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind contract for invertible encoders and decoders (encode, decode).',
    whenToUse:
      'Write scheme S is Codec: to enforce round-trip consistency between encode and decode.',
    example: `scheme IdCodec is Codec:
  fn encode(x: Bits(64)) -> Bits(64):
    return x
  fn decode(y: Bits(64)) -> Bits(64):
    return y`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  BlockCipher: {
    name: 'BlockCipher',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Built-in scheme kind for keyed permutations (encrypt, decrypt). Its notions are PRP (chosen-plaintext) and SPRP (chosen-ciphertext).',
    whenToUse:
      'Write scheme S is BlockCipher: for a block cipher or Feistel network. State a security notion explicitly with claim: S is PRP or claim: S is SPRP inside a theorem.',
    example: `scheme Feistel3R is BlockCipher:
  fn encrypt(k: Int, x: Int) -> Int:
    return x xor k
  fn decrypt(k: Int, y: Int) -> Int:
    return y xor k`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },

  // ── Additional Contextual Clause & DSL Keywords (TOOL-20) ───────────────────
  cohort: {
    name: 'cohort',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Declares a named participant cohort with cardinality and corruption threshold inside a protocol.',
    whenToUse:
      'Use inside threshold or mobile-adversary protocols to declare committees such as Validators(size: 7, threshold: 2).',
    example: `protocol ThresholdCommittee:
  cohort Validators(size: 7, threshold: 2)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  on_heal: {
    name: 'on_heal',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Defines a proactive key-refresh or recovery handler invoked when a corrupted party heals.',
    whenToUse:
      'Use inside protocols with Mobile(threshold: t) threat models to model proactive secret sharing and key rotation.',
    example: `protocol ProactiveRefresh
  threat: Mobile(threshold: 2)
:
  cohort Validators(size: 7, threshold: 2)
  on_heal(v):
    sk <-$ Z_q`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  law: {
    name: 'law',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Declares an algebraic or behavioral invariant law inside a queryable stub block.',
    whenToUse:
      'Use inside stub declarations to state equations that any concrete candidate primitive must satisfy.',
    example: `stub FastHash:
  law deterministic(m): hash(m) == hash(m)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  properties: {
    name: 'properties',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Lists required security or structural properties inside a constrained stub block.',
    whenToUse:
      'Use inside stub declarations to filter stdlib candidates by capabilities such as AEAD, IND_CCA2, or CONSTANT_TIME.',
    example: `stub SecureChannel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  view: {
    name: 'view',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Specifies statefulness and interface visibility constraints inside a constrained stub block.',
    whenToUse:
      'Use inside stub declarations to constrain candidates with tags such as stateless, unkeyed, or public_nonce.',
    example: `stub SecureChannel : AEAD:
  view: [stateless, public_nonce]`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  forbid: {
    name: 'forbid',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Lists disallowed properties or primitives in a stub constraint or custom attack_model.',
    whenToUse:
      'Use in stub blocks to exclude broken classes like QUANTUM_BROKEN, or in attack_model blocks to ban specific primitives.',
    example: `stub SecureChannel : AEAD:
  forbid: [QUANTUM_BROKEN]`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  min_bits: {
    name: 'min_bits',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Sets minimum classical and quantum security bit thresholds inside a constrained stub block.',
    whenToUse:
      'Use inside stub declarations to require candidates meeting a concrete bit-security floor.',
    example: `stub SecureChannel : AEAD:
  min_bits: classical 256, quantum 128`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  synthesize: {
    name: 'synthesize',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Requests simulator synthesis in a simulator declaration header.',
    whenToUse:
      'Append by synthesize to a simulator declaration when delegating simulator construction to tooling.',
    example: `simulator SimToy for ToyProto realizing IdealFunc by synthesize`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  realizing: {
    name: 'realizing',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Links a simulator declaration to the ideal functionality realized by the protocol.',
    whenToUse:
      'Use in simulator headers: simulator SimName for Proto realizing IdealFunc:.',
    example: `simulator Sim_Echo for Echo realizing F_Echo:
  output true`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  network: {
    name: 'network',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Configures channel latency, ordering, or adversarial network parameters in a scenario.',
    whenToUse:
      'Use inside scenario blocks to document network assumptions alongside inputs and attacks.',
    example: `scenario "net_run" for Echo:
  network:
    latency = 1`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  forward: {
    name: 'forward',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Forwards an intercepted protocol message unchanged inside a scenario attack block.',
    whenToUse:
      'Use inside scenario attack hooks after capturing a transcript message with on msg(...) as cap:.',
    example: `scenario "replay" for Echo:
  attack mitm:
    on msg(from = A, round = 1) as cap:
      forward cap`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  inject: {
    name: 'inject',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Injects a forged or replayed message into a target party or round inside a scenario attack block.',
    whenToUse:
      'Pair with into (to = Party, round = r) inside attack hooks to test replay and tampering defenses.',
    example: `scenario "replay" for Echo:
  attack mitm:
    on msg(from = A, round = 2) as cap:
      inject cap into (to = B, round = 3)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  when: {
    name: 'when',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Attaches a boolean guard condition to an input handler or on_heal handler.',
    whenToUse:
      'Use after on input(...) or on_heal(...) to restrict when the handler fires.',
    example: `functionality Bounded:
  state: round_idx = 0
  on input(L, Step(x)) when round_idx < 4:
    round_idx = round_idx + 1`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  vary: {
    name: 'vary',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Specifies parameter ranges swept by bigo() inside a bench block.',
    whenToUse:
      'Pass vary = (n: 16..256) to bigo(...) to measure empirical growth across input sizes.',
    example: `bench "scaling":
  bigo(scan, vary = (n: 16..128))`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  size: {
    name: 'size',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Named cardinality parameter in protocol cohort declarations.',
    whenToUse:
      'Use in cohort Name(size: n, threshold: t) to make committee size explicit.',
    example: `protocol Committee:
  cohort Signers(size: 5, threshold: 2)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  into: {
    name: 'into',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Specifies the destination party and round for a scenario inject action.',
    whenToUse:
      'Pair with inject inside scenario attack hooks: inject cap into (to = S, round = 3).',
    example: `scenario "replay" for Echo:
  attack mitm:
    on msg(from = A, round = 1) as cap:
      inject cap into (to = B, round = 2)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  as: {
    name: 'as',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Binds an import alias, stub ideal model, or captured message name in scenario attack hooks.',
    whenToUse:
      'Use in import path as Alias, stub H : T as RandomOracle, or on msg(...) as cap:.',
    example: `stub H_ideal : Bits(*) -> Bits(256) as RandomOracle`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  max: {
    name: 'max',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Combines multiple corruption-case losses under check_bound inside a proof block.',
    whenToUse:
      'Use in check_bound max(case corrupt(A), case corrupt(B)) <= claimed_bound.',
    example: `theorem demo
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  check_bound max(case corrupt(A), case corrupt(B)) <= claimed_bound`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  threshold: {
    name: 'threshold',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Specifies the maximum corruption threshold in cohort declarations and Mobile threat models.',
    whenToUse:
      'Use in cohort Name(size: n, threshold: t) and threat: Mobile(threshold: t).',
    example: `protocol MobileMPC
  threat: Mobile(threshold: 2)
:
  cohort Nodes(size: 7, threshold: 2)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },

  // ── Remaining Contextual Keywords & Word Operators ──────────────────────────
  let: {
    name: 'let',
    kind: 'contextual',
    category: 'Control Flow',
    summary: 'Introduces an explicit local variable binding inside a block.',
    whenToUse:
      'Optional alternative to bare assignment (x = expr) when making local bindings explicit or pairing with mut.',
    example: `fn inc(x: Int) -> Int:
  let y = x + 1
  return y`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  mut: {
    name: 'mut',
    kind: 'contextual',
    category: 'Control Flow',
    summary: 'Marks a local let binding as mutable.',
    whenToUse:
      'Pair with let inside functions or loops when reassigning an accumulator variable.',
    example: `fn count_up(n: Nat) -> Nat:
  let mut acc: Nat = 0
  for i in 0..n:
    acc += i
  return acc`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  phase: {
    name: 'phase',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Groups multiple protocol rounds into a named high-level phase (e.g. setup, online).',
    whenToUse:
      'Use inside multi-phase protocols to separate preprocessing from online execution.',
    example: `protocol TwoPhase:
  phase setup:
    round 1:
      A: x <-$ Z_q`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  parties: {
    name: 'parties',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Lists the participating party identifiers in a functionality, protocol, or scenario.',
    whenToUse:
      'Declare roles once in a functionality header or assign corruption modes in a scenario.',
    example: `functionality F_Echo:
  parties: S, R`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  on: {
    name: 'on',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Introduces an event handler in functionalities, game patches, scenario attacks, or detectors.',
    whenToUse:
      'Use for on input(...), on query H(...), on recv(...), on msg(...), or detector targets (detector D on ProtoIR:).',
    example: `functionality F_Echo:
  on input(S, Send(x)):
    deliver(R, x)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  case: {
    name: 'case',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Splits a simulation or protocol proof into honest and corrupted-party cases.',
    whenToUse:
      'Use inside theorem proof blocks (case honest(...): and case corrupt(P) using Sim:).',
    example: `theorem proto_sec
  claim: Proto realizes F
proof:
  case honest(A, B):
    by egg (correctness)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  using: {
    name: 'using',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Supplies a reduction, simulator, or lemma witness to a proof step, or swaps a primitive in a call.',
    whenToUse:
      'Use in by reduce DDH(G) using Red_X, case corrupt(P) using Sim_P, or Proto(using H = SHA256).',
    example: `theorem demo
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using Red_Demo`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  with: {
    name: 'with',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Derives a modified hybrid game by applying patch clauses to an existing game.',
    whenToUse:
      'Use inside proof blocks as game H2 = H1 with: followed by replace or on query/recv clauses.',
    example: `theorem demo
  claim: Real ~= Ideal
proof:
  game H1 = Real with:
    replace H by LazyRO(H)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  replace: {
    name: 'replace',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Substitutes an oracle or expression inside a game ... with: patch block.',
    whenToUse:
      'Use inside game H2 = H1 with: to express lazy oracle sampling or simulated calls.',
    example: `theorem demo
  claim: Real ~= Ideal
proof:
  game H1 = Real with:
    replace H by LazyRO(H)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  step: {
    name: 'step',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Advances protocol execution by one round inside a scenario block.',
    whenToUse:
      'Use inside scenario blocks (step round 1) to drive multi-round simulations explicitly.',
    example: `scenario "run" for Echo:
  step round 1`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  leakage: {
    name: 'leakage',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Declares the permitted leakage interface of an ideal functionality.',
    whenToUse:
      'Use inside functionality declarations to specify what metadata (such as set sizes) the simulator may learn.',
    example: `functionality F_PSI:
  parties: S, L
  leakage: round_sizes: (Nat, Nat)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  input: {
    name: 'input',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Identifies an incoming party message event in a functionality on input(...) handler.',
    whenToUse:
      'Pair with on inside functionality declarations: on input(Party, Message):.',
    example: `functionality F_Echo:
  on input(S, Send(x)):
    deliver(R, x)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  inputs: {
    name: 'inputs',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Starts the party input assignment block inside a scenario declaration.',
    whenToUse:
      'Use inside scenario blocks to bind deterministic or sampled party inputs before stepping rounds.',
    example: `scenario "honest" for Echo:
  inputs:
    A.msg = 0x01:8`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  output: {
    name: 'output',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Emits a party or simulator final output value inside a protocol or simulator block.',
    whenToUse:
      'Use at the end of a party block or simulator to publish its local result.',
    example: `protocol Echo:
  party Bob:
    output true`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  leak: {
    name: 'leak',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Emits permitted metadata from an ideal functionality to the adversary or simulator.',
    whenToUse:
      'Call leak(...) inside functionality on input(...) handlers to document exact leakage.',
    example: `functionality F_Len:
  on input(S, Msg(m)):
    leak(len = |m|)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  deliver: {
    name: 'deliver',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Delivers an output message from an ideal functionality to a designated party.',
    whenToUse:
      'Call deliver(Party, Value) inside functionality handlers to produce party outputs.',
    example: `functionality F_Echo:
  on input(S, Send(x)):
    deliver(R, x)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  require: {
    name: 'require',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Introduces boolean constraint statements inside a zk_tx or contract declaration.',
    whenToUse:
      'Use inside zk_tx or contract blocks to specify circuit and state invariants.',
    example: `zk_tx RangeCheck(x: Field)
  private: (w: Field)
  require:
    w >= 0 and w < 1000`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  requires: {
    name: 'requires',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Declares sub-primitive properties or parameter preconditions on a protocol or theorem.',
    whenToUse:
      'Use in protocol or theorem headers to list required sub-protocol properties such as ZKP.HVZK or delta >= 1.',
    example: `theorem demo
  requires ZKP.KnowledgeSoundness, ZKP.HVZK
  claim: Real ~= Ideal`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  assuming: {
    name: 'assuming',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Declares the computational hardness assumptions relied on by a protocol or theorem.',
    whenToUse:
      'List every assumption such as DDH(G) or PRF(H) used in the proof reduction and advantage bound.',
    example: `theorem ind_cpa
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  realizes: {
    name: 'realizes',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'States that a protocol UC-realizes an ideal functionality in a header or theorem claim.',
    whenToUse:
      'Use in protocol P realizes F and claim: P realizes F for simulation-based security statements.',
    example: `theorem proto_uc
  claim: PSI_CA realizes F_PSI_CA`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  threat: {
    name: 'threat',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Specifies the adversary class, corruption mode, threshold, and idealized oracle models.',
    whenToUse:
      'Include in protocol, theorem, and stub headers to state PPT/QPT bounds and ROM/QROM/AGM assumptions.',
    example: `theorem demo
  threat malicious static (1-of-2, PPT) in ROM(H)
  claim: Real ~= Ideal`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  oracles: {
    name: 'oracles',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Binds idealized oracles (such as ROM or QROM instances) used by a protocol.',
    whenToUse:
      'Place in a protocol header to name domain-separated random oracles accessed in rounds.',
    example: `protocol FSProto
  oracles H: RandomOracle("fs/challenge")
:
  party P:
    output true`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  channels: {
    name: 'channels',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Removed protocol header clause; `channels:` is rejected. Use inline message arrows instead.',
    whenToUse:
      'Do not use `channels:`; express communication with `A -> B: expr` message arrows (recorded in PartyView and trace output).',
    example: `protocol AuthProto
:
  party A:
    output true`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  public: {
    name: 'public',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Marks public inputs or visibility clauses inside zk_tx or contract declarations.',
    whenToUse:
      'Use when distinguishing publicly visible statement inputs from private witnesses.',
    example: `zk_tx PublicDemo(x: Field)
  public: (x: Field)
  require:
    x == x`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  private: {
    name: 'private',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Declares private witness variables inside a zk_tx circuit specification.',
    whenToUse:
      'List all secret witnesses alongside public parameters in zk_tx headers.',
    example: `zk_tx Preimage(h: Field)
  private: (sk: Field)
  require:
    h == sk + 1`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  claim: {
    name: 'claim',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'States the security indistinguishability, realization, or notion claim of a theorem or lemma.',
    whenToUse:
      'Use inside theorem or lemma headers: claim: Real ~=_c Ideal, claim: Proto realizes F, or claim: S is IND_CPA.',
    example: `theorem elgamal_cpa
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  check_bound: {
    name: 'check_bound',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Checks that aggregated hop losses stay within the theorem claimed bound.',
    whenToUse:
      'Place at the end of a multi-case proof block to verify case losses against claimed_bound.',
    example: `theorem demo
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  check_bound max(case corrupt(A), case corrupt(B)) <= claimed_bound`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  by: {
    name: 'by',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Applies a proof tactic to a game hop or specifies the replacement expression in replace.',
    whenToUse:
      'Use in G0 ~> G1 by reduce DDH(G) using Red, by egg (rule), or replace H by LazyRO(H).',
    example: `theorem demo
  claim: G0 ~= G1
proof:
  G0 ~> G1 by egg (group_exp_comm)`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  loss: {
    name: 'loss',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Annotates the distinguishing advantage loss incurred by a game-hop step.',
    whenToUse:
      'Append | loss: <Expr> after a ~> hop step so oven bake tracks total reduction loss.',
    example: `theorem demo
  assuming DDH(G)
  claim: G0 ~= G1
  bound: Adv(DDH(G))
proof:
  G0 ~> G1 by reduce DDH(G) using Red | loss: Adv(DDH(G))`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  admit: {
    name: 'admit',
    kind: 'contextual',
    category: 'Proofs & Verification',
    summary: 'Explicitly marks an unfinished proof step so the theorem reports PAR-BAKED instead of failing silently.',
    whenToUse:
      'Use temporarily while developing a proof outline; replace every admit before certifying at L3.',
    example: `lemma todo
  claim: a == a
proof:
  by admit("finish algebraic rewrite")`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  declassify: {
    name: 'declassify',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Explicitly marks a secret-derived value as safe to release in information-flow analysis.',
    whenToUse:
      'Use when intentionally publishing an encrypted ciphertext, commitment, or blinded value.',
    example: `fn publish(ct: Bits(128)) -> Bits(128):
  declassify(ct)
  return ct`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  erase: {
    name: 'erase',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Marks ephemeral secret state as erased for forward-secrecy and leakage checks.',
    whenToUse:
      'Use after deriving session keys or completing a ratchet step to zeroize ephemeral secrets.',
    example: `fn ratchet(eph: Bits(256)) -> Bits(256):
  out = eph
  erase(eph)
  return out`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  discard: {
    name: 'discard',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Explicitly drops a linear value or quantum register.',
    whenToUse:
      'Use in linear-resource or quantum protocol steps when discarding an unused register intentionally.',
    example: `fn drop_val(x: Bits(64)):
  discard(x)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  apply: {
    name: 'apply',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Applies a quantum unitary gate to a qubit or quantum register.',
    whenToUse:
      'Use inside QKD and quantum-protocol definitions to apply gates such as H, X, or CNOT.',
    example: `fn prep(q: Qubit):
  apply H(q)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  ctrl: {
    name: 'ctrl',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Modifies a quantum gate application to be controlled on an ancilla qubit.',
    whenToUse:
      'Use in quantum circuits to apply controlled unitaries.',
    example: `fn entangle(c: Qubit, t: Qubit):
  apply ctrl X(c, t)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  adjoint: {
    name: 'adjoint',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Applies the conjugate-transpose inverse of a quantum unitary gate.',
    whenToUse:
      'Use in quantum protocols and QROM reductions to uncompute a unitary transform.',
    example: `fn uncompute(q: Qubit):
  apply adjoint H(q)`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  measure: {
    name: 'measure',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Measures a qubit or register in the computational basis.',
    whenToUse:
      'Use inside QKD and quantum protocols to collapse a quantum state into classical bits.',
    example: `fn read_bit(q: Qubit) -> Bool:
  b = measure(q)
  return b`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  measure_proj: {
    name: 'measure_proj',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Performs a projective quantum measurement against a specified projector or basis.',
    whenToUse:
      'Use in quantum protocols when measuring in a non-computational basis.',
    example: `fn proj(q: Qubit, basis: Nat):
  r = measure_proj(q, basis)
  return r`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  where: {
    name: 'where',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Attaches a rejection-sampling constraint or trait bound clause.',
    whenToUse:
      'Use after scenario random sampling (<-$ uniform(...) where ...) or impl headers.',
    example: `scenario "overlap" for Echo:
  inputs:
    x <-$ uniform(Set(Bits(8), 4)) where |x| == 4`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  decreases: {
    name: 'decreases',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Specifies a termination measure expression on recursive or looping functions.',
    whenToUse:
      'Attach decreases expr to a function header so static termination checks can track progress.',
    example: `fn countdown(n: Nat) -> Nat decreases n:
  if n == 0:
    return 0
  return countdown(n - 1)`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  expected_iters: {
    name: 'expected_iters',
    kind: 'contextual',
    category: 'Clauses',
    summary: 'Annotates the expected iteration bound of a probabilistic while loop.',
    whenToUse:
      'Attach (@ expected_iters(k)) to rejection-sampling while loops for complexity analysis.',
    example: `fn sample_lt(limit: Nat) -> Nat:
  ok = false
  r = 0
  while not ok (@ expected_iters(2)):
    r <-$ uniform(Bits(8))
    if int(r) < limit:
      ok = true
  return r`,
    guidePath: '/guide/02-functions-and-pipelines',
    guideLabel: 'Functions & pipelines',
  },
  expect: {
    name: 'expect',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Declares expected security or execution outcomes at the end of a scenario block.',
    whenToUse:
      'Use inside scenario blocks (expect: no_nonce_reuse, abort_on_replay(...)) to assert simulation properties.',
    example: `scenario "replay_check" for Echo:
  step round 1
  expect: no_nonce_reuse`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  attack: {
    name: 'attack',
    kind: 'contextual',
    category: 'Protocols',
    summary: 'Defines a named active adversary strategy hook inside a scenario block.',
    whenToUse:
      'Use inside scenario blocks to intercept, forward, or inject protocol messages.',
    example: `scenario "mitm" for Echo:
  attack replay_r2:
    on msg(from = A, round = 2) as cap:
      forward cap`,
    guidePath: '/guide/03-protocols-and-scenarios',
    guideLabel: 'Protocols & scenarios',
  },
  time: {
    name: 'time',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Measures execution latency of an expression inside a bench block.',
    whenToUse:
      'Use inside bench blocks: time(expr, iters = 10_000).',
    example: `bench "xor_speed":
  time(0xAA:8 xor 0x55:8, iters = 1000)`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  bigo: {
    name: 'bigo',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Sweeps input sizes inside a bench block to fit empirical asymptotic scaling.',
    whenToUse:
      'Use inside bench blocks with vary = (...) to check runtime scaling against @Cost bounds.',
    example: `bench "scaling":
  bigo(scan, vary = (n: 16..128))`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  plot: {
    name: 'plot',
    kind: 'contextual',
    category: 'Testing & Analysis',
    summary: 'Renders a benchmark series inside a bench block.',
    whenToUse:
      'Use inside bench blocks to display measured timings across swept parameter values.',
    example: `bench "series":
  plot(xs = [16, 32, 64], ys = [1, 2, 4])`,
    guidePath: '/guide/06-cryptanalysis-and-bench',
    guideLabel: 'Cryptanalysis & bench',
  },
  inter: {
    name: 'inter',
    kind: 'contextual',
    category: 'Logic & Operators',
    summary: 'Set intersection operator (also written with Unicode intersection symbol).',
    whenToUse:
      'Use between sets in protocol specifications, PSI functionalities, and comprehensions.',
    example: `common = {1, 2, 3} inter {2, 3, 4}`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  union: {
    name: 'union',
    kind: 'contextual',
    category: 'Logic & Operators',
    summary: 'Set union operator (also written with Unicode union symbol).',
    whenToUse:
      'Use between sets to combine transcripts, query tables, or participant subsets.',
    example: `all_items = {1, 2} union {2, 3}`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
  tensor: {
    name: 'tensor',
    kind: 'contextual',
    category: 'Logic & Operators',
    summary: 'Parallel or tensor composition operator for protocols, games, and quantum states.',
    whenToUse:
      'Use in proof expressions and protocol composition statements.',
    example: `composed = P tensor Q`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  after: {
    name: 'after',
    kind: 'contextual',
    category: 'Logic & Operators',
    summary: 'Sequential composition operator ordering one protocol or transform after another.',
    whenToUse:
      'Use in proof-level protocol composition expressions.',
    example: `pipeline = Phase2 after Phase1`,
    guidePath: '/guide/05-proofs-and-baking',
    guideLabel: 'Proofs & baking',
  },
  clmul: {
    name: 'clmul',
    kind: 'contextual',
    category: 'Logic & Operators',
    summary: 'Carry-less polynomial multiplication over GF(2)[x].',
    whenToUse:
      'Use in GHASH, AES-GCM, POLYVAL, and binary extension field specifications.',
    example: `prod = a clmul b`,
    guidePath: '/guide/01-syntax-and-basics',
    guideLabel: 'Syntax & basics',
  },
}

export const HARD_KEYWORDS = Object.values(KEYWORD_REFERENCE)
  .filter((k) => k.kind === 'hard')
  .map((k) => k.name)

export const CONTEXTUAL_KEYWORDS = Object.values(KEYWORD_REFERENCE)
  .filter((k) => k.kind === 'contextual')
  .map((k) => k.name)
