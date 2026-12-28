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
    summary: 'Bitwise exclusive-OR (also written ^^; prettified as ⊕ in LSP and \\oplus in LaTeX).',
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
    summary: 'Declares an abstract cryptographic scheme interface (e.g., AEAD, KEM, Signature).',
    whenToUse:
      'Use to specify the contract (keygen, enc, dec, or prove/verify) that concrete implementations satisfy.',
    example: `scheme SymmetricEnc:
  fn enc(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m xor k
  fn dec(k: Bits(128), c: Bits(128)) -> Bits(128):
    return c xor k`,
    guidePath: '/guide/04-zkp-and-contracts',
    guideLabel: 'ZKP & contracts',
  },
  impl: {
    name: 'impl',
    kind: 'contextual',
    category: 'Declarations',
    summary: 'Attaches methods or implements a scheme interface for a concrete type.',
    whenToUse:
      'Pair with scheme or struct to organize scheme algorithms or concrete instantiations of an abstract interface.',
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
    example: `detector NoWeakSecParam:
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
    example: `attack_model CustomAudit:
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
    category: 'Proofs & Verification',
    summary: 'Provides the sequence of game hops, reductions, or tactics discharging a theorem or lemma.',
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
  params:  G = Curve.P256`,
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
      'Import std.lattice.Lattice to construct exact integer bases, q-ary/NTRU/knapsack/Kannan/HNP lattices, run LLL/BKZ reduction, check HNF equality (L1 == L2) or membership (v in L), solve SVP/CVP, or draw Klein/GPV discrete Gaussian samples.',
    example: `import std.lattice.Lattice

L = Lattice([[1, 1, 1], [-1, 0, 2], [3, 5, 6]])
(L_red, U) = L.lll_with_transform()
assert(L == L_red and U * L.basis == L_red.basis)
assert(L_red.basis[0] in L)`,
    guidePath: '/stdlib/lattices',
    guideLabel: 'Lattices & Reduction',
  },
}

export const HARD_KEYWORDS = Object.values(KEYWORD_REFERENCE)
  .filter((k) => k.kind === 'hard')
  .map((k) => k.name)

export const CONTEXTUAL_KEYWORDS = Object.values(KEYWORD_REFERENCE)
  .filter((k) => k.kind === 'contextual')
  .map((k) => k.name)
