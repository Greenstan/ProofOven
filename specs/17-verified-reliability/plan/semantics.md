# ProofOven Formal Semantics Specification (`plan/semantics.md`)

> **Spec 17 Phase B Deliverable:** `plan/semantics.md` (§5 item 1).
> **Mandate:** Define the computational and symbolic security models ProofOven commits to, formally enough to mechanize in `lean/ProofOven/Kernel/` and audit against reference tools (Lean 4, Tamarin `1.12.0`, ProVerif `2.05`, CryptoVerif `>= 2.10`, EasyCrypt). Models are **never** silently mixed (§1).

---

## 1. Two Explicit, Non-Mixing Security Models

Every ProofOven obligation carries an explicit model tag `M`:
- **`M = Computational(Params, OracleModel)`** where `OracleModel ∈ {Standard, ROM(H), QROM(H), AGM(G), GGM(G)}` and `AdversaryClass ∈ {PPT, QPT, Unbounded}`.
- **`M = Symbolic(EqTheory, Sessions)`** where `EqTheory ⊆ {SubtermConvergent, DH, XOR_AC, BilinearPairing, Multiset}` and `Sessions ∈ {Unbounded}` under a Dolev–Yao network adversary.

Properties outside `M` (e.g., timing side channels in `Computational`, or bit-level concrete advantage in `Symbolic`) emit **`UNKNOWN(MODEL-GAP)`**, never `PROVED` or `BURNT`.

---

## 2. Computational Model (Mechanized in `lean/ProofOven/Kernel/CoreV3*.lean`)

### 2.1 Typed Domains & Exact Runtime Semantics
Every runtime and kernel value carries its static domain end-to-end (`§2 principle 5`, closing `DEEP-SYN-02`, `DEEP-KRN-12`, `R2-LEAN-06`, `AUD-COR-43`):
- `Bool`: `{false, true}`, cardinality `2`.
- `Bits(w)` for `w >= 1`: unsigned `w`-bit vectors `Fin (2^w)` with exact masking mod `2^w` for `~`, `+`, `-`, `*`, `<<`, `>>`, `<<<`, `>>>`, `xor`, `&`, `|`, and explicit MSB-0 slicing (`Bits(0)` and `Bits(<0)` rejected statically).
- `Byte`: alias for `Bits(8)` (`Fin 256`), never silently unwrapped into signed `Int` (`AUD-EVAL-6`, `AUD-COR-43`).
- `Z(q)` for `q >= 2`: residue ring `ZMod q` (`q <= 1` rejected). Integer `+`, `-`, `*` on `Z(q)` reduce mod `q`; raw unbounded `Int` arithmetic does **not** silently coerce to `Z(q)` (`R3-PRV-06`, `R5-PRV-02`).
- `F(p)` for prime `p`, `GF(2^n, poly)` for irreducible degree-`n` polynomial `poly`: field elements carrying `(p)` or `(n, poly)` at runtime and in matrices (`DEEP-EVAL-19`, `AUD-MAT-01`).
- `GroupElem(G)` for explicitly declared group `G` (`PrimeOrderGroup(q)`, `Curve(P256|P384|Ristretto255|BLS12_381_G1|G2|GT)`): distinct sorts per group (`G1 ≠ G2 ≠ GT`, `Z_p^* ≠ PrimeOrderGroup`, `R3-PRV-07`). No group exponentiation `g^a` is rewritten via `g^(a*b)` unless `ord(g) = q_exp` (`AUD-PRV-22`).
- `Tuple(T1, ..., Tn)`, `List(T)`, `Set(T)`, `Map(K, V)`, `Struct`, `Enum`: **distinct, injective constructors** in `game_lower` and `CoreV3` (`AUD-PRV-1`, `AUD-PRV-02/03`).
- **Non-empty domain invariant:** Every sampling domain `D` in `CoreV3*` MUST satisfy `card(D) >= 1` (`CDomain.nat 0` rejected; closes `R2-LEAN-06`).

### 2.2 Sub-Distributions, Programs & Stateful Isolated Adversaries
- **Finite Sub-Distribution Monad:** `SubDist α := α → NonNegRat` with `∑_x μ(x) ≤ 1` (deficit `1 - ∑ μ(x)` represents `abort`/`⊥` probability, ensuring `assert`/`verify` failures are **never** vacuously treated as `True` — closing `DEEP-KRN-11`, `AUD-KRN-06`).
- **Total Variation Distance:** `TVD(μ, ν) := (1/2) ∑_x |μ(x) - ν(x)| ∈ [0, 1]`. For Boolean games `G0, G1 : SubDist Bool`, distinguishing advantage is `Adv(G0, G1) := |Pr[G0 = true] - Pr[G1 = true]|` (uniformly scaled on `[0, 1]` across all V3 slices, eliminating `CoreV3Hybrid.lean`'s factor-of-2 mismatch `R2-LEAN-08`).
- **State-Isolated Adversary & Oracles:**
  - An adversary `A` is a stateful interactive machine with private state `St_A` **disjoint** from challenger/game state `St_G` and independent coin tape `Coins_A` disjoint from `Coins_G` (closing `R2-LEAN-07` `AsyncUC` shared `CoinTape` and `GameIr.lean` unisolated `evalAdv`).
  - Oracles are stateful finite maps (`PRF_ideal` maintains a memoization table `T : X ⇀ Y` so repeated queries `f(0); f(0)` return the same value; `FreshSample` is valid **only** when query arguments are proved pairwise distinct — closing `R3-PRV-01`).
  - `effect_bind` commutes with independent `sample x D` **only** when `x ∉ fv(e)` and `y ∉ fv(D)` and `card(D) ≥ 1`, mechanized over a commutative probability-plus-state monad (`KI-02` part 3).

### 2.3 Games, Reductions, Advantages & Simulation
- **Game Equivalence:** `G0 === G1` means `eval(G0) = eval(G1)` (`TVD = 0`). `G0 ~=_s G1 | loss: ε` means `TVD(eval(G0), eval(G1)) ≤ ε`. `G0 ~=_c G1 | loss: ε` means for every adversary `A` in `AdversaryClass` respecting the query budget `Q`, `|Pr[A^G0 = 1] - Pr[A^G1 = 1]| ≤ ε(A, Q)`.
- **Unbounded Adversaries:** `AdversaryClass::Unbounded` forbids computational assumptions (`PRF`, `DDH`, `LWE`, etc.); only information-theoretic / statistical steps (`===`, `~=_s`) are valid (`AUD-THR-1`).
- **Reduction Soundness (Compositional Linking):** A reduction `R` from game pair `(Real, Ideal)` to assumption `(AssumpReal, AssumpIdeal)` MUST satisfy:
  1. `compose(R, AssumpReal) ≡ Real` and `compose(R, AssumpIdeal) ≡ Ideal` (linked through the **exact same** `R`, closing `R2-LEAN-03`, `DEEP-KRN-04`, `DEEP-KRN-06`, `AUD-KRN-03`);
  2. `R` accesses the assumption oracle only through its declared interface and respects query/runtime budgets;
  3. Assumption parameters match **exactly** (no wildcard omission, closing `AUD-PRV-2`), and the group/primitive satisfies the assumption's domain precondition (e.g., `PrimeOrderGroup` for `DDH`, not `Z_p^*` or pairing-symmetric groups).
- **Simulation Soundness (Real/Ideal Functionality):**
  - `Proto realizes Func` against corruption set `C` (of size `≤ t`, with `1 ≤ t < n` for threshold privacy unless explicitly `t = n`!) requires a simulator `S` that receives **only** corrupted inputs/outputs + explicit `leak(...)` from `Func` (never honest inputs), AND the **joint distribution** `(View_C(Real), Out_Honest(Real))` is within `ε` of `(S(In_C, Out_C, Leak), Out_Honest(Ideal))` (closing `DEEP-KRN-01..03`, `R2-LEAN-04`, `AUD-SIM-1/2`, `AUD-KRN-04`).
  - `AsyncUC` restricts the simulator to the adversarial port only (never wrapping the outer `(EnvIn, EnvOut)` port — closing `R2-LEAN-07`).
- **Exact Bound Algebra:**
  - Bounds live in a normalized rational-plus-symbolic semiring with **exact multiset/polynomial representation** (preserving parentheses `(a*b)^k = a^k * b^k`, nonnegative coefficients, `BigUint` exponents, and explicit `sqrt(...)` monotonicity without dropping additive terms or coefficients — closing `DEEP-LAT-04/05`, `AUD-PRV-3/4/8/46/47/48`, `AUD-BOUND-01/02`, `AUD-PRV-23/24`).
  - `negl(lambda)` NEVER absorbs fixed-denominator constants (`q/2^20`) or `2^lambda / 2^lambda`; it covers only `poly(lambda) / 2^{Ω(lambda)}`.

### 2.4 Rewrite Rules (`CryptoExpr.lean` & `proofoven-rewrite`)
- Replace unconditional `CanonicalTableValid` (which collapses all expressions via `R2-LEAN-01`) with **side-condition-guarded `GuardedRuleValid`**: every rewrite rule `r` specifies explicit typed sort constraints, non-occurrence (`x ∉ fv(e)`), distinctness (`ad1 ≠ ad2` proved semantically, not syntactically), domain-size (`card(D) ≥ 1`), key-pair / invertibility / canonical-residue preconditions.
- Eliminate the 41/152 rule drift (`R3-PRV-10`) by generating/checking **one single canonical rule table** shared by `proofoven-rewrite`, `proofoven-certcheck`, and `CryptoExpr.lean` (structural AST equality verified by CI, not name-only bijection).

---

## 3. Symbolic Model (Dolev–Yao, Delegated to Reference Engines)

- **Terms & Equational Theory:** Free term algebra over fresh nonces, keys, variables, public constants, and explicit cryptographic constructors (`senc`/`sdec`, `aenc`/`adec`, `sign`/`verify`, `hash`, `kdf`, `dh_exp`, `xor`, `pair`/`fst`/`snd`), modulo the declared equational theory `E`.
- **Network & Adversary:** Standard Dolev–Yao attacker controlling the network (intercept, drop, replay, inject, synthesize from knowledge via `E`), with unbounded concurrent sessions, persistent/linear party state, and dynamic corruption events (`RevealLtk`, `RevealEph`, `CompromiseSession`) matching the protocol's `threat:` header.
- **Trace Properties:** Secrecy (`∀ t, Secret(x)@t ∧ K(x)@t' ⇒ Compromise`), injective/non-injective agreement, replay resistance, forward secrecy, post-compromise security.
- **Equivalence Properties:** Observational / diff-equivalence (`diff(M, N)` / `choice[M, N]`) with mandatory swap-symmetry check (O12).
- **Mapping to Reference Engines:**
  - **Tamarin `1.12.0` (Primary):** ProofOven `protocol` + `state:` + `on` handlers → multiset rewrite rules (linear state facts, `Fr(~n)` nonces, `In`/`Out` network, action facts for claims & compromise) + `all-traces` security lemmas + mandatory `exists-trace` reachability/executability sanity lemmas. Never emits `last()` in restrictions (Tamarin `#917` guard).
  - **ProVerif `2.05` (Secondary on shared subterm-convergent fragment):** ProofOven `protocol` → typed applied $\pi$-calculus (`free`/`new`/`in`/`out`/`event`/`table`) + correspondence/secrecy queries + mandatory reachability queries (`query event(E)` must return `is false.` to prove non-vacuity).
  - **CryptoVerif `>= 2.10` (Optional computational cross-check):** Shared game/protocol fragment → `.cv` with explicit `param N` query budgets and standard `.cvl` macros; `Could not prove` maps strictly to `UNKNOWN(NO-PROOF)`.
  - **EasyCrypt (Optional interactive export):** `.ec` export with explicit `pWhile` modules; never used as a push-button default.
