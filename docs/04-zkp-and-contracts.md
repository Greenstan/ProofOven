# 04 — Zero-Knowledge Proofs & Contracts

ProofOven supports Zero-Knowledge Proofs at **two complementary levels of abstraction**:
1. **Protocol-level `circuit` & `ZKP.prove` / `ZKP.verify`** — Fine-grained arithmetic relations, Sigma protocols, Bulletproofs, Groth16, PLONK, and recursive folding (Nova).
2. **High-level `zk_tx` / `contract` blocks** — Concise, shielded-transaction / smart-contract syntax that automatically lowers to typed `circuit` constraints (R1CS / PLONKish) plus `ZKP.prove`/`ZKP.verify` wrappers.

Both forms pass through ProofOven's **`Picus`-style Under-Constrained Circuit Detector** (`cvc5` `QF_FF`) and **Frozen Heart Fiat-Shamir Checker**.

---

## 1. Arithmetic Circuits & `ZKP.prove` / `ZKP.verify`

Use `Circuit(In -> Out)` or `scheme Relation` to define explicit arithmetic constraint systems over a prime field `F_p`, then invoke any compatible proving backend (`SigmaBullets`, `Groth16`, `PLONK`, `FRI`):

```oven
import std.hash.Poseidon2
import std.zk.{PLONK, SigmaBullets}

// Explicit arithmetic relation for a Pedersen-style preimage & range check
fn commitment_rel(public_comm: F_p, x: F_p, r: F_p) -> Bool:
  c = Poseidon2(x || r)
  return c == public_comm

// Calling ZKP.prove and ZKP.verify inside a protocol or standalone function
fn prove_and_check(x: F_p, r: F_p) -> Bool:
  comm = Poseidon2(x || r)
  pi   <-$ PLONK.prove("demo/preimage", comm, (x, r))
  ok   =   PLONK.verify("demo/preimage", comm, pi)
  return ok
```

### Mandatory Domain Separation & Capability Enforcement

- Every `ZKP.prove("tag", stmt, wit)` and `ZKP.verify("tag", stmt, pi)` takes an explicit domain tag string (`Domain<"tag">`), preventing cross-context proof replay.
- When a security proof extracts a witness inside a simulator (`ZKP.extract(pi)`), Adequacy Gate 3 requires the protocol header to declare `requires ZKP.KnowledgeSoundness`. Supplying a proof system that only guarantees plain `Soundness` fails statically with **`E_ADEQ_WEAK_PRIMITIVE`**.

---

## 2. High-Level `zk_tx` & `contract` Shielded Transactions

Writing R1CS constraints by hand for shielded transfers, anonymous voting, or private rollups is verbose and error-prone. ProofOven provides first-class **`zk_tx`** (and its alias **`contract`**) declarations with explicit `public` parameters, `private` witnesses, optional `state`, and declarative `require:` constraints:

```oven
import std.hash.Poseidon2

struct Note:
  value:     F_p
  recipient: F_p
  nonce:     F_p

struct MerklePath:
  siblings: F_p[32]
  indices:  Bits(32)

fn commit_note(note: Note) -> F_p:
  Poseidon2(note.value || note.recipient || note.nonce)

fn merkle_verify(root: F_p, leaf: F_p, path: MerklePath) -> Bool:
  cur = leaf
  for i in 0..32:
    if path.indices[i] == 0:
      cur = Poseidon2(cur || path.siblings[i])
    else:
      cur = Poseidon2(path.siblings[i] || cur)
  return cur == root

zk_tx ShieldedTransfer(root: F_p, nullifier: F_p, new_commit: F_p)
  private: (sk: F_p, note: Note, new_note: Note, path: MerklePath)
  state:   nullifier_set = empty_set
  require:
    merkle_verify(root, commit_note(note), path)
    nullifier == Poseidon2(sk || note.nonce)
    not (nullifier in nullifier_set)
    note.value == new_note.value
    new_commit == commit_note(new_note)
```

### What `zk_tx` Compiles To

1. **Constraint System (R1CS / PLONKish):** Every predicate inside `require:` is lowered into deterministic field constraints over `F_p`, splitting public inputs from `private:` witness wires.
2. **Executable Prover & Verifier:** You can execute `ShieldedTransfer` directly via `oven eval`, `oven roast`, or `oven test`, or compile it into a standalone prover/verifier CLI binary via `oven cook --to bin --entry ShieldedTransfer`.
3. **Zero-Drift Protocol Embedding:** A `zk_tx` can be invoked directly inside a multi-round `protocol` or audited by `oven attack` and `oven bake` without rewriting the relation twice.

---

## 3. Automated Under-Constraint & Fiat-Shamir Bug Detection

Real-world ZK vulnerabilities rarely stem from breaking the underlying pairing or polynomial commitment—they stem from **under-constrained circuits** or **weak Fiat-Shamir transcripts**.

### 3.1 `Picus`-Style Under-Constrained Circuit Detector (`E_ZK_UNDERCONSTRAINED`)

A circuit is **under-constrained** if two distinct witness assignments satisfy all constraints for the same public inputs (breaking determinism / uniqueness, e.g., forgetting a range check or omitting a boolean constraint `b * (1 - b) == 0`).

```oven
// BUGGY EXAMPLE: `out` is not uniquely constrained when `x == 0`
zk_tx BrokenIsZero(x: F_p, out: F_p)
  private: (inv: F_p)
  require:
    x * out == 0
    // Missing: out == 1 - x * inv !
```

Running `oven attack broken_is_zero.oven --pillar proto` (or `oven bake`) invokes the `cvc5` `QF_FF` finite-field SMT solver to search for witness collisions `(w1, w2)` with `w1 != w2` under identical public inputs:
- **Verdict:** **`🔥 BURNT`** (`E_ZK_UNDERCONSTRAINED`, exit code `5`)
- **Witness:** Emits a concrete, re-executed pair `(x = 0, out = 0)` vs. `(x = 0, out = 1)` that both pass `require:`.

### 3.2 Weak Fiat-Shamir / "Frozen Heart" Detector (`E_FS_WEAK_TRANSCRIPT`)

When turning an interactive Sigma protocol or IOP into a NIZK via `ROM`, omitting any public statement, CRS, or first-round commitment from the Fiat-Shamir hash enables forgery without knowing the witness:

```oven
// BUGGY: `pk` omitted from challenge hash `c = H(A)` instead of `H("schnorr", pk, A)`
c = H(A)
```

`oven attack` / `oven bake` detects the omitted public term, synthesizes a forged transcript `(A*, c*, z*)` for a target public key without `sk`, re-executes it against `ZKP.verify` to confirm acceptance, and reports **`🔥 BURNT`** (`E_FS_WEAK_TRANSCRIPT`) with the exact repair recipe.

Next: [05 — Security Proofs & Baking](05-proofs-and-baking.md).
