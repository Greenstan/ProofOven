# 04 — Zero-Knowledge Proofs & Contracts

ProofOven supports Zero-Knowledge Proofs at **two complementary levels of abstraction**:
1. **Protocol-level `circuit` & `SigmaBullets` / `ZKP` proofs** — Fine-grained arithmetic relations, domain-separated Schnorr Sigma proofs over `Ristretto255`, homomorphic Pedersen commitments, and Bulletproofs-style inner-product arguments (IPA).
2. **High-level `zk_tx` / `contract` blocks** — Concise shielded-transaction / smart-contract syntax with `public`, `private:`, `state:`, and declarative `require:` constraints checked by the direct interpreter and the circuit analyzers.

The shipped `std.zk` namespace exposes `SigmaBullets` and the `ZKP` facade (`ZKP.prove`/`verify` map to `SigmaBullets`; `extract`/`sim_prove` provide extraction and HVZK simulation). No pairing-based SNARK or recursive-folding proving backend is bundled in this release.

Both forms pass through ProofOven's **`Picus`-style `UnderConstrainedCircuitDetector`** and **Frozen Heart Fiat-Shamir Checker**. See also [ZKP & Commitments Stdlib](../stdlib/zkp-and-commitments.md).

---

## 1. Arithmetic Circuits & `SigmaBullets` / `ZKP` Proofs

Use `@circuit` or `Circuit(In -> Out)` to define explicit relations over a prime field `F_p`, then prove and verify with the shipped `SigmaBullets`/`ZKP` Schnorr Sigma prover (or call `SigmaBullets.prove_ipa` for inner-product arguments). Domain tags bind the public statement and witness into the Fiat-Shamir transcript:

```oven

// Explicit arithmetic relation for a commitment preimage check
@circuit
fn commitment_rel(public_comm: F_p, x: F_p, r: F_p) -> Bool:
  c = Poseidon2(x || r)
  return c == public_comm

// Calling SigmaBullets.prove and SigmaBullets.verify inside a protocol or standalone function
fn prove_and_check(x: F_p, r: F_p) -> Bool:
  comm = Poseidon2(x || r)
  pi   <-$ SigmaBullets.prove("demo/preimage", comm, (x, r))
  ok   =   SigmaBullets.verify("demo/preimage", comm, pi)
  return ok
```

### Mandatory Domain Separation & Capability Enforcement

- Every `SigmaBullets.prove("tag", stmt, wit)` / `SigmaBullets.verify("tag", stmt, pi)` (and the `ZKP.*` facade) takes an explicit domain tag string (`Domain<"tag">`), preventing cross-context proof replay.
- When a security proof extracts a witness inside a simulator (`ZKP.extract(...)`), Adequacy Gate 3 requires the protocol header to declare `requires ZKP.KnowledgeSoundness`. Supplying a proof system that only guarantees plain `Soundness` fails statically with **`E_ADEQ_WEAK_PRIMITIVE`**.

---

## 2. High-Level `zk_tx` & `contract` Shielded Transactions

Writing low-level circuit constraints by hand for shielded transfers, anonymous voting, or private rollups is verbose and error-prone. ProofOven provides first-class **`zk_tx`** (and its alias **`contract`**) declarations with explicit `public` parameters, `private` witnesses, optional `state`, and declarative `require:` constraints:

```oven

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
    note.value >= 0 and note.value < 1000000
    new_commit == commit_note(new_note)
```

### What `zk_tx` Does in This Release

1. **Executable Predicate Checks:** Every predicate inside `require:` is evaluated directly by the interpreter over `F_p` values, separating `public` inputs from `private:` witness bindings. `zk_tx` does **not** currently lower to an R1CS or other SNARK constraint system, and no standalone SNARK prover backend is bundled.
2. **Direct Execution & Analysis:** You can execute `ShieldedTransfer` via `oven eval`, `oven roast`, or `oven test`, or invoke it inside a protocol; `oven attack --pillar zk` statically analyzes its constraints for under-constrained witnesses, missing range checks, and unbound publics.
3. **Zero-Drift Protocol Embedding:** A `zk_tx` can be referenced directly inside a multi-round `protocol` or audited by `oven attack` and `oven bake` without rewriting the relation twice.

---

## 3. Automated Under-Constraint & Fiat-Shamir Bug Detection

Real-world ZK vulnerabilities rarely stem from breaking the underlying pairing or polynomial commitment — they stem from **under-constrained circuits** or **weak Fiat-Shamir transcripts**.

### 3.1 `Picus`-Style `UnderConstrainedCircuitDetector` (`oven attack --pillar zk`)

A circuit is **under-constrained** if distinct witness assignments satisfy all constraints for the same public inputs (breaking determinism / uniqueness — e.g., forgetting to bind a private witness, leaving degrees of freedom in the constraint system, omitting a range check, or failing to bind a public input).

`UnderConstrainedCircuitDetector` analyzes both `zk_tx` contracts and `@circuit` functions and emits four structured diagnostic codes (see [Diagnostics Reference](../reference/diagnostics.md)):

| Diagnostic Code | Severity | Condition Detected |
| :--- | :---: | :--- |
| **`E_ZK_UNCONSTRAINED_WITNESS`** | Error | A `private:` witness variable never appears in any `require`/`verify`/`assert` constraint (synthesizes a dual-witness counterexample `w1 != w2`) |
| **`E_ZK_UNDERDETERMINED_SYSTEM`** | Error | Fewer independent constraint equations than private witness variables (`dof > 0`), leaving witness coordinates free to vary |
| **`W_ZK_MISSING_RANGE_CHECK`** | Warning | A balance/amount-like private witness participates in field arithmetic without a `<`/`<=`/`>=`/`range_check` bound (field wrap-around / inflation risk) |
| **`W_ZK_UNBOUND_PUBLIC`** | Warning | A public input parameter is not referenced in any constraint, allowing front-running or malleability of public statement fields |

```oven
// BUGGY EXAMPLE: unconstrained `secret_nonce`, under-determined system,
// un-ranged `amount`, and unbound public `root` / `recipient`
zk_tx BadWithdraw(root: Field, nullifier: Field, recipient: Field)
  private: (sk: Field, amount: Field, secret_nonce: Field)
  require:
    nullifier == Poseidon2(sk, amount + 1)

// FIXED EXAMPLE: every private witness & public input bound + explicit range checks
zk_tx SafeWithdraw(root: Field, nullifier: Field, new_commit: Field, recipient: Field)
  private: (sk: Field, amount: Field, balance: Field, path: MerklePath)
  require:
    merkle_verify(root, commit(sk, balance), path)
    nullifier == Poseidon2(sk, amount)
    new_commit == commit(balance - amount, recipient)
    amount >= 0 and amount <= balance
    balance >= 0 and balance < 1000000
```

Run the dedicated ZK pillar from the CLI (or via `oven bake`):

```bash
oven attack tests/phase03b/zk_underconstrained.oven --pillar zk
```

- **Verdict on `BadWithdraw`:** **`🔥 BURNT`** (exit code `5`) with concrete dual-witness counterexamples and repair hints for `E_ZK_UNCONSTRAINED_WITNESS`, `E_ZK_UNDERDETERMINED_SYSTEM`, `W_ZK_MISSING_RANGE_CHECK`, and `W_ZK_UNBOUND_PUBLIC`.
- **Verdict on `SafeWithdraw`:** 0 errors and 0 warnings.

### 3.2 Weak Fiat-Shamir / "Frozen Heart" Detector (`E_FS_WEAK_TRANSCRIPT`)

When turning an interactive Sigma protocol or IOP into a NIZK via `ROM`, omitting any public statement, CRS, or first-round commitment from the Fiat-Shamir hash enables forgery without knowing the witness:

```oven fragment
// BUGGY: `pk` omitted from challenge hash `c = H(A)` instead of `H("schnorr", pk, A)`
c = H(A)
```

`oven attack` / `oven bake` detects the omitted public term, synthesizes a forged transcript `(A*, c*, z*)` for a target public key without `sk`, re-executes it against `ZKP.verify` to confirm acceptance, and reports **`🔥 BURNT`** (`E_FS_WEAK_TRANSCRIPT`) with the exact repair recipe.

## Further Reading

- [Trail of Bits — Coordinated Disclosure of Frozen Heart Vulnerabilities (Weak Fiat-Shamir)](https://blog.trailofbits.com/2022/04/13/part-1-coordinated-disclosure-of-vulnerabilities-affecting-girault-bulletproofs-and-plonk/)
- [Picus — Automated Verification of Under-Constrained ZK Circuits (PLDI 2023)](https://github.com/Veridise/Picus)
- [zksecurity/zkbugs — Real-World Zero-Knowledge Circuit Exploits](https://github.com/zksecurity/zkbugs)

Next: [05 — Security Proofs & Baking](05-proofs-and-baking.md).
