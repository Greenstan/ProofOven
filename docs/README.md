# ProofOven Documentation

**ProofOven** is a keyboard-first, Turing-complete cryptographic programming language (`.oven`), multi-party simulator, cryptanalysis engine, and Lean 4-certified security prover.

Write a cipher, mathematical utility, ZKP contract, or multi-round interactive protocol **once** in plain ASCII math notation, then:
- **Execute & debug**: `oven eval`, `oven repl`, `oven roast`, `oven sweep`, `oven trace`
- **Test & benchmark**: `oven test`, `oven bench`, `oven bigo`
- **Attack & falsify**: `oven attack` / `oven burn`
- **Prove security & size parameters**: `oven bake`, `oven estimate`
- **Export LaTeX, native CLI binaries, Lean 4, or Rust**: `oven cook --to latex|bin|lean|rust`

---

## Modular 4-Track Documentation Map

### Track 1: Language, Protocols & Proofs (`guide/`)

| # | Document | What You Will Learn |
| :-: | :--- | :--- |
| **01** | [Syntax & Basics](guide/01-syntax-and-basics.md) | Indentation vs `{}` blocks, 26 hard keywords + contextual `field`, keyboard-first ASCII + LSP prettification, `hex"..."`, operator precedence (`^` vs `xor` vs `\|\|`), width-aware `Byte`, Turing-complete control flow, comprehensions & slicing |
| **02** | [Functions & Pipelines](guide/02-functions-and-pipelines.md) | `fn`, normal & curried arrow closures (`=>`), dataflow pipes (`\|>`), auto-broadcasting `.map(f)`, and zero-boilerplate `oven eval` / `oven repl` |
| **03** | [Protocols & Scenarios](guide/03-protocols-and-scenarios.md) | `functionality`, manual (`round 1:`) & looped (`round r in 1..=delta:`) multi-round `protocol`s (Schnorr, PSI, PSI-CA, PSI-SUM), inline `A -> B:` arrows, `PartyView` logging, `stub`/`using` swaps, and `scenario` harnesses |
| **04** | [Zero-Knowledge Proofs & Contracts](guide/04-zkp-and-contracts.md) | Arithmetic `circuit`s, `ZKP.prove`/`ZKP.verify`, high-level `zk_tx` / `contract` shielded transactions, `UnderConstrainedCircuitDetector`, and Frozen Heart checks |
| **05** | [Security Proofs & Baking](guide/05-proofs-and-baking.md) | Progressive L0–L3 rigor, `lemma`, `theorem`, incremental `game H2 = H1 with:` diffs, `~>` hop chains, Adequacy Gates 1–6, `Owl` info-flow pre-pass, CEGIS simulator synthesis, Lean 4 `PRHL` & ecosystem bridges |
| **06** | [Cryptanalysis & Benchmarking](guide/06-cryptanalysis-and-bench.md) | `oven attack`/`burn`, pure-Rust `proofoven-solver` (CDCL/LRAT/`QF_BV`), `ConcurrentRosDetector`, custom `detector`/`attack_model` plugins, `test`/`property`, `bench`/`oven bigo`, sweeps, and GPU offload |

### Track 2: Standard Library & Security Profiles (`stdlib/`)

Every primitive in `stdlib/` carries a **Security & Industry Profile Card** (status, assumptions, classical/quantum bit-security, standards, attacks/pitfalls, ProofOven diagnostics, and replacements) plus API signatures and a runnable ASCII `.oven` example.

- **[Stdlib Landing & Master Security Matrix](stdlib/README.md)**: Security classification and import map
- [Math & Algebra](stdlib/math-and-algebra.md): `std.math`, `GF(2^n)`, `Z(n)`, `std.linalg`, `std.poly` (`ntt`/`intt`), Set operations (`-`, `<=`, `xor`, `inter`, `union`)
- [Bytes & Codecs](stdlib/bytes-and-codecs.md): `std.bytes`, `std.text`, `hex"..."`, `chunks`/`flatten`/`rotl`, sandboxed `std.io`
- [Distributions & RNG](stdlib/distributions-and-rng.md): `std.dist`, `ChaCha20Rng`, `--seed os` / `OsRng`
- [Hashing & MACs](stdlib/hashing-and-macs.md): `SHA256`, `SHA3_256`, `BLAKE3`, `HMAC_SHA256`, `merkle_root`, `Poseidon2`, `ROM`
- [Symmetric Encryption](stdlib/symmetric-encryption.md): `AES128`, `AES_GCM`, `ChaCha20`, `ChaCha20_Poly1305`, `AES_CMAC`, `AES_CFB`/`OFB`/`CTR`, `SPECK`, `Ascon`, `OTP`
- [Public-Key & Elliptic Curves](stdlib/public-key-and-ec.md): `P256`, `Ristretto255`, `BLS12_381`, `batch_ec_mul`, `ElGamal`, `RSA_OAEP`, `RSA_PSS`, `Rabin`, `GoldwasserMicali`, `Paillier`, `goldreich_levin_bit`
- [Post-Quantum Cryptography](stdlib/post-quantum.md): `MLKEM` (512/768/1024), `LWE`/`MLWE` (+ planned `ML-DSA`, `SLH-DSA`)
- [MPC, 2PC & Garbling](stdlib/mpc-2pc-and-garbling.md): Shamir SS, OT, PSI, PSI-CA, PSI-SUM, Garbled Circuits
- [ZKP & Commitments](stdlib/zkp-and-commitments.md): `SigmaBullets`, Pedersen, Fiat-Shamir, `zk_tx`
- [Advanced & Frontier (`std.adv.*`)](stdlib/advanced-encryption-and-obfuscation.md): `TraitorTracing`, `BroadcastEnc`, `IPFE`, `ABE`, `PuncturedPRF`, `iO`, `VDF`, `TLP`, `FROST`, `AdaptorSig`, `PathORAM`
- [Classical & Legacy Schemes](stdlib/classical-and-legacy.md): `std.classical.*` & `std.legacy.*` (broken/deprecated schemes and compiler guardrails)
- [Hardness Assumptions](stdlib/assumptions.md): `std.assump` (`DDH`, `DLOG`, `IND-CPA`, `ZK`, `KS`, `LWE`/`MLWE`/`SIS`, `iO`)

### Track 3: CLI, Pantry & Editors (`cli/`)

- [CLI Commands Reference](cli/commands.md): `roast`, `eval`, `repl`, `bake`, `cook`, `attack`, `estimate`, `diff`, `trace`, `bigo`, `sweep`, `test`, `bench`, `workers`
- [Pantry & Kitchen Manifests](cli/pantry-and-kitchen.md): `oven pantry`, `ProofOven.kitchen`, `proofoven.lock`, and optional Tier-2 `@pack/*` packs
- [Editors & LSP](cli/editors-and-lsp.md): VS Code, Neovim, Git/GitHub highlighting, and `oven lsp`

### Track 4: Architecture, Diagnostics & Case Studies (`reference/`)

- [Architecture Overview](reference/architecture.md): 16-crate workspace (incl. `proofoven-engines` and `proofoven-pipeline`), reactive packages, 4-representation primitive contract, 3-layer verification pipeline, and `#![forbid(unsafe_code)]` runtime
- [Scope & Guarantees](reference/scope-and-guarantees.md): Post-Spec-17 proof coverage, V3 semantic kernel boundaries, fail-closed tactics, and known residual gaps
- [Verdicts & Output](reference/verdicts-and-output.md): Verdict lattice, claim provenance tags, exit codes, JSON/SARIF invariants, and `bake` semantics
- [Engines & Trust](reference/engines-and-trust.md): `proofoven-engines` trust tiers (`KERNEL`, `REFERENCE`, `EXPERIMENTAL`, `SHADOW`), GPL subprocess isolation, and promotion criteria
- [Alternatives & Landscape](reference/alternatives.md): Comparison against VCVio, EasyCrypt, SSProve, Cryptol, CryptoVerif, Tamarin, and Jasmin/HACL\*
- [Diagnostics Reference](reference/diagnostics.md): Index of `E_*`, `W_*` (including `W_BROKEN_PRIMITIVE` and `W_LEGACY_PRIMITIVE`), and `BRK-*` cryptanalysis codes
- [Case Study: Multi-Round PSI-CA Proof Audit](reference/case-study-psi-ca.md): How ProofOven catches stateful single-round collapses, dropped advantage terms, and broken guessing reductions
- [Acknowledgments & Attribution](reference/acknowledgments.md): Four-tier dependency and attribution boundary with upstream links for every library, solver, and research project

---

## Installation & Setup

### Option 1: Try in Your Browser (Zero Install)

Open the interactive [Playground](/playground) to run `check`, `roast`, `attack`, `bake` (L0–L2), `estimate`, and `cook --to latex` directly in your browser via WebAssembly.

### Option 2: Install `oven` from Source (Rust)

**Prerequisites:** Rust toolchain (`rustup` / `cargo`, latest stable) and `git`.

```bash
git clone https://github.com/Greenstan/ProofOven.git
cd ProofOven
cargo install --path compiler/crates/proofoven-cli --locked
```

This installs the canonical `oven` binary into `~/.cargo/bin`. If you want the historical `proofoven` command name, add a symlink alias (`ln -s "$(command -v oven)" ~/.cargo/bin/proofoven`). Verify your installation:

```bash
oven --help
oven doctor
```

> **Alternative (without installing globally):** Build in place with `cargo build --release --manifest-path compiler/Cargo.toml` and invoke `./compiler/target/release/oven`.

### Optional Toolchains

The core Rust runtime, VM, prover (L0–L2), pure-core `proofoven-pipeline`, SAT/LLL cryptanalysis engines, security estimators, and LaTeX exporter work out of the box with zero external dependencies. External protocol and SMT adapters live behind subprocess isolation in `proofoven-engines` (no silent fallback when reference binaries are absent). Install these only when you need them:

| Tool | Purpose | Setup |
| :--- | :--- | :--- |
| **Lean 4 (`v4.16.0`)** | Live **L3** kernel certificate verification (`oven bake --level L3 --certify-lean` / `--certify-both`) | Install [`elan`](https://github.com/leanprover/elan), then run `cd lean && lake build` (`lean/lean-toolchain` pins `leanprover/lean4:v4.16.0`) |
| **Tamarin `1.12.0` + Maude `3.5.1`** | Default `REFERENCE` symbolic Dolev–Yao protocol verifier via `proofoven-engines` *(GPL-3.0, optional external subprocess — never bundled or linked)* | Install user-level binaries into `~/.local/bin/` with a `MAUDE_LIB` wrapper for `maude` (see `specs/17-verified-reliability/plan/toolchain.md`) |
| **ProVerif `2.05`** | Secondary `REFERENCE` symbolic Dolev–Yao cross-check via `proofoven-engines` *(GPL-2.0+, optional external subprocess — never bundled or linked)* | Build user-level via `opam` (OCaml `4.14.2`) into `~/.local/bin/` (see `specs/17-verified-reliability/plan/toolchain.md`) |
| **Z3 (`5.5.0`) / cvc5** | External SMT checks (`QF_BV`, `QF_LRA`, `QF_UFLIA` via `proofoven-engines`; `cvc5` optional) | Install via your OS package manager (`z3`, `cvc5`) or `oven pantry install @pack/smt` |
| **Tectonic / TeX Live** | Local PDF compilation of `oven cook --to latex` output | Install `tectonic` or TeX Live with the `cryptocode` package |

### Editor Setup (VS Code)

Link the bundled `.oven` / `.kitchen` syntax highlighting and icon extension:

```bash
ln -s "$(pwd)/editors/vscode" ~/.vscode/extensions/greenstan.proofoven-0.1.0
```

Restart VS Code. See [Editors, Highlighting & LSP](cli/editors-and-lsp.md) for Neovim, `bat`/`git-delta`, and `oven lsp` setup.

---

## 5-Minute Quickstart

### 1. Write & Attack a Classical Cipher (Caesar)

Create `caesar.oven` using 100% plain keyboard ASCII:

```oven
import std.text.Alpha26

fn shift_char(c: Z_26, k: Z_26) -> Z_26:
  (c + k) % 26

fn caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  [ shift_char(c, k) | c in pt ]

fn caesar_dec(ct: Z_26[*], k: Z_26) -> Z_26[*]:
  [ (c - k + 26) % 26 | c in ct ]

test "Caesar round-trip":
  pt = Alpha26("HELLO")
  ct = caesar_enc(pt, 3)
  assert(Alpha26.decode(ct) == "KHOOR", "expected KHOOR")
  assert(caesar_dec(ct, 3) == pt, "decrypt mismatch")
```

Run it directly; no `main` or `scenario` boilerplate is needed:

```bash
oven test caesar.oven
oven eval caesar.oven 'Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3))'
# => "KHOOR"
oven attack caesar.oven --pillar sym
# => 🔥 BURNT (BRK-19): 26-key exhaustive & frequency key-recovery witness
```

### 2. Standalone Crypto Math (CRT & Elliptic Curves)

ProofOven also works as a cryptographic calculator and scripting language:

```oven
import std.math.{crt, egcd, mod_inv, is_prime}

fn demo_math():
  x = crt([2, 3, 2], [3, 5, 7])
  assert(x == 23, "CRT solution should be 23")

  (g, s, t) = egcd(240, 46)
  assert(g == 2 and 240 * s + 46 * t == 2)

  inv = mod_inv(17, 3120)
  assert((17 * inv) % 3120 == 1)
  assert(is_prime(65537))

  sk <-$ P256.Scalar
  pk = P256.G * sk
  print("pk =", pk)
```

```bash
oven roast math_demo.oven
oven repl math_demo.oven
```

### 3. Interactive Protocols: Schnorr ID & Standard DH-Based PSI-CA

Model a 3-move Schnorr identification protocol or a Private Set Intersection Cardinality (PSI-CA) protocol using inline party arrows (`A -> B:`), simulate it, verify its security proof, and export cryptocode LaTeX:

```oven
level L2
import std.oracle.RandomOracle
import std.assump.{DDH, DLOG}

module PSICA_Quick(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)
  type Elem = Bits(256)

  functionality F_PSI_CA:
    parties: C, S
    leakage: sizes: (Nat, Nat)

    on input(S, ServerSet(Y)):
      leak(sizes = (|Y|, 0))

    on input(C, ClientSet(X)):
      leak(sizes = (|Y|, |X|))
      deliver(C, Card(|X inter Y|))

  protocol DH_PSI_CA
    realizes F_PSI_CA
    assuming DDH(G)
    threat   semi-honest (1-of-2, PPT)
    oracles  H: RandomOracle("psica/h2g")
  :
    round 1:
      C: a <-$ Z_q
         A_set = [ H(x)^a | x in X ]
      C -> S: A_set

    round 2:
      S: b <-$ Z_q
         B_set  = shuffle([ u^b | u in A_set ])
         S_tags = shuffle([ H(y)^b | y in Y ])
      S -> C: (B_set, S_tags)

    round 3:
      C: S_double = { t^a | t in S_tags }
         B_double = { v | v in B_set }
         output Card(|B_double inter S_double|)
```

Run the full workflow from the terminal:

```bash
oven roast psi_ca.oven --seed 0xC0FFEE       # Execute & inspect per-party views
oven bigo  psi_ca.oven --empirical           # Check O(|X| + |Y|) scaling
oven bake  psi_ca.oven --level L3            # Prove security (✓ BAKED / 🔥 BURNT)
oven cook  psi_ca.oven --to latex --out tex/ # Export zero-drift cryptocode LaTeX
oven cook  psi_ca.oven --to bin --entry DH_PSI_CA --out ./psi-ca-cli
```

---

## Next Steps

- New to `.oven`? Start with [01: Syntax & Basics](guide/01-syntax-and-basics.md).
- Looking up a primitive's security status, bit-security, or API? Jump to the [Stdlib Master Security Matrix](stdlib/README.md).
- Need CLI flags, `ProofOven.kitchen`, or editor setup? See [CLI Commands](cli/commands.md) and [Editors & LSP](cli/editors-and-lsp.md).
