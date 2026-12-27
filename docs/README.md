# ProofOven Documentation

Welcome to **ProofOven**—a keyboard-first, Turing-complete cryptographic programming language (`.oven`), multi-party simulator, cryptanalysis workbench, and Lean 4-certified security prover.

Write a cipher, mathematical utility, ZKP contract, or multi-round interactive protocol **once** in clean ASCII math notation, then:
- **Execute & debug** (`oven eval`, `oven repl`, `oven roast`, `oven sweep`, `oven trace`)
- **Test & benchmark** (`oven test`, `oven bench`, `oven bigo`)
- **Attack & falsify** (`oven attack` / `oven burn`)
- **Prove security & size parameters** (`oven bake`, `oven estimate`)
- **Export camera-ready LaTeX, native CLI binaries, Lean 4, or Rust** (`oven cook --to latex|bin|lean|rust`)

---

## Documentation Index

| # | Guide | What You Will Learn |
| :-: | :--- | :--- |
| **01** | [Syntax & Basics](01-syntax-and-basics.md) | Indentation vs `{}` blocks, 26 hard keywords + contextual `field`, keyboard-first ASCII + LSP math prettification, `hex"..."` byte literals, pipe `\|>` & compound assignments (`xor=`, `+=`, `<<=`), operator precedence (`^` vs `xor` vs `\|\|`), width-aware `Byte`, Turing-complete control flow, 1D/2D comprehensions & slicing |
| **02** | [Functions & Standard Library](02-functions-and-stdlib.md) | `fn`, normal & curried arrow functions (`=>`), direct calls in `oven eval` / `oven repl`, first-class `GF(2^n, poly)`, `Z(n)` modular rings, `Matrix(F, ...)`, elementwise `xor`, `chunks`/`reshape`/`flatten`/`rotl`/`.map(f)`, and standalone stdlib (`std.math`, `std.ec`, `std.bytes`, `std.text`, `std.dist`, `std.linalg`, `std.poly`, sandboxed `std.io`) |
| **03** | [Protocols & Scenarios](03-protocols-and-scenarios.md) | `functionality`, manual (`round 1:`) & looped (`round r in 1..=delta:`) multi-round `protocol`s, inline `L -> S:` arrows, reactive `on` triggers, `PartyView` logging, `print`/`log`/`assert`, `stub`/`using` swaps, `scenario` inputs (`=`, `<-$`, `where`, `<- gen(r)`, `coins(...)`) |
| **04** | [Zero-Knowledge Proofs & Contracts](04-zkp-and-contracts.md) | `circuit`, `ZKP.prove`/`ZKP.verify`, high-level `zk_tx` / `contract` shielded transaction proofs, R1CS/PLONK lowering, and automated under-constraint & Frozen Heart detection |
| **05** | [Security Proofs & Baking](05-proofs-and-baking.md) | Progressive L0–L3 rigor, `lemma`, `theorem`, incremental `game H2 = H1 with:` diffs, multi-case `proof` (`honest`/`corrupt`), `~>` hop chains with `\| loss:`, `refine`, Model Adequacy Gates 1–5, and `oven bake` verdicts (`✓ BAKED` through `🔥 BURNT`) |
| **06** | [Cryptanalysis & Benchmarking](06-cryptanalysis-and-benchmarking.md) | `oven attack`/`burn`, Epistemic Horizon Receipts, user-defined `detector`/`attack_model`, inline `test` & `property` blocks, in-code `bench` (`time`/`bigo`/`plot`), `oven bigo`, and optional GPU offload (`--device`, `@device(gpu)`) |
| **07** | [CLI & Cooking Deliverables](07-cli-and-cooking.md) | Complete `oven` CLI reference (`roast`, `eval`, `repl`, `bake`, `cook --to latex\|bin\|lean\|rust`, `sweep`, `trace`, `bigo`, `bench`, `test`, `diff`, `lsp`, `doctor`) |

### Architecture, Editors & Design References

- [Architecture Overview](architecture.md) — Core design principles, reactive packages, 4-representation primitive contract, 3-layer verification pipeline, and memory-safety runtime architecture
- [Runtime & Safety-First Optimization Plan](../specs/06-rust-runtime-and-integrations/plan.md#25-safety-first-vm-native-codegen--optional-jit-optimization-plan) — Staged safe VM (`#![forbid(unsafe_code)]`), native Rust transpilation, isolated Cranelift JIT boundaries, and leak/UB verification gates
- [Editor & Git Syntax Highlighting](../editors/) — VS Code extension, Neovim syntax/filetype support, and Git (`bat`/`git-delta` + `.gitattributes` for GitHub)
- [Alternatives & Landscape](alternatives.md) — Detailed comparison against EasyCrypt, SSProve, VCVio, Cryptol, CryptoVerif, Tamarin, CLAASP, and Jasmin/HACL\*
- [Case Study: I-PSI-CA Proof Audit](case-study-i-psi-ca.md) — How ProofOven catches stateful single-round collapses, dropped advantage terms, and Appendix A reduction bugs

---

## 5-Minute Quickstart

### 1. Write & Run a Classical Cipher (Caesar)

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

Run it directly—no `main` or `scenario` boilerplate needed:

```bash
oven test caesar.oven
oven eval caesar.oven 'Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3))'
# => "KHOOR"
oven attack caesar.oven --pillar sym
# => 🔥 BURNT: 26-key exhaustive & frequency key-recovery witness
```

### 2. Standalone Crypto Math (CRT & Elliptic Curves — Zero `protocol` Wrapper)

ProofOven works directly as a high-speed cryptographic calculator and scripting language:

```oven
import std.math.{crt, egcd, mod_inv, is_prime}
import std.ec.P256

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

### 3. Multi-Round Reactive Protocol (`I-PSI-CA-E`) — Roast, Bake, and Cook

Model a multi-round protocol with inline party arrows (`L -> S:`), run seeded simulations, verify its malicious-security proof, and export Overleaf-ready LaTeX:

```oven
level L2
import std.pk.ElGamal, std.zk.SigmaBullets, std.oracle.ROM
import std.assump.{DDH, DLOG}

module IPSICA_Quick(secparam lambda = 128, delta = 4, m_max = 64):
  algebra G : PrimeOrderGroup(lambda)
  type Elem = Bits(256)

  functionality F_I_PSI_CA:
    parties: S, L
    state:   gamma = empty_set, round_idx = 0
    leakage: round_sizes: (Nat, Nat)

    on input(S, InitSet(Y)):
      gamma = Y
      leak(round_sizes = (|Y|, 0))

    on input(L, RoundUpdate(X_r)) when round_idx < delta:
      round_idx = round_idx + 1
      deliver(L, RoundCard(round_idx, |X_r inter gamma|))

  protocol I_PSI_CA_E(ZKP: SigmaBullets)
    realizes F_I_PSI_CA
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT)
    oracles  H: ROM("ipsica/w")
  :
    enc = ElGamal.ThresholdExp(G, 2-of-2)
    state: last_round = 0, acc = enc.zero()

    round r in 1..=delta:
      L: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
         pi_L       <-$ ZKP.prove("ipsica/l", (r, C_r), wit)
      L -> S: (r, C_r, pi_L)

      S: verify r == last_round + 1                    else abort("replay")
         verify ZKP.verify("ipsica/l", (r, C_r), pi_L) else abort("bad_zkp_l")
         w = H(r, C_r)
         acc = enc.hom_add(acc, enc.rerand_mul(pk, C_r, w))
         last_round = r
         (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, acc)
      S -> L: (r, d_r, pi_S)

      L: verify ZKP.verify("ipsica/s", (r, d_r), pi_S) else abort("bad_zkp_s")
         output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, m_max))
```

Run the full workflow from the terminal:

```bash
oven roast ipsica_e.oven --seed 0xC0FFEE       # Execute & inspect per-party views
oven bigo  ipsica_e.oven --empirical           # Check O(delta * |X|) scaling
oven bake  ipsica_e.oven --level L3            # Prove security (✓ BAKED / 🔥 BURNT)
oven cook  ipsica_e.oven --to latex --out tex/ # Export zero-drift cryptocode LaTeX
oven cook  ipsica_e.oven --to bin --entry I_PSI_CA_E --out ./ipsica-cli
```

---

## Next Steps

- New to `.oven`? Start with [01 — Syntax & Basics](01-syntax-and-basics.md).
- Building standalone algorithms, ciphers, or math experiments? Read [02 — Functions & Standard Library](02-functions-and-stdlib.md).
- Designing interactive protocols or auditing papers? Jump to [03 — Protocols & Scenarios](03-protocols-and-scenarios.md) and [05 — Security Proofs & Baking](05-proofs-and-baking.md).
