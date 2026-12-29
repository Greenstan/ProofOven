# ProofOven Examples

One self-contained `.oven` file per example, ordered from "crypto scripting" to
"security proofs". Every file has a header comment explaining the idea, the
commands to try, and the verdict you should expect.

| # | File | Shows | Main command | Expected |
| - | ---- | ----- | ------------ | -------- |
| 01 | [`01_using_primitives.oven`](01_using_primitives.oven) | stdlib hashes, HMAC, ChaCha20, AES-GCM, Ristretto255 | `oven test` | 5 passed |
| 02 | [`02_functions_and_pipelines.oven`](02_functions_and_pipelines.oven) | `fn`, closures, currying, `\|>`, comprehensions, recursion, higher-order Feistel | `oven test` | 5 passed |
| 03 | [`03_generating_keys.oven`](03_generating_keys.oven) | `<-$` sampling, DH/ElGamal/RSA-PSS/ML-KEM key pairs, KDF, Shamir shares | `oven test` | 6 passed |
| 04 | [`04_defining_a_primitive.oven`](04_defining_a_primitive.oven) | AES-128 from `GF(2^8)` + MDS matrix, FIPS 197 KATs | `oven test`, `oven attack --pillar sym` | 3 passed |
| 05 | [`05_defining_a_protocol.oven`](05_defining_a_protocol.oven) | two-party DH protocol, direct calls, `PartyView`s | `oven test`, `oven roast` | 2 passed |
| 06 | [`06_multi_round_protocol.oven`](06_multi_round_protocol.oven) | manual rounds (Schnorr ID) and looped `round r in 1..=n` with state + replay guard | `oven test` | 3 passed |
| 07 | [`07_defining_a_functionality.oven`](07_defining_a_functionality.oven) | `functionality` (OT, PSI-CA, stateful `when`), `protocol ... realizes F` | `oven test` | 1 passed |
| 08 | [`08_scenarios.oven`](08_scenarios.oven) | `scenario` harnesses: exact / random inputs, stepping, `expect: no_abort` | `oven roast --scenario <name>` | honest runs pass, impostor aborts |
| 09 | [`09_attacking_weak_ciphers.oven`](09_attacking_weak_ciphers.oven) | built-in cryptanalysis: Caesar, Vigenère, 2-round Feistel | `oven attack` | 🔥 BURNT (3 witnesses) |
| 10 | [`10_custom_attack_plugins.oven`](10_custom_attack_plugins.oven) | user-defined `detector` / `attack_model` plugins | `oven attack [--plugin <id>]` | 4 findings |
| 11 | [`11_writing_an_attack.oven`](11_writing_an_attack.oven) | adversaries as code: nonce reuse, two-time pad, RSA malleability | `oven test` | 3 passed |
| 12 | [`12_ind_cpa_game_elgamal.oven`](12_ind_cpa_game_elgamal.oven) | IND-CPA game proof with a **verified** DDH `reduction` + `refine` | `oven bake` | ◌ PROOFED |
| 13 | [`13_ind_cpa_prf_outline.oven`](13_ind_cpa_prf_outline.oven) | L2 proof outline: PRF reduction, bad event, birthday bound | `oven bake` | ◐ PAR-BAKED |
| 14 | [`14_simulation_based_proof.oven`](14_simulation_based_proof.oven) | real/ideal simulation proof: `simulator`s, `case corrupt(P)`, `check_bound` | `oven bake` | ◐ PAR-BAKED |
| 15 | [`15_scheme_security_notions.oven`](15_scheme_security_notions.oven) | typed `scheme X is SymEnc` contract: auto correctness property + IND-CPA check | `oven test`, `oven bake` | 🔥 BURNT (BRK-20) |
| 16 | [`16_concrete_security_and_tightness.oven`](16_concrete_security_and_tightness.oven) | multi-user hybrid loss, P-256 vs P-384, `oven estimate` | `oven bake` | ⚠ BURNT (WEAK) |
| 17 | [`17_perfect_secrecy.oven`](17_perfect_secrecy.oven) | information-theoretic `===` claims (OTP, Shamir), regime checks | `oven bake` | ◐ PAR-BAKED |
| 18 | [`18_custom_assumption.oven`](18_custom_assumption.oven) | user-declared `assumption` (Square-DH) + verified reduction | `oven bake` | ◌ PROOFED |
| 19 | [`19_symbolic_privacy_equivalence.oven`](19_symbolic_privacy_equivalence.oven) | Dolev-Yao trace equivalence with `diff(l, r)` (RFID unlinkability) | `oven attack --pillar equiv` | 1 distinguished, 1 equivalent |
| 20 | [`20_zk_circuits.oven`](20_zk_circuits.oven) | `zk_tx` statements, under-constrained circuit detection, Sigma proofs | `oven attack --pillar zk` | 3 findings |
| 21 | [`21_stubs_and_resolve.oven`](21_stubs_and_resolve.oven) | ideal `stub`s, `using` swaps, property-directed `oven resolve` | `oven test`, `oven resolve` | ChaCha20-Poly1305 |
| 22 | [`22_saffron_pke.oven`](22_saffron_pke.oven) | **Saffron**: mask-first ElGamal variant with public re-randomization, multiplicative & reciprocal homomorphism, certified IND-CPA under DDH | `oven test`, `oven bake` | 5 passed, ✓ BAKED |

## Verdict legend (`oven bake`)

`○ NO CLAIMS` nothing to prove · `◐ PAR-BAKED` valid outline with open steps ·
`◌ PROOFED` structurally checked, certificate re-checked · `⚠ BURNT (WEAK)`
proof valid but parameters too small · `🔥 BURNT` claim refuted or proof step
fails · `◔ UNDERBAKED` modelling gap · `✗ RAW` does not compile.
