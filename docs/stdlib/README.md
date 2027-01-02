# ProofOven Standard Library & Master Security Matrix

Every primitive, utility, and protocol in ProofOven's standard library is documented with a standardized **Security & Industry Profile Card** covering its security classification, hardness assumptions, concrete classical & quantum bit-security, real-world standards, known attacks/pitfalls, ProofOven diagnostics, and recommended migration targets, followed by exact `API & Signatures` and a runnable 100%-ASCII `.oven` example.

> **2-Layer Hybrid `#![forbid(unsafe_code)]` Stdlib & Resolver Catalog (`STD-21`):** ProofOven's runtime stdlib provides 57 live `runtime_backed: true` registry primitives (including pure-Rust `P384`, `BLS12_381` Type-3 pairings, and `SigmaBullets` Ristretto255 Schnorr + Bulletproofs-style IPA) across safe Layer-0 Rust kernels and embedded Layer-1 `.oven` modules, paired with 152 Lean-verified rewrite rules in the certifying prover. Separately, 8 resolver catalog entries (`SHA512`, `SHA3_512`, `MLDSA`, `Ed25519`, `X25519`, `HKDF`, `Argon2id`, `Schnorr`) are marked `runtime_backed: false` and serve as planning/resolver metadata only rather than live executable runtime primitives.

---

## Changes (Phase 11 Step 8 follow-up)

Intentional behavior changes on the canonical implementations (parity baselines updated only for these affected cases):

- **STD-08 `to_bytes_be` / `to_bytes_le`:** now require a positive byte length, a non-negative integer value, and a value that fits in the requested width. Negative lengths, negative values, zero lengths, and truncating encodings now raise an error instead of panicking, dropping the sign, or silently truncating.
- **STD-09 `xor_bytes` and byte `xor` infix:** now require equal-length operands and raise an error on length mismatch instead of zero-padding the shorter operand. `AES_CTR` wraps its 128-bit counter explicitly modulo `2^128` so counter wraparound remains well-defined.
- **STD-10 `from_bits` / `pad_10star`:** `from_bits` rejects elements outside `0`/`1`; `pad_10star` rejects non-positive block sizes (`chunks` is handled separately).
- **STD-15 `ElGamal.keygen`:** unsupported curve names/namespaces/types (including `P384` and unknown strings such as `"foo"`) now raise a clear error instead of silently falling back to `Ristretto255`. Supported curves remain `Ristretto255` (default) and `P256`, accepted as curve namespaces or matching name strings. Step 8b below standardizes the keygen return order to `(pk, sk)`.
- **STD-18 `TLP.lock` / `TLP.trapdoor_unlock`:** validate the supplied Euler totient `phi_N`. `TLP.lock` falls back to sequential squaring when `phi_N` is invalid; `TLP.trapdoor_unlock` returns `None` for an invalid `phi_N` instead of opening with a forged totient. No signature changed.
- **STD-19 `Shamir.reconstruct([])`:** now raises an error (`Shamir.reconstruct requires at least one share`) instead of returning `0`.
- **STD-24 `ElGamal.ThresholdExp`:** threshold argument is now validated instead of ignored. Only the implemented `2-of-2` threshold is accepted, in bare `2-of-2`, string `"2-of-2"`, or `(2, 2)` form; other thresholds raise an error. The returned namespace now exposes `threshold: "2-of-2"`. No keygen/argument-order change.
- **STD-13 RSA keygen bounds:** verified already at `2048`-bit default/minimum, `4096`-bit maximum, and explicit `allow_insecure_bits=true` opt-in down to `512` bits (`RSA_OAEP.keygen(512)` / `RSA_PSS.keygen(512)` reject by default).
- **Stdlib scheme auto-properties:** migrated `.oven` schemes no longer blanket-disable generated correctness checks; auto-property execution now injects the same `__l0_*` helper context as embedded stdlib modules. Step 8b pinned the legacy block/key widths (`Byte[8]` / `Byte[16]` / `Byte[24]`), so `DoubleDES`, `TripleDES`, `AES_ECB`, and `AES_CBC_NoMAC` now run generated properties. Wave 5 fixed the sampler/contract-shape causes for `RSA_OAEP`, `RSA_PSS`, `Paillier`, `ElGamal`, and `OTP` (toy 1024-bit RSA scheme keygen with normalized `has_crt`, `Paillier.keygen` default `bits = 64`, `ElGamal.decrypt` default `max_m = 256` with small-domain Int sampling, and `OTP.keygen` 32-byte pad). Only `TextbookRSA` still carries `@no_auto_test` with a precise `TODO(Layer-1/8b)` reason (no keygen/inverse contract; textbook RSA is not a permutation over arbitrary sampled `(x, exp, n)`).
- **`Byte[n]` auto-sampling:** fixed-width `Byte[n]` parameters now sample as `Value::Bytes` (matching stdlib byte-slice returns) instead of `Value::List`, eliminating false-positive `List`-vs-`Bytes` auto-correctness failures.

## Changes (Wave 5 stdlib audit — STD-22, STD-23, STD-30..34)

- **STD-22 documented namespaces:** `std.sym.OTP` (`keygen`/`encrypt`/`decrypt`), `std.pq.{LWE, MLWE, MSIS, SIS, NTRU}` assumption descriptors, and `std.mpc.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}` protocol facades are now live. `std.oracle.ROM`, `std.assump.*`, `std.pk.ElGamal`, and `std.pk.Rabin` were already present and are covered by static/runtime tests.
- **STD-23 docs/signature drift:** removed non-existent `CBC-PKCS7`/`RSA-PKCS1v15` names from the legacy docs and matrix (actual primitives: `TripleDES`, `AES_CBC_NoMAC`, `TextbookRSA`); documented the 64-bit educational default (range `16..=512`) of `Rabin.keygen`, `GoldwasserMicali.keygen`, and `Paillier.keygen` in the security matrix.
- **STD-30 duplicates:** canonical spellings are the global top-level hash/curve names (`SHA256`, `SHA3_256`, `HMAC_SHA256`, `BLAKE3`, `Poseidon2`, `P256`, `P384`, `Ristretto255`, `BLS12_381`, `batch_ec_mul`) and the global `Lattice` namespace (`Lattice.*`). The duplicate `std.crypto.*` hash members, `std.hash.*`, `std.ec.*`, `Curve.*`, `std.lattice.Lattice`, and direct `std.lattice.*` static builders are one-release deprecated aliases in `STDLIB_ALIASES` (warn on imports/calls/`W_DEPRECATED_ATTR`). `python3 scripts/codemod_stdlib_sweep.py --rule stdlib-aliases` migrates call sites.
- **STD-31 opt-in frontier pack:** the 13 frontier namespaces (`TraitorTracing`, `BroadcastEnc`, `IPFE`, `ABE`, `PuncturedPRF`, `iO`, `VDF`, `TLP`, `LatticeTLP`, `PQ_TLP`, `FROST`, `AdaptorSig`, `PathORAM`) are no longer in the default prelude or root env; import them from `std.adv.*` (`import std.adv.FROST` or grouped imports). Using one without an import produces `E_NAME_UNDEFINED` with the exact import fix-it. `python3 scripts/codemod_stdlib_sweep.py --rule adv-imports` migrates call sites.
- **STD-32 set operations:** canonical spellings are the operators `-`, `xor`, `<=`, `>=` (and `set_diff` remains the canonical set-difference call). `diff` (already deprecated), `sym_diff`, `is_subset`, and `is_superset` warn as deprecated aliases and are migrated by `python3 scripts/codemod_stdlib_sweep.py --rule set-ops`.
- **STD-33 official KATs:** SPECK NSA ePrint 2013/404 vectors, Ascon NIST SP 800-232 vectors, and RSA RFC 8017 MGF1/OAEP-PSS checks are covered in `pk_sym_extra_tests.rs`; ML-KEM implements the FIPS 203 algorithms (`NTT`, `SampleNTT`, `SamplePolyCBD`, `Compress`/`Decompress`, K-PKE, FO transform) and validates keys/coefficients. `X25519` and `Ed25519` are resolver metadata only (`runtime_backed: false`) and have no fabricated KATs.
- **STD-34 guide 04:** the ZK guide now documents only the shipped `SigmaBullets` and `ZKP` interface/facades; unimplemented pairing/folding backends are not claimed or imported.

---

## Changes (Phase 11 Step 8b — Stdlib API normalization)

Intentional breaking/API-normalization changes on the canonical implementations (parity baselines updated only for these affected cases):

- **Key-first argument order (STD-25):** canonical key-first signatures are now:
  - `AES128.encrypt(key, pt)` / `AES128.decrypt(key, ct)` (was `(pt, key)` / `(ct, key)`)
  - `AES256.encrypt(key, pt)` / `AES256.decrypt(key, ct)` (AES-256 block cipher, 32-byte key; was `(pt, key)` / `(ct, key)`)
  - `AES128_trace(key, pt)` (was `(pt, key)`)
  - `AES_CTR.encrypt` / `AES_CTR.decrypt` / `AES_CFB.encrypt` / `AES_CFB.decrypt` / `AES_OFB.encrypt` / `AES_OFB.decrypt` `(key, iv, data)` (was `(data, key, iv)`; named aliases `pt = ...` and `ct = ...` map to `data = ...`)
  - `SPECK.encrypt(key, pt)` / `SPECK.decrypt(key, ct)` and `_32_64`, `_64_128`, `_128_128` variants (signature unchanged key-first)
  - `AES_CMAC.mac(key, msg)` / `AES_CMAC.verify(key, msg, tag)` (signature unchanged key-first)
  - Already key-first and unchanged: `AES_GCM`, `ChaCha20`, `ChaCha20_Poly1305`, `Ascon`, `HMAC_SHA256`.
- **Ambiguous positional calls are errors (`E_AMBIGUOUS_ARG_ORDER`):** during the deprecation release, positional calls to `AES128`/`AES256`/`AES128_trace`/`AES_CTR`/`AES_CFB`/`AES_OFB`/`SPECK`/`AES_CMAC` (all reordered parameters share a type) fail at typecheck time and at runtime with a fix-it to explicit named arguments (`key=`, `pt=`/`ct=`, `iv=`, `data=`, `msg=`, `tag=`). Key-first positional calls become legal one release later. `W_DEPRECATED_ARG_ORDER` is active for differently typed legacy-order shims (none remain in the current secret-key API set).
- **Named arguments:** all normalized APIs accept named arguments (and `data` aliases `pt`/`ct`); static arity/unknown-name validation is `E_TYPE_ARITY_MISMATCH`. The `arg-order-8b` codemod rewrites existing positional call sites to named arguments using their pre-8b semantics.
- **ElGamal (STD-26 / STD-15):** migrated to `scheme ElGamal is PKE`; `ElGamal.keygen(...) -> (pk, sk)` (was `(sk, pk)`); decrypt role ambiguity resolved with explicit `@roles(sk = "sk", ct = ["c1", "c2"])` (baseline default `max_m = 256` preserved). The generated namespace replaces the hand-written one; `elgamal-keygen-8b` swaps old `(sk, pk)` destructuring.
- **Alias deprecations (STD-28):** deprecated aliases are recorded in one central table (`proofoven-ir::stdlib_api::STDLIB_ALIASES`) and warn for one release (`W_DEPRECATED_ATTR` fallback code) before removal: `append -> push`, `diff -> set_diff`, `entropy -> shannon_entropy`, `ROM -> RandomOracle`, `PrimeOrderGroup -> P256`, `Ascon.seal -> Ascon.encrypt`, `Ascon.open -> Ascon.decrypt`, `ZKP.pedersen_commit -> SigmaBullets.pedersen_commit`, `ZKP.prove_ipa -> SigmaBullets.prove_ipa`, `ZKP.verify_ipa -> SigmaBullets.verify_ipa`. Stable facades (`ZKP.prove`, `AdaptorSig.gen_statement`) remain non-deprecated entries in the same table.
- **Codemods:** `python3 scripts/codemod_step8b.py --rule arg-order-8b`, `--rule elgamal-keygen-8b`, or `--rule all`, each supporting idempotent re-runs and `--check` (exits non-zero while pre-migration call sites remain).

---

## 2-Layer Hybrid Stdlib Architecture

ProofOven organizes its standard library into two clean, `#![forbid(unsafe_code)]`, `wasm32`-compatible layers:

1. **Layer 0: Safe Rust Cryptographic Kernels (`compiler/crates/proofoven-eval/src/stdlib/`)**
   Constant-time, performance-critical low-level primitives and runtime foundations implemented directly in safe Rust: `SHA256` / `SHA256_trace`, `SHA3_256`, `BLAKE3`, `Poseidon2`, `RandomOracle`, `AES128` / `AES128_trace`, `AES_GCM`, `ChaCha20` / `ChaCha20_trace`, `ChaCha20_Poly1305`, `SPECK`, `Ascon`, `P256`, `P384`, `Ristretto255`, `BLS12_381`, `batch_ec_mul`, `MLKEM`, `NTT_trace`, low-level legacy byte/block kernels (`DES`, `RC4`, `MD5`, `SHA1`, `CRC32`), plus math, algebra, lattice, distribution, and codec foundations (`std.math`, `GF(2^n)`, `std.linalg`, `std.poly`, `Lattice`, `std.dist`, `std.bytes`, `std.text`, `std.io`).
2. **Layer 1: Embedded Self-Hosted `.oven` Stdlib (`compiler/crates/proofoven-eval/stdlib/*.oven`, 13 modules / 48 viewer entries)**
   Higher-level modes, public-key constructions, ZKP and helper primitives, all 12 frontier schemes (including post-quantum `LatticeTLP`), classical ciphers, legacy mode wrappers, and canonical protocol templates written directly in ProofOven (`.oven`) and embedded at compile time across 13 modules:
   - `hmac_sha256.oven`: `HMAC_SHA256`
   - `aes_modes.oven`: `AES_CTR`, `AES_OFB`, `AES_CFB`, `AES_CMAC`
   - `shamir.oven`: `Shamir`
   - `elgamal.oven`: `ElGamal`
   - `rabin_gm_paillier.oven`: `Rabin`, `GoldwasserMicali`, `Paillier`
   - `rsa_padding.oven`: `RSA_OAEP`, `RSA_PSS`
   - `frontier_modes.oven`: `VDF`, `TLP`, `AdaptorSig`, `BroadcastEnc`, `TraitorTracing`
   - `frontier_advanced.oven`: `FROST`, `IPFE`, `ABE`, `PuncturedPRF`, `iO`, `PathORAM`
   - `pq_tlp.oven`: `LatticeTLP` (alias `PQ_TLP`)
   - `zk_and_helpers.oven`: `SigmaBullets`, `merkle_root`, `goldreich_levin_bit`
   - `classical.oven`: `Caesar`, `Vigenere`, `Affine`, `Substitution`, `Hill`, `OTP`, `RailFence`
   - `legacy_modes.oven`: `DoubleDES`, `TripleDES`, `AES_ECB`, `AES_CBC_NoMAC`, `CBC_MAC`, `TextbookRSA`
   - `protocols.oven`: `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}`

   Layer-1 stdlib algorithms are ordinary `scheme` declarations (with legacy free-function aliases), so `S.method(...)` and the existing names resolve to the same canonical declarations.

   Every Layer-1 module is verified across **13,195+ 1-to-1 Rust parity checks** and **13/13 L3 `--certify-both` certifications** (18 L3 certs total across the 13 embedded modules).

Clicking **View Code / View Implementation** on any primitive card on the documentation site opens the exact underlying `.oven` or Rust implementation directly (with **Load in Playground** enabled for all Layer-1 `.oven` primitives).

---

## Master Security Matrix

| Primitive / Module | Import Path | Security Status | Classical / Quantum Bits | Primary Assumptions | Standards / Industry Use | Guide |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`std.math` / `GF(2^n)` / `Z(n)`** (`totient`, `find_generator`) | `std.math` | `SECURE` | Algebraic building block (exact) | None (mathematical utility) | NIST/RFC field & modular arithmetic | [math-and-algebra.md](math-and-algebra.md) |
| **`std.linalg` / `std.poly` (`ntt`/`intt`/`NTT_trace`)** | `std.linalg`, `std.poly` | `SECURE` | Algebraic building block (exact) | None (mathematical utility) | AES MDS, Shamir, FIPS 203 NTT | [math-and-algebra.md](math-and-algebra.md) |
| **`Lattice`** (`lll`, `bkz`, `hnf`, `svp`/`cvp`, `q_ary_*`, `ntru`, `sample_gaussian`) | `Lattice` (deprecated aliases `std.lattice.Lattice`, `std.lattice.*`) | `SECURE` *(var-time analysis/sampling)* | Exact `BigInt` lattice algebra | None (SVP/CVP/SIS/LWE parameter-dependent) | LLL/BKZ reduction, q-ary/NTRU/HNP builders, GPV sampling | [lattices.md](lattices.md) |
| **Set Algebra (`-`, `<=`, `xor`, `inter`, `union`)** | Built-in `Set(T)` | `SECURE` | Exact finite-set semantics | None | PSI, functionalities, trace specs | [math-and-algebra.md](math-and-algebra.md) |
| **`std.bytes` / `std.text` / `hex"..."`** | `std.bytes`, `std.text` | `SECURE` | Deterministic encoding | None (canonical framing) | RFC/NIST KATs, Fiat-Shamir framing | [bytes-and-codecs.md](bytes-and-codecs.md) |
| **`std.io`** *(sandboxed)* | `std.io` | `SECURE` *(test/exec only)* | N/A (blocked in proofs: `E_PROOF_IMPURE_IO`) | None | NIST ACVP / Wycheproof vector I/O | [bytes-and-codecs.md](bytes-and-codecs.md) |
| **`std.dist` & `ChaCha20Rng` / `OsRng`** | `std.dist` | `SECURE` | 256 b classical / 128 b quantum (`--seed os`) | ChaCha20 PRF / OS entropy | RFC 8439 CSPRNG, FIPS 203 CBD | [distributions-and-rng.md](distributions-and-rng.md) |
| **`SHA256`** / **`SHA256_trace`** | `SHA256` (deprecated aliases `std.hash.SHA256`, `std.crypto.SHA256`) / `std.crypto.SHA256_trace` | `SECURE` | 128 b coll (256 b pre) / 85–128 b Q | CRHF / ROM | NIST FIPS 180-4, TLS, Bitcoin | [hashing-and-macs.md](hashing-and-macs.md) |
| **`SHA3_256`** | `SHA3_256` (deprecated aliases `std.hash.SHA3_256`, `std.crypto.SHA3_256`) | `SECURE` | 128 b coll (256 b pre) / 85–128 b Q | Keccak sponge / CRHF / QROM | NIST FIPS 202, FIPS 203/204/205 | [hashing-and-macs.md](hashing-and-macs.md) |
| **`BLAKE3`** | `BLAKE3` (deprecated aliases `std.hash.BLAKE3`, `std.crypto.BLAKE3`) | `SECURE` | 128 b coll (256 b pre) / 85–128 b Q | ChaCha-derived compression / CRHF | Bao, Rust ecosystem, ProofOven IR | [hashing-and-macs.md](hashing-and-macs.md) |
| **`HMAC_SHA256`** | `HMAC_SHA256` (deprecated aliases `std.hash.HMAC_SHA256`, `std.crypto.HMAC_SHA256`) | `SECURE` | 256 b key / 128 b Q (Grover) | SHA-256 PRF / NMAC | RFC 2104, RFC 4231, TLS, JWT | [hashing-and-macs.md](hashing-and-macs.md) |
| **`AES_CMAC`** | `std.crypto.AES_CMAC` | `SECURE` | 128 b key / 64 b Q (Grover) | AES-128 PRP | NIST SP 800-38B, RFC 4493, BLE/IoT | [hashing-and-macs.md](hashing-and-macs.md) |
| **`merkle_root`** | `std.crypto.merkle_root` | `SECURE` | 128 b coll / 85–128 b Q (BLAKE3) | CRHF (`BLAKE3`) | Rollups, transparency logs, PQC trees | [hashing-and-macs.md](hashing-and-macs.md) |
| **`ROM`** (`RandomOracle`) | `std.oracle.ROM` / `std.crypto.RandomOracle` | `THEORETICAL (INTERFACE)` | Idealized `2^-lambda` per query | Idealized ROM (use `QROM` for PQ) | Fiat-Shamir, OAEP, FO transform | [hashing-and-macs.md](hashing-and-macs.md) |
| **`Poseidon2`** *(Goldilocks `t=8`)* | `Poseidon2` (deprecated aliases `std.hash.Poseidon2`, `std.crypto.Poseidon2`) | `SECURE` | 128 b classical / ~64–85 b Q (param-dep) | Algebraic sponge / GB hardness | Plonky3, SP1, zkEVMs | [hashing-and-macs.md](hashing-and-macs.md) |
| **`AES128`** / **`AES128_trace`** | `std.crypto.AES128`, `AES128_trace` | `SECURE` *(with safe mode)* | 128 b classical / 64 b Q (Grover) | AES-128 PRP | NIST FIPS 197 (use with AEAD/MAC) | [symmetric-encryption.md](symmetric-encryption.md) |
| **`AES_GCM`** | `std.crypto.AES_GCM` | `SECURE` *(AEAD)* | 128 b classical / 64 b Q (Grover) | AES-128 PRP + GHASH | NIST SP 800-38D, TLS 1.3, QUIC | [symmetric-encryption.md](symmetric-encryption.md) |
| **`ChaCha20_Poly1305`** | `std.crypto.ChaCha20_Poly1305` | `SECURE` *(AEAD)* | 256 b classical / 128 b Q (Grover) | ChaCha20 PRF + Poly1305 | RFC 8439 §2.8.2, TLS 1.3, WireGuard | [symmetric-encryption.md](symmetric-encryption.md) |
| **`AES_CFB` / `AES_OFB` / `AES_CTR`** | `std.crypto.AES_{CFB,OFB,CTR}` | `SECURE` *(conf-only; pair w/ MAC)* | 128 b classical / 64 b Q (Grover) | AES-128 PRP + fresh IV/ctr | NIST SP 800-38A (`W_AN_ENC_WITHOUT_MAC`) | [symmetric-encryption.md](symmetric-encryption.md) |
| **`ChaCha20`** / **`ChaCha20_trace`** | `std.crypto.ChaCha20`, `ChaCha20_trace` | `SECURE` *(with MAC)* | 256 b classical / 128 b Q (Grover) | ChaCha20 PRF | RFC 8439, TLS 1.3, WireGuard | [symmetric-encryption.md](symmetric-encryption.md) |
| **`OTP`** (One-Time Pad) | `std.sym.OTP` | `SECURE` *(IT, 1-time key)* | Infinite (`eps = 0`) if key never reused | Information-Theoretic (`IT`) | Vernam cipher, QKD key consumption | [symmetric-encryption.md](symmetric-encryption.md) |
| **`SPECK`** *(32/64, 64/128, 128/128)* | `std.crypto.SPECK` | `SECURE` *(128/128)* | 128 b classical / 64 b Q (`128/128`) | SPECK ARX PRP | Beaulieu et al. (2013), ARX trail benchmarks | [symmetric-encryption.md](symmetric-encryption.md) |
| **`Ascon`** *(AEAD128 + Hash256)* | `std.crypto.Ascon` | `SECURE` *(AEAD + Hash)* | 128 b classical / 64 b Q | Ascon-p 320-bit permutation | NIST SP 800-232 Lightweight Crypto | [symmetric-encryption.md](symmetric-encryption.md) |
| **`P256`** (NIST P-256) | `P256` (deprecated aliases `std.ec.P256`, `Curve.P256`) | `SECURE` *(classical; Q-broken)* | 128 b classical / 0 b Q (Shor) | ECDLP / DDH on P-256 | FIPS 186-5, TLS, WebAuthn | [public-key-and-ec.md](public-key-and-ec.md) |
| **`P384`** (NIST P-384 / `secp384r1`) | `P384` (deprecated aliases `std.ec.P384`, `Curve.P384`) | `SECURE` *(pure-Rust `secp384r1`; classical; Q-broken)* | 192 b classical / 0 b Q (Shor) | ECDLP / DDH on P-384 | FIPS 186-5, SEC 2, CNSA, TLS 1.3 | [public-key-and-ec.md](public-key-and-ec.md) |
| **`Ristretto255`** | `Ristretto255` (deprecated aliases `std.ec.Ristretto255`, `Curve.Ristretto255`) | `SECURE` *(classical; Q-broken)* | 126 b classical / 0 b Q (Shor) | Prime-order DLOG / DDH | RFC 9496, Signal, Bulletproofs | [public-key-and-ec.md](public-key-and-ec.md) |
| **`BLS12_381`** *(concrete `ark-bls12-381`, `#![forbid(unsafe_code)]`)* | `BLS12_381` (deprecated aliases `std.ec.BLS12_381`, `Curve.BLS12_381`) | `SECURE` *(classical; Q-broken)* | ~126–128 b classical / 0 b Q (Shor) | SXDH / co-CDH (Type-3 pairing) | Ethereum Consensus, Zcash, IETF BLS | [public-key-and-ec.md](public-key-and-ec.md) |
| **`batch_ec_mul`** | `batch_ec_mul` (deprecated alias `std.ec.batch_ec_mul`) | `SECURE` *(classical; Q-broken)* | Matches curve (126–128 b cl / 0 b Q) | Inherited from curve | PSI blinding, MSM, batch ZKP | [public-key-and-ec.md](public-key-and-ec.md) |
| **`ElGamal`** (Std & Threshold Exp) | `std.crypto.ElGamal` / `std.pk.ElGamal` | `SECURE` *(IND-CPA; Q-broken)* | 126–128 b classical / 0 b Q (Shor) | DDH in prime-order group `G` | E-voting, PSI-CA/SUM, threshold enc | [public-key-and-ec.md](public-key-and-ec.md) |
| **`Rabin`** (Blum-Integer TDP) | `std.crypto.Rabin` | `SECURE` *(TDP; Q-broken; `keygen()` default 64-bit educational, range 16..=512; pass >= 3072 for deployment)* | Factoring-equiv (128 b @ 3072b) / 0 b Q | Integer Factoring (`FACT`) | Rabin-Williams, factoring reductions | [public-key-and-ec.md](public-key-and-ec.md) |
| **`GoldwasserMicali`** (QR PKE) | `std.crypto.GoldwasserMicali` | `SECURE` *(IND-CPA; Q-broken; `keygen()` default 64-bit educational, range 16..=512; pass >= 3072 for deployment)* | Factoring/QR (128 b @ 3072b) / 0 b Q | Quadratic Residuosity (`QR`) | XOR-homomorphic PKE, PIR, pedagogy | [public-key-and-ec.md](public-key-and-ec.md) |
| **`Paillier`** (DCR PKE) | `std.crypto.Paillier` | `SECURE` *(IND-CPA; Q-broken; `keygen()` default 64-bit educational, range 16..=512; pass >= 3072 for deployment)* | Factoring/DCR (128 b @ 3072b) / 0 b Q | Decisional Composite Residuosity (`DCR`) | Additive homomorphic enc, threshold ECDSA | [public-key-and-ec.md](public-key-and-ec.md) |
| **`goldreich_levin_bit`** | `std.crypto.goldreich_levin_bit` | `SECURE` *(hard-core predicate)* | Reduction-preserving (`poly(n, 1/eps)`) | Any One-Way Function (`OWF`) | Generic PRGs & hard-core reductions | [public-key-and-ec.md](public-key-and-ec.md) |
| **`RSA_OAEP`** *(RFC 8017 PKE)* | `std.pk.RSA_OAEP` | `SECURE` *(min & default 2048b, up to 4096b; `< 2048` rejected unless `allow_insecure_bits=true`; Q-broken)* | 112 b (2048b) / 128 b (3072b) / 140 b (4096b) cl / 0 b Q (Shor) | RSA + ROM (MGF1-SHA256) | RFC 8017 (PKCS#1 v2.2), NIST SP 800-56B | [public-key-and-ec.md](public-key-and-ec.md) |
| **`RSA_PSS`** *(RFC 8017 Sig)* | `std.pk.RSA_PSS` | `SECURE` *(min & default 2048b, up to 4096b; `< 2048` rejected unless `allow_insecure_bits=true`; Q-broken)* | 112 b (2048b) / 128 b (3072b) / 140 b (4096b) cl / 0 b Q (Shor) | RSA + ROM (MGF1-SHA256) | RFC 8017 (PKCS#1 v2.2), FIPS 186-5, X.509 | [public-key-and-ec.md](public-key-and-ec.md) |
| **`MLKEM`** (`512`/`768`/`1024`) | `std.crypto.MLKEM` | `STANDARDIZED PQC` | 118/183/256 b cl · 107/166/232 b Q | MLWE + FO (QROM) | NIST FIPS 203, TLS 1.3 hybrid | [post-quantum.md](post-quantum.md) |
| **`LWE` / `MLWE` / `MSIS` / `SIS` / `NTRU`** | `std.pq.*` / `std.assump.*` | `STANDARDIZED PQC` | Parameterized (128–256 b PQ) | Worst-case GapSVP -> LWE/MLWE | FIPS 203/204, FHE (TFHE/BFV/CKKS) | [post-quantum.md](post-quantum.md) |
| **`LatticeTLP`** (`PQ_TLP`) | `std.adv.LatticeTLP` | `STANDARDIZED PQC` | 181 b cl · 164 b Q (Core-SVP) | `CircSmallSecretLWE`, `MLWE` | Post-quantum time-lock puzzles (Agrawal et al. 2024) | [post-quantum.md](post-quantum.md) |
| **`ML-DSA` / `SLH-DSA`** *(planned)* | `std.pq.*` *(roadmap)* | `STANDARDIZED PQC` | 128–256 b classical & quantum | MLWE+MSIS / Hash-only CRHF | NIST FIPS 204, NIST FIPS 205 | [post-quantum.md](post-quantum.md) |
| **`Shamir`** Secret Sharing | `std.crypto.Shamir` | `SECURE` *(IT)* | Infinite (`eps = 0`) for `< t` shares | Information-Theoretic (`IT`) | Threshold wallets, HSMs, BGW MPC | [mpc-2pc-and-garbling.md](mpc-2pc-and-garbling.md) |
| **OT / PSI / PSI-CA / PSI-SUM / TLS 1.3 / NSL** | `std.mpc.*` (`OT`, `PSI`, `PSI_CA`, `PSI_SUM`, `NSL`, `TLS13`) | `SECURE` | 128 b classical (or PQ via MLWE/LPN) | DDH+ROM, MLWE, PRF/TCCR | Private contact discovery, ads, 2PC | [mpc-2pc-and-garbling.md](mpc-2pc-and-garbling.md) |
| **`SigmaBullets`** *(concrete Ristretto255 Schnorr + IPA, `#![forbid(unsafe_code)]`)* / Pedersen / FS / `zk_tx` | `std.crypto.ZKP`, `std.zk.*` | `SECURE` *(classical; Q-broken)* | 128 b classical / 0 b Q (DLOG) | DLOG + ROM (Pedersen hiding is IT) | Confidential txs, range proofs, rollups | [zkp-and-commitments.md](zkp-and-commitments.md) |
| **Frontier Stdlib (`std.adv.*`, 11 concrete primitives)** | `std.adv.*` | `SECURE` / `STANDARDIZED` / `RESEARCH` | 126–128 b classical (or IT/PQ-dep) | DDH, SXDH, RSA/Unknown-Order, OWF, `iO` | PLBE, NNL01, ABDP15, BSW07, GGM, Wesolowski, RSW, RFC 9591 FROST, PathORAM | [advanced-encryption-and-obfuscation.md](advanced-encryption-and-obfuscation.md) |
| **`std.classical.*`** (Caesar, Vigenere, Subst, Affine, Hill, RailFence) | `std.classical.*` | `TOY (EDUCATIONAL)` | `0 b — broken` | None (broken) | Teaching & cryptanalysis demos ONLY | [classical-and-legacy.md](classical-and-legacy.md) |
| **`std.legacy.*`** (DES, DoubleDES, CBC_MAC, MD5, SHA1, RC4, ECB, TextbookRSA) | `std.legacy.*` | `BROKEN` | `0 b — broken` (or `<= 57 b`) | None (broken) | Historical audit & attack testing ONLY | [classical-and-legacy.md](classical-and-legacy.md) |
| **`std.legacy.*`** (`TripleDES`, `AES_CBC_NoMAC`, `TextbookRSA`) | `std.legacy.*` | `LEGACY (DEPRECATED)` / `BROKEN` | `<= 112 b` (3DES; Sweet32 32 b block) / `0 b` (unauthenticated CBC, textbook RSA) / `0 b Q` | Deprecated | Legacy interop & audit demonstrations ONLY (migrate ASAP) | [classical-and-legacy.md](classical-and-legacy.md) |
| **`std.assump.*`** (`DDH`, `DLOG`, `IND-CPA`, `ZK`, `KS`, `LWE`/`MLWE`/`SIS`, `iO`) | `std.assump.*` | `THEORETICAL (INTERFACE)` | Calibrated via `oven estimate` | Core hardness taxonomy | Formal proofs & concrete bounds | [assumptions.md](assumptions.md) |

---

## Frontier Stdlib (`std.adv.*`): Concrete Layer-1 `.oven` Primitives

All 11 frontier primitives in `std.adv.*` ship as Layer-1 self-hosted `.oven` modules ([`frontier_modes.oven`](https://github.com/Greenstan/ProofOven/blob/main/compiler/crates/proofoven-eval/stdlib/frontier_modes.oven) and [`frontier_advanced.oven`](https://github.com/Greenstan/ProofOven/blob/main/compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven)) orchestrated over safe, `#![forbid(unsafe_code)]`, `wasm32`-compatible Layer-0 Rust kernels (see [Advanced Encryption, Obfuscation & Frontier Primitives](advanced-encryption-and-obfuscation.md)):

| Primitive | Import Path | Construction / Backend | Core Operations |
| :--- | :--- | :--- | :--- |
| **`TraitorTracing`** | `std.adv.TraitorTracing` | PLBE / BSW06 index-hiding over `Ristretto255` + AEAD | `setup`, `keygen`, `encrypt`, `encrypt_index`, `decrypt`, `trace_keys` |
| **`BroadcastEnc`** | `std.adv.BroadcastEnc` | Public-key NNL01 Complete-Subtree subset-cover (`Ristretto255`) | `setup`, `keygen`, `encrypt`, `decrypt` |
| **`IPFE`** | `std.adv.IPFE` | ABDP15 DDH Inner-Product FE over `Ristretto255` + BSGS | `setup`, `keygen`, `encrypt`, `decrypt` |
| **`ABE`** | `std.adv.ABE` | BSW07 collusion-resistant threshold CP-ABE over `BLS12_381` | `setup`, `keygen`, `encrypt`, `decrypt` |
| **`PuncturedPRF`** | `std.adv.PuncturedPRF` | 128-level SHA-256 GGM binary-tree copath | `keygen`, `eval`, `puncture`, `eval_punctured` |
| **`iO`** | `std.adv.iO` | Executable obfuscation model + Sahai–Waters `iO`-PKE | `obfuscate`, `eval`, `check_equiv`, `sw_pke_keygen`, `sw_pke_encrypt`, `sw_pke_decrypt` |
| **`VDF`** | `std.adv.VDF` | Wesolowski (2019) Verifiable Delay Function | `eval`, `verify`, `challenge_prime` |
| **`TLP`** | `std.adv.TLP` | Rivest–Shamir–Wagner (1996) Time-Lock Puzzle (classical) | `setup`, `lock`, `unlock`, `trapdoor_unlock` |
| **`LatticeTLP`** | `std.adv.LatticeTLP` | Post-Quantum Ring-LWE / `CircSmallSecretLWE` Time-Lock Puzzle | `setup`, `lock`, `unlock`, `trapdoor_unlock` |
| **`FROST`** | `std.adv.FROST` | RFC 9591 2-round threshold Schnorr over `Ristretto255` | `keygen`, `nonce_commit`, `sign_share`, `aggregate`, `verify` |
| **`AdaptorSig`** | `std.adv.AdaptorSig` | Schnorr adaptor signatures over `Ristretto255` | `keygen`, `gen_statement`, `pre_sign`, `pre_verify`, `adapt`, `verify`, `extract` |
| **`PathORAM`** | `std.adv.PathORAM` | Stefanov et al. (2013) binary-tree ORAM with stash & eviction | `init`, `access` |

---

## Security Status Legend

- **`SECURE`** — Modern cryptographic construction meeting `>= 128`-bit classical security when used according to its contract (note: classical EC/DDH/RSA schemes are `0 b` against a fault-tolerant quantum computer running Shor's algorithm).
- **`STANDARDIZED PQC`** — NIST-standardized or conservatively vetted post-quantum primitive resistant to both classical and quantum adversaries.
- **`LEGACY (DEPRECATED)`** — Historically deployed scheme now deprecated by NIST/IETF due to small block size, padding oracles, or insufficient key strength; emits **`W_LEGACY_PRIMITIVE`**.
- **`BROKEN`** — Cryptographically broken in practice; emits **`W_BROKEN_PRIMITIVE`** (error under `--strict` / `L3`) and fails `oven attack` with a verified witness.
- **`TOY (EDUCATIONAL)`** — Classical pen-and-paper or classroom cipher (`0 b — broken`) provided strictly for pedagogy and `oven attack` demonstrations; emits **`W_BROKEN_PRIMITIVE`**.
- **`THEORETICAL (INTERFACE)`** — Abstract cryptographic model, oracle, assumption, or frontier primitive interface (e.g., `ROM`, `iO`, `PLBE`, `FE`) used for formal modeling and reductions.

---

## Import Map

```oven
import std.math.{crt, egcd, mod_inv, mod_pow, is_prime, gcd, lcm, totient, is_primitive_root, find_generator, GF, Z}
import std.linalg.{Matrix, transpose, mat_mul, det, inv, rref}
import std.poly.{poly_eval, lagrange_interp, ntt, intt, NTT_trace}
import std.bytes.{to_bytes_be, from_bytes_be, chunks, reshape, flatten, rotl, rotr, transcript_encode}
import std.text.{Alpha26, Hex, Utf8}
import std.dist.{uniform, bernoulli, cbd, discrete_gauss, laplace, tvd, shannon_entropy, min_entropy, hist}
import std.crypto.{AES128, AES_GCM, ChaCha20, ChaCha20_Poly1305, AES_CMAC, AES_CFB, AES_OFB, AES_CTR, SPECK, Ascon, SHA256_trace, AES128_trace, ChaCha20_trace, MLKEM, Shamir, ElGamal, Rabin, GoldwasserMicali, Paillier, goldreich_levin_bit, ZKP, RandomOracle, merkle_root}
import std.pk.{RSA_OAEP, RSA_PSS}
import std.sym.OTP
import std.pq.{LWE, MLWE, MSIS, SIS, NTRU}
// Thin facades over std.proto templates: import std.mpc.{OT, PSI, PSI_CA, PSI_SUM, NSL, TLS13}
import std.adv.{TraitorTracing, BroadcastEnc, IPFE, ABE, PuncturedPRF, iO, VDF, TLP, FROST, AdaptorSig, PathORAM}
import std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13} // Self-hosted Layer-1 L3 protocol templates
import std.io // Test/script harnesses ONLY (E_PROOF_IMPURE_IO in proofs)
import std.assump.{DDH, DLOG, IND_CPA, ZK, KS} // Also exports LWE, MLWE, SIS, iO
import std.classical.{Caesar, Vigenere, Affine, Substitution, Hill, RailFence} // Also exports OTP; emits W_BROKEN_PRIMITIVE in protocols
import std.legacy.{DES, DoubleDES, TripleDES, CBC_MAC, RC4, MD5, SHA1, CRC32, AES_ECB, AES_CBC_NoMAC, TextbookRSA} // Emits W_BROKEN_PRIMITIVE / W_LEGACY_PRIMITIVE
```
