# Distributions & Random Number Generation (`std.dist`, `ChaCha20Rng`, `OsRng`)

ProofOven provides executable probability distributions, statistical distance / entropy estimators, and a dual-mode cryptographic PRNG architecture (`ChaCha20Rng` seeded deterministically for tests/replays, or from 256-bit OS entropy via `--seed os` / `OsRng`).

---

## 1. Probability Distributions & Statistics (`std.dist`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | Underlying `ChaCha20Rng` PRF (for Monte Carlo sampling); exact discrete arithmetic for small domains |
| **Concrete Security** | Statistical accuracy controlled by sample count `N` (Wilson CIs); lattice noise parameters (`cbd(eta)`, `discrete_gauss(sigma)`) determine LWE/MLWE hardness |
| **Standards & Industry Use** | `cbd(2)` / `cbd(3)` in NIST FIPS 203 (ML-KEM); `discrete_gauss` in Falcon (FIPS 206) & SampCert; `tvd` / `entropy` for statistical security checks |
| **Known Attacks & Pitfalls** | Narrow lattice noise (`eta` or `sigma` too small) breaks LWE/MLWE; biased rejection sampling leaks secret keys (Bleichenbacher / HNP attacks) |
| **ProofOven Detection** | `oven estimate` checks lattice noise parameters against BKZ core-SVP; `oven bake` tracks TVD/Renyi divergence bounds |
| **Recommended Replacement** | N/A — canonical distribution & statistics module |

#### API & Signatures

- `uniform(D)` — uniform distribution over range (`0..q`), finite set, field, `Z_q`, or `Bits(n)`
- `bernoulli(p: Float)` — returns `true` with probability `p`
- `cbd(eta: Nat)` — Centered Binomial Distribution `CBD_eta` (ML-KEM noise)
- `discrete_gauss(sigma: Float, center: Float)` — discrete Gaussian distribution
- `laplace(b: Float)` — Laplace noise distribution (differential privacy)
- `choose(xs)` — uniform random element from collection `xs`
- `tvd(dist_a, dist_b) -> Float` — Total Variation Distance `(1/2) * sum |p(x) - q(x)|`
- `entropy(samples)` / `shannon_entropy(samples)` -> `Float` — Shannon entropy `H(X)` in bits
- `min_entropy(samples) -> Float` — min-entropy `-log2(max_x p(x))` in bits
- `hist(samples, bins)` — frequency histogram

#### Runnable Example

```oven
import std.dist.{uniform, cbd, discrete_gauss, tvd, entropy, min_entropy}

test "CBD(2) and uniform statistical sanity":
  samples = [ <-$ cbd(2) | _ in 0..2048 ]
  h = entropy(samples)
  assert(h > 1.7 and h < 2.3, "CBD(2) entropy out of expected range")

  u1 = [ <-$ uniform(0..16) | _ in 0..4096 ]
  u2 = [ <-$ uniform(0..16) | _ in 0..4096 ]
  assert(tvd(u1, u2) < 0.08)
  assert(min_entropy(u1) > 3.5)
```

#### Further Reading

- [AWS SampCert — Formally Verified Discrete Gaussian & Laplace Sampling in Lean 4](https://github.com/leanprover/SampCert)
- [NIST SP 800-90B — Recommendation for the Entropy Sources Used for Random Bit Generation](https://csrc.nist.gov/pubs/sp/800/90/b/final)

---

## 2. CSPRNG Architecture (`ChaCha20Rng` & `--seed os` / `OsRng`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | ChaCha20 PRF security + host OS CSPRNG (`getrandom` / `OsRng`) when using `--seed os` or `cook --to bin` |
| **Concrete Security** | 256-bit classical / 128-bit quantum (Grover) with live OS entropy; **0 b unpredictability** if a fixed `--seed 0x...` is used in production |
| **Standards & Industry Use** | RFC 8439 ChaCha20 CSPRNG (`rand_chacha`) + OS entropy (`getrandom` / `BCryptGenRandom`) |
| **Known Attacks & Pitfalls** | Shipping a fixed seed in production binaries compromises all keys and nonces (`E_NONCE_REUSE`); reusing seeds across independent protocol instances leaks ephemeral scalars |
| **ProofOven Detection** | `oven cook --to bin` defaults to **256-bit `OsRng`** when `--seed` is omitted; `oven roast`/`eval`/`test`/`sweep` default to a fixed seed for reproducibility and accept **`--seed os`** for live OS entropy |
| **Recommended Replacement** | Always omit `--seed` (or pass `--seed os`) for live key generation; use fixed `--seed 0x...` only for deterministic tests and bug reproduction |

#### API & Signatures

- `x <-$ uniform(D)` — samples from `D` using the session's `ChaCha20Rng`
- CLI `--seed <hex>` — deterministic 256-bit seed for reproducible `roast` / `eval` / `test` / `sweep`
- CLI `--seed os` — seeds `ChaCha20Rng` from 256 bits of live OS entropy (`OsRng`)
- `oven cook --to bin` — compiled binaries default to live `OsRng` entropy unless overridden at runtime

#### Runnable Example

```oven
import std.dist.uniform

fn sample_key_and_nonce() -> (Bits(128), Bits(96)):
  k <-$ uniform(Bits(128))
  n <-$ uniform(Bits(96))
  return (k, n)

// Run deterministically:   oven eval rng.oven 'sample_key_and_nonce()' --seed 0xC0FFEE
// Run with live OS RNG:    oven eval rng.oven 'sample_key_and_nonce()' --seed os
```

#### Further Reading

- [NIST SP 800-90A Rev. 1 — Recommendation for Random Number Generation Using Deterministic Random Bit Generators](https://csrc.nist.gov/pubs/sp/800/90/a/r1/final)
- [IETF RFC 8439 — ChaCha20 Stream Cipher](https://datatracker.ietf.org/doc/html/rfc8439)
- [Rust `rand_chacha` & `getrandom` Crate Documentation](https://docs.rs/rand_chacha/)
