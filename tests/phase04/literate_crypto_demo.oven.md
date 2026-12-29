# ProofOven Literate Cryptography Demo

This literate `.oven.md` notebook demonstrates stateful cross-cell execution in
`oven kernel`, combining modular arithmetic, symmetric primitives (`SHA256` and
`AES128`), and elliptic-curve group identities (`P256`).

## Cell 1: Number-Theoretic Helpers (`std.math`)

We import `crt`, `egcd`, and `mod_inv` from `std.math`, verify classic number
theory identities, and define a reusable helper function `rsa_crt_recombine`
that remains live in subsequent cells.

```oven
import std.math.{crt, egcd, mod_inv}

fn rsa_crt_recombine(sp: Int, sq: Int, p: Int, q: Int) -> Int:
  return crt([sp, sq], [p, q])

x = crt([2, 3, 2], [3, 5, 7])
assert(x == 23, "CRT result must be 23")

(g, s, t) = egcd(240, 46)
assert(g == 2, "gcd(240, 46) must be 2")
assert(240 * s + 46 * t == g, "Bezout identity must hold")

inv = mod_inv(17, 3120)
assert((17 * inv) % 3120 == 1, "modular inverse check failed")
print("Cell 1 OK: x=", x, "inv=", inv)
```

## Cell 2: Cross-Cell Call + `SHA256` & `AES128` Round-Trip

Cell 2 calls `rsa_crt_recombine` defined in Cell 1, derives a 128-bit key and
plaintext block from `SHA256`, and verifies an `AES128` encrypt/decrypt
round-trip.

```oven
import std.hash.SHA256

recombined = rsa_crt_recombine(2, 3, 3, 5)
assert(recombined == 8, "cross-cell rsa_crt_recombine failed")

key = SHA256("proofoven-literate-key")[0 : 128]
pt  = SHA256("proofoven-literate-msg")[0 : 128]
ct  = AES128.encrypt(pt = pt, key = key)
dec = AES128.decrypt(ct = ct, key = key)
assert(dec == pt, "AES128 encrypt/decrypt round-trip failed")
print("Cell 2 OK: recombined=", recombined, "aes_roundtrip=true")
```

## Cell 3: `P256` Elliptic-Curve Group Identity

Finally, we verify scalar additivity and Diffie-Hellman commutativity on
NIST `P256`.

```oven
import std.ec.P256

a <-$ P256.Scalar
b <-$ P256.Scalar
P = P256.G * a
Q = P256.G * b

assert(P + Q == P256.G * (a + b), "P256 scalar additivity failed")
assert(Q * a == P * b, "P256 Diffie-Hellman commutativity failed")
assert(P + P256.identity() == P, "P256 additive identity failed")
print("Cell 3 OK: P256 group identities verified")
```
