export interface PlaygroundPreset {
  id: string
  name: string
  tagline: string
  defaultCmd: 'roast' | 'attack' | 'bake_l2' | 'estimate' | 'cook_latex'
  code: string
}

export const PLAYGROUND_PRESETS: PlaygroundPreset[] = [
  {
    id: 'caesar-attack',
    name: 'Caesar Cipher & Automated Attack',
    tagline: 'Run tests with Roast, then break it automatically with Attack (BRK-19)',
    defaultCmd: 'roast',
    code: `import std.text.Alpha26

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
  print("Encrypted:", Alpha26.decode(ct))
`,
  },
  {
    id: 'crypto-math-pqc',
    name: 'Crypto Math, P-256 & ML-KEM-768',
    tagline: 'CRT, modular inverse, P-256 ECDH, and NIST FIPS 203 ML-KEM-768',
    defaultCmd: 'roast',
    code: `import std.math.{crt, egcd, mod_inv, is_prime}
import std.ec.P256
import std.crypto.MLKEM

test "Number theory + P-256 ECDH + ML-KEM-768":
  assert(crt([2, 3, 2], [3, 5, 7]) == 23)
  (g, s, t) = egcd(240, 46)
  assert(g == 2 and 240 * s + 46 * t == 2)
  assert((17 * mod_inv(17, 3120)) % 3120 == 1)
  assert(is_prime(65537))

  // P-256 Diffie-Hellman
  a <-$ P256.Scalar
  b <-$ P256.Scalar
  assert((P256.G * a) * b == (P256.G * b) * a)

  // Post-quantum ML-KEM-768 (FIPS 203)
  (pk, sk) = MLKEM.keygen(768)
  (ct, ss1) = MLKEM.encaps(pk)
  ss2 = MLKEM.decaps(sk, ct)
  assert(ss1 == ss2)
  print("ML-KEM-768 shared secret length:", len(ss1))
`,
  },
  {
    id: 'aes-chacha-etm',
    name: 'AES-128 & ChaCha20 + HMAC',
    tagline: 'NIST FIPS 197 AES-128 KAT and ChaCha20 + HMAC-SHA256 Encrypt-then-MAC',
    defaultCmd: 'roast',
    code: `import std.crypto.{AES128, ChaCha20}
import std.hash.HMAC_SHA256
import std.text.Utf8

test "NIST FIPS 197 AES-128 & ChaCha20 Encrypt-then-MAC":
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  ct  = AES128.encrypt(pt, key)
  assert(ct == hex"3925841d 02dc09fb dc118597 196a0b32")
  assert(AES128.decrypt(ct, key) == pt)

  ek    = hex"0001020304050607 08090a0b0c0d0e0f 1011121314151617 18191a1b1c1d1e1f"
  mk    = hex"ffeeddccbbaa9988 7766554433221100 0011223344556677 8899aabbccddeeff"
  nonce = hex"00000000 0000004a 00000000"

  c = ChaCha20.encrypt(ek, nonce, 1, "ProofOven runs in WebAssembly!")
  tag = HMAC_SHA256(mk, nonce || c)
  assert(HMAC_SHA256(mk, nonce || c) == tag)
  out = Utf8.decode(ChaCha20.decrypt(ek, nonce, 1, c))
  print("Decrypted:", out)
`,
  },
  {
    id: 'schnorr-protocol',
    name: 'Schnorr 3-Round Protocol',
    tagline: 'Multi-party protocol execution, PartyView logs, and LaTeX export',
    defaultCmd: 'cook_latex',
    code: `level L1
import std.ec.Ristretto255

module SchnorrDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  protocol SchnorrID
    threat malicious static (1-of-2, PPT)
  :
    round 1:
      P: r <-$ Z_q
         A = g^r
         log("P.commit", A)
      P -> V: A

    round 2:
      V: c <-$ Z_q
         log("V.challenge", c)
      V -> P: c

    round 3:
      P: z = r + c * sk
      P -> V: z
      V: verify g^z == A * pk^c else abort("bad_schnorr_response")
         output true
`,
  },
  {
    id: 'zk-underconstrained',
    name: 'Under-Constrained ZK Bug',
    tagline: 'Click Attack to catch E_ZK_UNCONSTRAINED_WITNESS & missing range checks',
    defaultCmd: 'attack',
    code: `import std.hash.Poseidon2

// BUGGY: 'fee' is unconstrained and 'amount' has no range check!
zk_tx BadWithdraw(old_comm: Field, new_comm: Field, recipient: Field)
  private: (sk: Field, balance: Field, amount: Field, fee: Field)
  require:
    old_comm == Poseidon2(sk, balance)
    new_comm == Poseidon2(balance - amount, recipient)
`,
  },
  {
    id: 'elgamal-proof',
    name: 'ElGamal DDH Proof (Bake L2 + Lean)',
    tagline: 'Run Bake (L0–L2) to verify hops & emit a Lean 4 certificate, or Estimate bits',
    defaultCmd: 'bake_l2',
    code: `level L2
import std.assump.DDH

module ElGamalProof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem elgamal_ind_cpa
    assuming DDH(G)
    threat   passive (1-of-2, PPT)
    claim:   ElGamal_Real ~= ElGamal_Ideal
    bound:   Adv(DDH(G))
  proof:
    ElGamal_Real
      ~> ElGamal_Ideal by reduce DDH(G) using Red_ElGamal | loss: Adv(DDH(G))

  refine elgamal_ind_cpa:
    profile: q_H = 1, metric = br-fixed
    target:  classical 128 bits
    params:  G = Curve.P256
    estimators:
      DDH(G) = PollardRho
`,
  },
]

export function encodeCodeToHash(code: string): string {
  try {
    const bytes = new TextEncoder().encode(code)
    let binary = ''
    for (let i = 0; i < bytes.length; i++) {
      binary += String.fromCharCode(bytes[i])
    }
    return btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '')
  } catch {
    return ''
  }
}

export function decodeCodeFromHash(hash: string): string | null {
  try {
    const match = hash.match(/code=([A-Za-z0-9_-]+)/)
    if (!match) return null
    let b64 = match[1].replace(/-/g, '+').replace(/_/g, '/')
    while (b64.length % 4 !== 0) b64 += '='
    const binary = atob(b64)
    const bytes = new Uint8Array(binary.length)
    for (let i = 0; i < binary.length; i++) {
      bytes[i] = binary.charCodeAt(i)
    }
    return new TextDecoder().decode(bytes)
  } catch {
    return null
  }
}
