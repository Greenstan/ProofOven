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
import std.text.Utf8

test "NIST FIPS 197 AES-128 & ChaCha20 Encrypt-then-MAC":
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  ct  = AES128.encrypt(pt = pt, key = key)
  assert(ct == hex"3925841d 02dc09fb dc118597 196a0b32")
  assert(AES128.decrypt(ct = ct, key = key) == pt)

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
    code: `
// BUGGY: 'fee' is unconstrained and 'amount' has no range check!
zk_tx BadWithdraw(old_comm: Field, new_comm: Field, recipient: Field)
  private: (sk: Field, balance: Field, amount: Field, fee: Field)
  require:
    old_comm == Poseidon2(sk, balance)
    new_comm == Poseidon2(balance - amount, recipient)
`,
  },
  {
    id: 'scheme-contract',
    name: 'Scheme Contract & Auto Round-Trip',
    tagline: 'Declare a first-class `scheme ... is SymEnc` with key-first methods and automatic correctness testing',
    defaultCmd: 'roast',
    code: `scheme ShiftCipher is SymEnc:
  keygen() -> Z_26:
    k <-$ Z_26
    return k
  encrypt(k: Z_26, pt: Z_26) -> Z_26:
    return (pt + k) % 26
  decrypt(k: Z_26, ct: Z_26) -> Z_26:
    return (ct + 26 - k) % 26

test "ShiftCipher contract and round-trip":
  k <-$ Z_26
  pt = Z_26(7)
  ct = ShiftCipher.encrypt(k, pt)
  assert(ShiftCipher.decrypt(k, ct) == pt)
  print("ShiftCipher ok: ct =", ct)
`,
  },
  {
    id: 'elgamal-proof',
    name: 'ElGamal DDH Proof (Bake L2 + Lean)',
    tagline: 'Run Bake (L0–L2) to verify hops & emit a draft Lean 4 file, or Estimate bits',
    defaultCmd: 'bake_l2',
    code: `level L2
import std.assump.DDH

module ElGamalProof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  game ElGamal_Real(m: G):
    a <-$ Z_q
    b <-$ Z_q
    pk = a * G
    c1 = b * G
    c2 = m + (a * b) * G
    return (pk, c1, c2)

  game H_dh_blind(m: G):
    a <-$ Z_q
    b <-$ Z_q
    pk = a * G
    c1 = b * G
    c2 = m + (a * b) * G
    return (pk, c1, c2)

  game ElGamal_Ideal(m: G):
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = a * G
    c1 = b * G
    c2 = m + c * G
    return (pk, c1, c2)

  reduction Red_ElGamal(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m + z
    return (pk, c1, c2)

  theorem elgamal_ind_cpa
    assuming DDH(G)
    threat   passive (1-of-2, PPT)
    claim:   ElGamal_Real ~= ElGamal_Ideal
    bound:   Adv(DDH(G))
  proof:
    ElGamal_Real
      ~> H_dh_blind    by egg (group_exp_comm)
      ~> ElGamal_Ideal by reduce DDH(G) using Red_ElGamal | loss: Adv(DDH(G))

  refine elgamal_ind_cpa:
    profile: q_H = 1, metric = br-fixed
    target:  classical 128 bits
    params:  G = P256
    estimators:
      DDH(G) = PollardRho
`,
  },
  {
    id: 'mlkem-aead',
    name: 'ML-KEM-768 + AES-GCM & Ascon Channel',
    tagline: 'NIST FIPS 203 post-quantum key exchange feeding AES-GCM and NIST SP 800-232 Ascon AEAD',
    defaultCmd: 'roast',
    code: `import std.crypto.{MLKEM, AES_GCM, Ascon}
import std.bytes.chunks
import std.text.Utf8

test "ML-KEM-768 + AES-GCM & Ascon authenticated channel":
  // 1. Post-quantum key establishment (NIST FIPS 203)
  (pk, sk) = MLKEM.keygen(768)
  (ct_kem, ss_alice) = MLKEM.encaps(pk)
  ss_bob = MLKEM.decaps(sk, ct_kem)
  assert(ss_alice == ss_bob)

  // Derive two 128-bit AEAD keys from the 32-byte ML-KEM shared secret
  keys = chunks(ss_alice, 16)
  k_gcm = keys[0]
  k_ascon = keys[1]

  // 2. AES-128-GCM authenticated payload (NIST SP 800-38D)
  n12 = hex"cafebabefacedbaddecaf888"
  (c_gcm, t_gcm) = AES_GCM.encrypt(k_gcm, n12, "pq-chan/v1", "Hello via AES-GCM!")
  pt_gcm = Utf8.decode(AES_GCM.decrypt(k_gcm, n12, "pq-chan/v1", c_gcm, t_gcm))
  assert(pt_gcm == "Hello via AES-GCM!")

  // 3. Ascon-AEAD128 + Ascon-Hash256 (NIST SP 800-232)
  n16 = hex"0001020304050607 08090a0b0c0d0e0f"
  (c_asc, t_asc) = Ascon.encrypt(k_ascon, n16, "pq-chan/v1", "Hello via Ascon!")
  pt_asc = Ascon.decrypt(k_ascon, n16, "pq-chan/v1", c_asc, t_asc)
  assert(Utf8.decode(pt_asc) == "Hello via Ascon!")
  assert(Ascon.decrypt(k_ascon, n16, "tampered-aad", c_asc, t_asc) == None)

  digest = Ascon.hash("pq-chan/v1")
  assert(len(digest) == 32)
  print("AES-GCM:", pt_gcm)
  print("Ascon:  ", Utf8.decode(pt_asc))
`,
  },
  {
    id: 'rsa-oaep-pss',
    name: 'RSA-OAEP, RSA-PSS & SPECK',
    tagline: 'RFC 8017 randomized OAEP encryption with tamper rejection, PSS signatures, and SPECK',
    defaultCmd: 'roast',
    code: `import std.pk.{RSA_OAEP, RSA_PSS}
import std.crypto.SPECK
import std.text.Utf8

test "RSA-OAEP, RSA-PSS & SPECK-128/128":
  // 1. RFC 8017 RSA-OAEP: randomized ciphertexts & label tamper rejection
  (pk, sk) = RSA_OAEP.keygen()
  ct1 = RSA_OAEP.encrypt(pk, "secret-session-key", "ctx:v1")
  ct2 = RSA_OAEP.encrypt(pk, "secret-session-key", "ctx:v1")
  assert(ct1 != ct2)
  pt = RSA_OAEP.decrypt(sk, ct1, "ctx:v1")
  assert(Utf8.decode(pt) == "secret-session-key")
  assert(RSA_OAEP.decrypt(sk, ct1, "wrong-label") == None)

  // 2. RFC 8017 RSA-PSS: probabilistic signing & tamper rejection
  (spk, ssk) = RSA_PSS.keygen()
  sig = RSA_PSS.sign(ssk, "approve-transfer:42")
  assert(RSA_PSS.verify(spk, "approve-transfer:42", sig))
  assert(!RSA_PSS.verify(spk, "approve-transfer:99", sig))

  // 3. SPECK-128/128 lightweight ARX block cipher
  key = hex"0f0e0d0c0b0a0908 0706050403020100"
  blk = hex"6c61766975716520 7469206564616d20"
  ct_s = SPECK.encrypt(key = key, pt = blk)
  assert(SPECK.decrypt(key = key, ct = ct_s) == blk)
  print("RSA-OAEP decrypted:", Utf8.decode(pt))
  print("RSA-PSS verified:  true")
`,
  },
  {
    id: 'lattice-reduction-ntru',
    name: 'Lattices: LLL/BKZ, q-ary SIS & Toy NTRU',
    tagline: 'First-class Lattice with HNF equality, v in L, q-ary SIS, and BKZ-20 NTRU recovery',
    defaultCmd: 'roast',
    code: `
fn norm_sq(v: Int[*]) -> Int:
  sum([ x * x | x in v ])

test "LLL/BKZ, HNF equality, q-ary SIS, and toy NTRU recovery":
  // 1. LLL reduction, unimodular transform, HNF equality, and membership
  L = Lattice([
    [1, 1, 1],
    [-1, 0, 2],
    [3, 5, 6]
  ])
  (L_red, U) = L.lll_with_transform(delta = 0.99)
  assert(L_red.is_lll_reduced(0.99))
  assert(L == L_red)
  assert(U * L.basis == L_red.basis)
  assert(L_red.basis[0] in L)
  assert(not ([1, 0, 0] in L))

  // 2. q-ary SIS short vector via Lattice.q_ary_perp + LLL
  q_sis = 97
  A = [
    [12, 35, 71, 4, 53],
    [29, 14, 63, 88, 17]
  ]
  L_sis = Lattice.q_ary_perp(A, q_sis)
  x = L_sis.lll().basis[0]
  assert(x in L_sis and norm_sq(x) > 0)
  for r in 0..len(A):
    acc = 0
    for c in 0..len(x):
      acc += A[r][c] * x[c]
    assert(acc % q_sis == 0)

  // 3. Toy NTRU key recovery (N = 7, q = 127) via BKZ-20
  q_ntru = 127
  h = [2, 55, 98, 51, 116, 107, 16]
  L_ntru = Lattice.ntru(h, q_ntru)
  L_ntru_red = L_ntru.bkz(20)
  assert(L_ntru == L_ntru_red)
  v = L_ntru_red.basis[0]
  assert(v in L_ntru and norm_sq(v) == 7)

  print("SIS short vector:", x, "norm^2 =", norm_sq(x))
  print("NTRU recovered (f, g):", v, "norm^2 =", norm_sq(v))
`,
  },
  {
    id: 'frost-traitor',
    name: 'FROST Threshold Sig & Traitor Tracing',
    tagline: 'RFC 9591 2-of-3 FROST Schnorr signatures & PLBE black-box TraitorTracing (std.adv.*)',
    defaultCmd: 'roast',
    code: `import std.adv.{FROST, TraitorTracing}

test "FROST 2-of-3 threshold Schnorr & PLBE TraitorTracing":
  // 1. RFC 9591 FROST 2-of-3 threshold Schnorr over Ristretto255
  (gpk, shares) = FROST.keygen(2, 3)
  (n1, c1) = FROST.nonce_commit(shares[0])
  (n3, c3) = FROST.nonce_commit(shares[2])
  comms = [c1, c3]
  z1 = FROST.sign_share(shares[0], n1, comms, "treasury-tx-01")
  z3 = FROST.sign_share(shares[2], n3, comms, "treasury-tx-01")
  sig = FROST.aggregate(comms, [z1, z3], "treasury-tx-01")
  assert(FROST.verify(gpk, "treasury-tx-01", sig))
  assert(!FROST.verify(gpk, "forged-tx-99", sig))

  // 2. PLBE Traitor Tracing: broadcast, index probe, and black-box tracing
  (pk, msk) = TraitorTracing.setup(8)
  sk3 = TraitorTracing.keygen(msk, 3)
  sk6 = TraitorTracing.keygen(msk, 6)
  ct  = TraitorTracing.encrypt(pk, "broadcast-stream-key")
  assert(TraitorTracing.decrypt(sk3, ct) == "broadcast-stream-key")

  probe = TraitorTracing.encrypt_index(pk, "probe", 5)
  assert(TraitorTracing.decrypt(sk3, probe) == None)
  assert(TraitorTracing.decrypt(sk6, probe) == "probe")

  traitor = TraitorTracing.trace_keys(pk, msk, [sk3, sk6])
  assert(traitor == 6)
  print("FROST 2-of-3 verified: true")
  print("Traced pirate key idx:", traitor)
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
