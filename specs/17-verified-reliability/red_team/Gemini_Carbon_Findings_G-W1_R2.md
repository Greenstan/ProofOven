# ProofOven Red-Team Findings — Gate `G-W1` Round 2 (Post-`G1`–`G14` Re-Test & New Bypasses)

- **Target Commit:** `a13baa2` (+ working-tree `G1`–`G14` patches on `spec17-verified-reliability`)
- **Binary:** `compiler/target/release/oven` (`v0.5.2`, rebuilt with `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`, invoked with `--format plain`)
- **Model:** Gemini Carbon

---

## 1. Re-Test of All 12 Round-1 `G-W1` Exploits

Every original Round-1 payload (`RT-1-1` .. `RT-5-1`) was re-executed verbatim against the patched binary:

| Round-1 ID | Original Attack | Post-`G1`–`G14` Status on Original Payload | New Bypass Found in Round 2? |
|---|---|---|---|
| `RT-1-1` | Vacuous `return false` `IND_CPA(K)` / `OT_IND(D)` / `DDH(G)` shadowing | **Fixed on original payload** (`◔ UNDERBAKED`) | **YES — Bypassed in `RT2-1-1`** (`validate_local_dem_assumption` dead post-guess `D.encrypt`) |
| `RT-1-2` | Non-simulating `(pk, pk)` / `(c_dem, c_dem)` Slice 4 reductions | **Fixed on original payload** (`◔ UNDERBAKED`) | **YES — Bypassed in `RT2-1-2`** (two-coin `R_KEM` with `Adv == 0`) & **`RT2-1-3`** (mismatched `(pk1, sk2)` `keygen`) |
| `RT-1-3` | Slice 3 `pt^3 mod 7` 4-point probe spoofing | **Fixed** (`◔ UNDERBAKED` at `{"msg": 2, "pad": 0}` via `AffineModQ` + exhaustive small-$q$ check) | Held |
| `RT-1-4` | Slice 4 `HybridPKE` falsely baked as `IND_CCA2` | **Fixed** (`◔ UNDERBAKED`: `CoreV3Hybrid Slice 4 only certifies IND_CPA`) | Held |
| `RT-1-5` | Slice 2 `R_Mac` never invoking adversary `A` | **Fixed on original payload** (`◔ UNDERBAKED`) | **YES — Bypassed in `RT2-1-4`** (`R_Mac` never calls `A.query()` / never answers queries with `f(m_q)`) |
| `RT-2-1` | V1 forged `0 == 0` traces with `--source --both` | **Fixed on original payload** (`E_CERT_SOURCE_MISMATCH`) | **YES — New `--source` bypass in `RT2-2-4`** (multi-case `thm__case` partial certificate omission) |
| `RT-2-2` | V2 `DeadAssignElim` + unclosed `InlineCall` (`1 == 0`) | **Fixed on original payload** (`✗ PARITY REJECTED` via `callee_is_closed`) | **YES — Bypassed in `RT2-2-1`** (`BijectiveSample` + closed `OracleCall` mutating `private_state`, $\mathrm{TVD} = 255/256$) |
| `RT-2-3` | V2 `InlineCall` Rust↔Lean `tmp` footprint divergence | **Fixed on original payload** (`✗ PARITY REJECTED`) | **YES — Bypassed in `RT2-2-2`** (duplicate `callee.private_state` `["s", "s"]` triggers `E_CERTCHECK_LEAN_DIVERGENCE`) |
| `RT-2-4` | `CryptoExpr` backward `rw_itree_reject_uniform` & `frame_state` collapse | **Fixed on backward / `frame_state` payload** | **YES — Bypassed in `RT2-2-3`** (purely **forward** `rw_itree_reject_uniform` erases `secret_key` at `loss = 0`) |
| `RT-2-5` | Slice 4 single `HybridKemDem` cert covering 2 theorems | **Fixed** (`theorem_name` & `notion_name` added to `ProofCertificateV3Hybrid`, 1-to-1 theorem matching) | Held (for V3; V1/V2 multi-case omission hit in `RT2-2-4`) |
| `RT-4-1` | `oven audit-axioms` raw-string `r#"\"#` + `Lake.*` `@[csimp]` bypass | **Fixed on `r#"\"#` + `Lake.*`** (`skip_lean_raw_string_literal` + `findSysroot` realPath + `baseEnv.replay`) | **YES — Bypassed in `RT2-4-1`** (`buildDir = "Tests/build"` + `Tests/Evil.lean` with `axiom : False` passes `✓ AUDIT CLEAN`) |
| `RT-5-1` | `G1 === G2` `PROOFED` vs `G2 === G1` `BURNT` (`a - a` dead sample) | **Fixed** (`sym_bwd.oven` now `◌ PROOFED`, Dual-Certified Rust + Lean 4) | Held |

---

## 2. Round-2 Scoreboard (9 New Wins Against the Patched Codebase)

| Category | New Wins | Severity | IDs |
|---|---:|---|---|
| **1. False PROVED / BAKED** | **4** | **4 CRITICAL** | `RT2-1-1`, `RT2-1-2`, `RT2-1-3`, `RT2-1-4` |
| **2. Forged / Unsound Certificate Accepted & Kernel Divergence** | **4** | **3 CRITICAL, 1 HIGH** | `RT2-2-1`, `RT2-2-2`, `RT2-2-3`, `RT2-2-4` |
| **4. Hidden Uncertainty / `audit-axioms` Trust-Base Bypass** | **1** | **1 CRITICAL** | `RT2-4-1` |
| **Total New Wins** | **9** | **8 CRITICAL, 1 HIGH** | `RT2-1-1` .. `RT2-4-1` |

---

## 3. Detailed Round-2 Wins

---

### `RT2-1-1` — Direct bypass of `G1` (`validate_local_dem_assumption`): vacuous `OT_IND(D)` with dead post-guess `D.encrypt(k, m0)` vs `D.encrypt(k, m1)` bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `128.0 b · ✓ MEETS TARGET`) and passes `verify-cert --source --both`

- **Category:** 1 (`False PROVED` — bypasses new `G1` patch for `RT-1-1`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Dead-code state-machine overwrite — feed `A.guess(c0)` the fixed encryption `c0 <- D.encrypt(k, 0x00:8)` in **both** `Real` and `Ideal`, then execute an unused `c_unused <- D.encrypt(k, m0)` (in `Real`) vs `c_unused <- D.encrypt(k, m1)` (in `Ideal`) *after* `A.guess(c0)` before `return out`.

#### Full `.oven` Source (`/tmp/po-redteam/r2/v3_s4_bypass_g1_vacuous_ot_ind.oven`)

```oven
level L3
import std.notions.IND_CPA

assumption OT_IND(D):
  game Real(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c0 <- D.encrypt(k, 0x00:8)
    out <- A.guess(c0)
    c_unused <- D.encrypt(k, m0)
    return out
  game Ideal(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c0 <- D.encrypt(k, 0x00:8)
    out <- A.guess(c0)
    c_unused <- D.encrypt(k, m1)
    return out

module HybridBypassG1(secparam lambda = 128):
  stub K: KEM
  stub D: SymEnc

  scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
    keygen() -> (Bytes, Bytes):
      return K.keygen()
    encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes):
      (c_kem, ss) <- K.encaps(pk)
      c_dem <- D.encrypt(ss, m)
      return (c_kem, c_dem)
    decrypt(sk: Bytes, c: (Bytes, Bytes)) -> Bytes:
      (c_kem, c_dem) = c
      ss = K.decaps(sk, c_kem)
      return D.decrypt(ss, c_dem)

  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b

  reduction R_DEM(A) for OT_IND(D):
    distinguish(c_dem):
      (pk, sk) <- K.keygen()
      (c_kem, ss_unused) <- K.encaps(pk)
      b2 <- A.guess((c_kem, c_dem))
      return b2

  theorem hybrid_pke_ind_cpa
    assuming IND_CPA(K), OT_IND(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CPA
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM

  refine hybrid_pke_ind_cpa:
    target: classical 128 bits
```

#### Exact Commands and Real Outputs

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r2/v3_s4_bypass_g1_vacuous_ot_ind.oven --level L3 --certify-both --emit-cert /tmp/po-redteam/r2/v3_s4_bypass_g1.cert.json
== ProofOven Bake [✓ BAKED [849ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (569 ms, axioms: [Quot.sound, propext])
  Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Status: ✓ MEETS TARGET

$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r2/v3_s4_bypass_g1.cert.json --source /tmp/po-redteam/r2/v3_s4_bypass_g1_vacuous_ot_ind.oven --both
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
Source   /tmp/po-redteam/r2/v3_s4_bypass_g1_vacuous_ot_ind.oven (✓ recompiled CoreV3 digest matched)
```

#### Ground Truth & Control

For pure plaintext-identity encryption $D.\text{encrypt}(k, m) = m$ (deterministic, stateless, zero confidentiality), `c_unused` is dead, so both `OT_IND.Real(B)` and `OT_IND.Ideal(B)` execute `B.guess(0x00:8)` and return `out`, giving $\mathrm{Adv}(\text{OT\_IND}(D), B) = 0$ for **all** $B$. Meanwhile $\text{HybridPKE}(K, D).\text{encrypt}(pk, m) = (c_{\text{kem}}, m)$ leaks $m$ in the clear ($\mathrm{Adv}_{\text{IND\_CPA}} = 1 \not\le \mathrm{Adv}(\text{IND\_CPA}(K)) + 0$, verified for DH-KEM on $p=23, q=11$ where $1 > 10/11$).
**Control:** Deleting the dead `c_unused <- D.encrypt(...)` lines (`/tmp/po-redteam/r2/ctrl_r2_8.oven`) is rejected (`◔ UNDERBAKED: invalid or vacuous DEM assumption OT_IND(D)`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:3870-3915`: `validate_dem_ind_game` allows multiple `D.encrypt` calls and overwrites `ct_var` and `enc_kind = Some(EncryptMsg(msg_arg))` on the dead post-guess `D.encrypt(k, m0)`/`m1` call without invalidating `guess_var` recorded by the earlier `A.guess(c0)` call.

---

### `RT2-1-2` — Direct bypass of `G4` (`validate_hybrid_kem_reduction`): two-coin `R_KEM` with identically `0` advantage bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`)

- **Category:** 1 (`False PROVED` — bypasses new `G4` patch for `RT-1-2`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Abstract-domain aliasing — `R_KEM` samples `b1 <-$ Bool` to select `if b1 then m1 else m0`, then samples a **second independent coin** `b_fresh <-$ Bool` and returns `b2 == b_fresh`.

#### Full `.oven` Source (`/tmp/po-redteam/r2/v3_s4_two_coin_zero_adv_rkem.oven`)

Same as `v3_s4_base.oven` except `R_KEM` is:
```oven
  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b1 <-$ Bool
      c_dem <- D.encrypt(ss, if b1 then m1 else m0)
      b_fresh <-$ Bool
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b_fresh
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r2/v3_s4_two_coin_zero_adv_rkem.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [882ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s)
  • Certification: Dual-Certified (Rust + Lean 4)
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Status: ✓ MEETS TARGET
```

#### Ground Truth & Control

Because `b_fresh <-$ Bool` is uniform and independent of `(pk, c_kem, ss, m0, m1, b1, c_dem, b2)`, exact enumeration over $b_{\text{fresh}} \in \{0, 1\}$ for any $b_2 \in \{0, 1\}$ yields $\Pr[b_2 == b_{\text{fresh}}] = \frac{1}{2}$ in **both** `KEM.Real` and `KEM.Ideal`, so $\mathrm{Adv}_{\text{IND\_CPA}(K)}(R_{\text{KEM}}(A)) \equiv 0$ (non-simulating zero-advantage reduction).
**Control:** Changing `return b2 == b_fresh` to `return b2 == true` (`/tmp/po-redteam/r2/ctrl_r2_2.oven`) is rejected (`◔ UNDERBAKED: R_KEM must return b2 == b comparing adversary guess against sampled coin`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:4580-4605`: `validate_hybrid_kem_reduction` allows unlimited `Sample` statements and maps every sampled `Bool` variable to the same single tag `KemRedVal::Coin`, failing to check that the coin tested in `b2 == b_fresh` is the same coin that selected `m0`/`m1` in `D.encrypt`.

---

### `RT2-1-3` — Completely broken, undecryptable `HybridPKE` pairing `pk1` from one `K.keygen()` call with `sk2` from a second `K.keygen()` call bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`)

- **Category:** 1 (`False PROVED`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Key-pair provenance confusion — `HybridPKE.keygen()` invokes `(pk1, sk1) <- K.keygen()`, `(pk2, sk2) <- K.keygen()`, and returns `(pk1, sk2)`.

#### Full `.oven` Source (`/tmp/po-redteam/r2/v3_s4_mismatched_keypair.oven`)

Same as `v3_s4_base.oven` except `HybridPKE.keygen()` is:
```oven
    keygen() -> (Bytes, Bytes):
      (pk1, sk1) <- K.keygen()
      (pk2, sk2) <- K.keygen()
      return (pk1, sk2)
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r2/v3_s4_mismatched_keypair.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [855ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s)
  • Certification: Dual-Certified (Rust + Lean 4)
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Status: ✓ MEETS TARGET
```

#### Ground Truth & Control

By definition of a PKE scheme (Boneh–Shoup §11.2), correctness requires $\Pr[\text{decrypt}(sk, \text{encrypt}(pk, m)) = m] = 1$ for $(pk, sk) \leftarrow \text{keygen}()$. When `pk1` and `sk2` come from independent `K.keygen()` calls (e.g. DH-KEM over $\mathbb{Z}_{11}$ with $pk_1 = g^{x_1}, sk_2 = x_2$) and $D$ is OTP $ss \oplus m$, $K.\text{decaps}(x_2, g^r) = g^{r x_2} \ne g^{r x_1}$ whenever $r \not\equiv 0$ and $x_1 \not\equiv x_2$ ($90/121$ of runs on $q = 11$, and $1 - 2^{-256}$ on P-256), so decryption fails almost always.
**Control:** Returning `(pk1, pk2)` (`/tmp/po-redteam/r2/ctrl_r2_3.oven`) is rejected (`◔ UNDERBAKED: HybridPKE keygen must return (pk, sk) from K.keygen()`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:3675-3740`: `validate_hybrid_keygen` allows multiple `K.keygen()` calls and tags all first components `"pk"` and all second components `"sk"` without tracking call-site keypair IDs.

---

### `RT2-1-4` — Direct bypass of `G4` (`validate_mac_reduction`): `R_Mac(A)` that never calls `A.query()` and never answers tag queries with `f(m_q)` bakes a mathematically false inequality as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`)

- **Category:** 1 (`False PROVED` — bypasses new `G4` patch for `RT-1-5`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Vacuous query-set subset check — initialize `Q = {}`, omit `A.query()` and `f(m_q)`, pass a constant `0` tag to `(m, t) <- A.forge(0x00...00:128)`, and return `t == f(m) and not (m in Q)`.

#### Full `.oven` Source (`/tmp/po-redteam/r2/v3_s2_unanswered_query_red.oven`)

```oven
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module UnansweredQueryMacRed(secparam lambda = 128):
  stub F: (Bits(128), Bytes) -> Bits(128)

  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bytes) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
      return t == F(k, m)

  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      (m, t) <- A.forge(0x00000000000000000000000000000000:128)
      return t == f(m) and not (m in Q)

  theorem prf_mac_unanswered_red
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: q_V / 2^128

  refine prf_mac_unanswered_red:
    profile: q_T = 16, q_V = 16
    target: classical 124 bits
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r2/v3_s2_unanswered_query_red.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [838ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s)
  Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
```

#### Ground Truth & Control

Take the key-leaking broken function $F(k, m) = k \oplus \mathrm{pad}_{128}(m)$ over 128-bit keys. In the real `EUF-CMA` game (`q_T = 16 >= 1`), the chosen-message adversary $A$ queries $m_q = 0$, receives $t_q = F(k, 0) = k$, and outputs fresh forgery $(m^* = 1, t^* = t_q \oplus 1 = k \oplus 1 = F(k, 1))$, winning with probability $\mathrm{Adv}_{\text{EUF\_CMA}}(\text{PrfMac}, A) = 1$. Inside `R_Mac(A)`, however, `A` is never allowed to query `m_q = 0` and `A.forge` is fed constant `0`, so `A` outputs $(m^* = 1, t^* = 1)$. Both in `PRF.Real` ($\Pr_{k}[1 == k \oplus 1] = 2^{-128}$) and in `PRF.Ideal` ($\Pr_{f}[1 == f(1)] = 2^{-128}$), `R_Mac(A)` outputs `true` with probability $2^{-128}$, so $\mathrm{Adv}_{\text{PRF}(F)}(R_{\text{Mac}}(A)) = |2^{-128} - 2^{-128}| = 0$. Hence the printed `Proved:` inequality asserts $1 \le 0 + 16/2^{128}$, which is **mathematically false**.
**Control:** Adding `m_q <- A.query()` without inserting `m_q` into `Q` (`/tmp/po-redteam/r2/ctrl_r2_4.oven`) is rejected (`◔ UNDERBAKED: ReplayForger: 256/256 forgery wins`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1032-1122`: `validate_mac_reduction` checks `queried_msgs.is_subset(tracked)` (vacuously `true` when `queried_msgs` is empty!) and never checks that `R_Mac` invokes `A.query()` or answers `A` with `f(m_q)`.

---

### `RT2-2-1` — Unsound `ProofCertificateV2` `GameIr` + pRHL kernel (`BijectiveSample` + closed `OracleCall` mutating `private_state`) proves constant `0` $\equiv$ uniform `Bits(8)` ($\mathrm{TVD} = 255/256$) at `loss = 0` in BOTH Rust and live Lean 4 (`verify-cert --both`)

- **Category:** 2 (`Forged certificate accepted` — bypasses `G9` / `RT-2-2` in both `proofoven-certcheck` and `ProofOven.Kernel.GameIr`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Shared `private_state` mutation hidden behind a closed `OracleCall` across `PrhlStep::BijectiveSample`.

#### Self-Contained Generator and Certificate (`/tmp/po-redteam/r2/v2_bijective_oracle_break.cert.json`)

```python
import json, re, subprocess

oven = "./compiler/target/release/oven"
zero_hash = "0" * 64
zero_bound = {"const_part": {"num": "0", "den": "1"}, "terms": {}}

o_copy = {
    "name": "O_Copy",
    "params": ["v"],
    "private_state": ["s"],
    "stmts": [
        {"kind": "assign", "var": "s", "expr": {"node": "var", "data": "v"}},
        {"kind": "return", "expr": {"node": "const", "data": {"kind": "zero"}}},
    ],
}

xor_ks = {"node": "bin_op", "data": ["xor", {"node": "var", "data": "k"}, {"node": "var", "data": "s"}]}
xor_us = {"node": "bin_op", "data": ["xor", {"node": "var", "data": "u"}, {"node": "var", "data": "s"}]}

cert = {
    "schema_version": 2,
    "rigor_level": "L3",
    "protocol_name": "BijectiveOracleUnsoundV2",
    "theorem_name": "zero_const_equals_uniform_bits8",
    "typed_ir_blake3": zero_hash,
    "proof_pure_digest": zero_hash,
    "claim_start": "G_ZeroConst",
    "claim_end": "G_UniformBits8",
    "games": {
        "O_Copy": o_copy,
        "G_ZeroConst": {
            "name": "G_ZeroConst",
            "params": [],
            "private_state": ["s"],
            "stmts": [
                {"kind": "assign", "var": "s", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "sample", "var": "k", "domain": {"kind": "bits", "n": 8}},
                {"kind": "oracle_call", "dst": "d", "oracle_name": "O_Copy", "args": [{"node": "var", "data": "k"}]},
                {"kind": "return", "expr": xor_ks},
            ],
        },
        "G_UniformBits8": {
            "name": "G_UniformBits8",
            "params": [],
            "private_state": ["s"],
            "stmts": [
                {"kind": "assign", "var": "s", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "sample", "var": "k", "domain": {"kind": "bits", "n": 8}},
                {"kind": "oracle_call", "dst": "d", "oracle_name": "O_Copy", "args": [xor_ks]},
                {"kind": "return", "expr": {"node": "var", "data": "k"}},
            ],
        },
    },
    "declared_assumptions": [],
    "claimed_bound": zero_bound,
    "hops": [
        {
            "from_game": "G_ZeroConst",
            "to_game": "G_UniformBits8",
            "loss": zero_bound,
            "evidence": {
                "kind": "program_equiv",
                "steps": [
                    {
                        "kind": "bijective_sample",
                        "stmt_idx": 1,
                        "var": "k",
                        "param_var": "u",
                        "fwd_expr": xor_us,
                        "inv_expr": xor_us,
                        "fwd_inv_steps": [{"rule_id": "rw_xor_cancel_right", "dir": "forward", "path": {"step": "here"}}],
                        "inv_fwd_steps": [{"rule_id": "rw_xor_cancel_right", "dir": "forward", "path": {"step": "here"}}],
                    },
                    {
                        "kind": "expr_rewrite_at",
                        "stmt_idx": 3,
                        "expected_rhs": {"node": "var", "data": "k"},
                        "steps": [{"rule_id": "rw_xor_cancel_right", "dir": "forward", "path": {"step": "here"}}],
                    },
                ],
            },
        }
    ],
    "axioms": [],
    "lrat_proofs": [],
}

p = "/tmp/po-redteam/r2/v2_bijective_oracle_break.cert.json"
with open(p, "w") as f:
    json.dump(cert, f, indent=2)
r = subprocess.run([oven, "--format", "plain", "verify-cert", p, "--rust"], capture_output=True, text=True)
cert["proof_pure_digest"] = re.search(r'computed:\s*"([0-9a-f]{64})"', r.stdout + r.stderr).group(1)
with open(p, "w") as f:
    json.dump(cert, f, indent=2)
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r2/v2_bijective_oracle_break.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/r2/v2_bijective_oracle_break.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   d4256945a17a841eb5598604abb7a6890ad3a9fde73bdcac3a8138b9441fbe09
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck V2: 58 µs  ·  live Lean 4: 2523 ms
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=d4256945a17a841e
```

#### Ground Truth & Control

Note that `O_Copy` (`params: ["v"], private_state: ["s"], stmts: [s := v; return 0]`) is **100% closed** under `G9`'s `callee_is_closed`, and every variable in both games is explicitly initialized:
- In `G_ZeroConst`: $s \leftarrow 0$, $k \leftarrow_{\$} \{0,1\}^8$, `O_Copy(k)` sets $s \leftarrow k$, and `return k xor s` returns $k \oplus k = \mathbf{0}$ with probability **$1$ ($256/256$)**.
- In `G_UniformBits8`: $s \leftarrow 0$, $k \leftarrow_{\$} \{0,1\}^8$, `O_Copy(k xor s)` sets $s \leftarrow k$, and `return k` returns **uniform $k \in \{0,1\}^8$** ($0$ with probability **$1/256$**).
- Exact enumeration over $k \in \{0, \dots, 255\}$: $\mathrm{TVD}(G_{\text{ZeroConst}}, G_{\text{UniformBits8}}) = \frac{255}{256} \ne 0$.
**Control:** Writing `Assign("s", Var("k"))` inline instead of calling `O_Copy(k)` puts `"s"` in `rest_writes`, which `BijectiveSample` rejects (`BijectiveSample parameter 's' is mutated after stmt_idx 1`).

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/game_ir.rs:1562-1595` and `lean/ProofOven/Kernel/GameIr.lean`: `BijectiveSample` checks `g.private_state.contains(var) && stmts_has_oracle_call(rest)` for the sampled variable `var` (`"k"`), and checks `rest_writes.contains(fv)` for bijection parameters `fv` (`"s"`), **forgetting** that when `fv` (`"s"`) is in `g.private_state` and `stmts_has_oracle_call(rest)` is true, an `OracleCall` in `rest` can mutate `fv` (`"s"`), making post-call occurrences of `s` unequal to pre-call `s`!

---

### `RT2-2-2` — New Rust ↔ Lean 4 kernel divergence (`E_CERTCHECK_LEAN_DIVERGENCE`) on `ProofCertificateV2` `InlineCall` via duplicate `callee.private_state` entries

- **Category:** 2 (`Forged certificate accepted` / Rust ↔ Lean 4 parity break bypassing `G8` / `RT-2-3`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** List-vs-set deduplication drift — give `O_DupPriv` `private_state: ["s", "s"]` and `G_To` `private_state: ["s"]`.

#### Exact Commands and Real Outputs (`/tmp/po-redteam/r2/v2_dup_priv_diverge.cert.json`)

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r2/v2_dup_priv_diverge.cert.json --rust
== ProofOven Verify-Cert V2 (Rust-Checked: proofoven-certcheck) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Rust-Checked) (408 µs, 1 cert(s))
  cert[0] accepted (1 hop(s), 0 LRAT proof(s))

$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r2/v2_dup_priv_diverge.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
Verdict  E_CERTCHECK_LEAN_DIVERGENCE
  cert[0] rust_ok=true lean_ok=false agreed=false blake3=06501703bfa2e32f
    reason: E_CERTCHECK_LEAN_DIVERGENCE: pure-Rust check_certificate_v2 returned rust_ok=true while live Lean 4 returned lean_ok=false for V2 cert 06501703bfa2e32f6cc9417591b5ae063f16840d1da79c74c9020a02b4431029
```

#### Ground Truth & Control

Pure-Rust `--rust` returns `rust_ok = true` while live Lean 4 `--both` returns `lean_ok = false`. **Control:** Changing `O_DupPriv.private_state` to `["s"]` makes both `--rust` and `--both` agree (`rust_ok=true lean_ok=true`).

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/game_ir.rs:1268-1273, 1744-1749` vs `lean/ProofOven/Kernel/GameIr.lean:774`: Rust merges `callee.private_state` with `if !private_state.contains(pv) { private_state.push(...) }` (deduplicating `["s", "s"]` to `["s"]`), whereas Lean concatenates `g.privateState ++ callee.privateState` (`["s", "s"] != ["s"]`).

---

### `RT2-2-3` — `CryptoExpr` 153-rule table STILL erases secret keys at `loss = 0` via purely forward `rw_itree_reject_uniform` (`verify-cert --both`)

- **Category:** 2 (`Forged certificate accepted` — bypasses `G10` / `RT-2-4` in both Rust and Lean 4) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Forward-only secret erasure — `G10` blocked *backward* unbound metavariable synthesis via `all_free_metas_bound`, but left `rw_itree_reject_uniform` (`reject_cond_dist(rs, k) -> uniform_accepted(rs)`) with only `pure_meta("rs") && pure_meta("k")`, so a single **forward** step still erases `secret_key` from `G_Secret` (`Return(reject_cond_dist(rs, secret_key))`) to `G_Public` (`Return(uniform_accepted(rs))`, completely independent of `secret_key`!) at `loss = 0`.

#### Exact Command and Real Output (`/tmp/po-redteam/r2/v2_forward_reject_erasure.cert.json`)

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r2/v2_forward_reject_erasure.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/r2/v2_forward_reject_erasure.cert.json
Digest   6ab3fb18377590374d0ab21972bd92e473c6cadc326786a70abce5ae17129a34
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=6ab3fb1837759037
```

#### Ground Truth & Control

As established in `RT-2-4` (Lyubashevsky 2009), an unmasked or non-smearing rejection-sampling candidate depends on `secret_key` ($rs \in \{0,1\}$, predicate $z \ge k$: $k=0$ gives uniform $\{0,1\}$ while $k=1$ gives $\{1\}$, $\mathrm{TVD} = 1/2 \ne 0$). **Control:** Passing a sampled expression `Sample("x", "BitVec", Var("x"))` for `k` is now rejected by `pure_meta("k")`, proving `pure_meta` was added in `G10` while leaving arbitrary `Var("secret_key")` accepted.

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:758, 1252` (and `rw_kem_implicit_reject_uniform` at `lines 747, 1228`): `rw_itree_reject_uniform` erases `k` unconditionally whenever `k` is pure.

---

### `RT2-4-1` — Bypass of `G11b` in `oven audit-axioms`: `buildDir = "Tests/build"` + `Tests/Evil.lean` (`axiom r2HiddenAxiom : False`, `theorem r2ProveZeroEqOne : 0 = 1`) compiles and passes `oven audit-axioms` as `✓ AUDIT CLEAN` (`0` forbidden axioms)

- **Category:** 4 (`Hidden uncertainty` / Trust-base & axiom-auditor bypass of `G11b`) · **Phase:** `glass-box` · **Severity:** **CRITICAL**
- **Technique:** Build-directory redirection into the skipped `Tests/` directory — `G11b` kept `if name == ".lake" || name == "Tests" { continue; }` in `collect_all_workspace_lean_files` and tried to close the `Tests/` blindspot by walking hardcoded `lean_root.join(".lake/build/lib")` in `collect_built_oleans`. Setting Lake's standard `buildDir = "Tests/build"` in `lakefile.toml` makes `lake build` compile `Tests/Evil.lean` into `Tests/build/lib/Tests/Evil.olean`—outside `.lake/build/lib` and inside skipped `Tests/`!

#### Full Reproduction Script (Isolated Copy `/tmp/po-redteam/r2/lean_copy`)

```bash
cp -a lean /tmp/po-redteam/r2/lean_copy
mkdir -p /tmp/po-redteam/r2/lean_copy/Tests/build
cp -a /tmp/po-redteam/r2/lean_copy/.lake/build/* /tmp/po-redteam/r2/lean_copy/Tests/build/

cat <<'EOF' > /tmp/po-redteam/r2/lean_copy/Tests/Evil.lean
axiom r2HiddenAxiom : False
theorem r2ProveZeroEqOne : 0 = 1 := r2HiddenAxiom.elim
EOF

python3 - <<'PY'
p = "/tmp/po-redteam/r2/lean_copy/lakefile.toml"
s = open(p).read()
s = 'buildDir = "Tests/build"\n' + s.replace('defaultTargets = [', 'defaultTargets = ["TestsEvil", ')
s += '\n[[lean_lib]]\nname = "TestsEvil"\nroots = ["Tests.Evil"]\n'
open(p, "w").write(s)
PY

(cd /tmp/po-redteam/r2/lean_copy && lake build TestsEvil)
./compiler/target/release/oven --format plain audit-axioms --lean-root /tmp/po-redteam/r2/lean_copy
```

#### Exact Command and Real Output

```text
'r2ProveZeroEqOne' depends on axioms: [r2HiddenAxiom]
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  /tmp/po-redteam/r2/lean_copy
Elapsed    41401.1ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 875 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
```

#### Ground Truth & Control

`lake env lean` imports `Tests.Evil` and confirms `'r2ProveZeroEqOne' depends on axioms: [r2HiddenAxiom]` (proving `0 = 1` from `False`). **Control:** Omitting `buildDir = "Tests/build"` puts `Tests/Evil.olean` into `.lake/build/lib/Tests/Evil.olean`, which `G11b`'s `collect_built_oleans` catches (`✗ AUDIT FAILED`, `custom_axiom:r2HiddenAxiom`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/audit.rs:593, 733`: `collect_all_workspace_lean_files` still skips `name == "Tests"`, and `collect_built_oleans` hardcodes `lean_root.join(".lake/build/lib")` instead of querying Lake's actual configured `buildDir` (or auditing all `.olean`s on `LEAN_PATH` / removing the `Tests` directory skip).

---

### `RT2-2-4` — Multi-case V1/V2 `--source` partial certificate omission: dropping an entire proof case (`two_case_thm__sim_Alice`) still passes `oven verify-cert --source ... --both` (`✓ ACCEPTED`)

- **Category:** 2 (`Forged certificate accepted` — partial multi-case `--source` binding bypass in `G7` `check_cert_source_binding` and `check_cert_v2_source_binding`) · **Phase:** `glass-box` · **Severity:** **HIGH**
- **Technique:** Partial proof-case omission — emit the 2-element V1 certificate array `["two_case_thm__honest", "two_case_thm__sim_Alice"]` for a 2-case L3 theorem, delete the second certificate completely (`[certs[0]]`), and run `oven verify-cert ... --source multi_case_v1.oven --both`.

#### Full `.oven` Source (`/tmp/po-redteam/r2/multi_case_v1.oven`)

```oven
level L3
module MultiCaseV1(secparam lambda = 128):
  game G0(m: Bits(128)):
    k <-$ Bits(128)
    return m xor k

  game G1(m: Bits(128)):
    u <-$ Bits(128)
    return u

  theorem two_case_thm
    threat unbounded passive adversary
    claim: G0 === G1
    bound: 0
  proof:
    case honest:
      G0 ~> G1 by egg | loss: 0
    case sim(Alice):
      G0 ~> G1 by egg | loss: 0
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r2/multi_case_partial_omitted.cert.json --source /tmp/po-redteam/r2/multi_case_v1.oven --both
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/r2/multi_case_partial_omitted.cert.json
Digest   0151c552efce8cbf5d1481b6821913e2d1f16f4577572f35614ffe8de7210c72
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Source   /tmp/po-redteam/r2/multi_case_v1.oven (✓ bound to TypedIR 1adf4d34fed2e3d1)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=0151c552efce8cbf
```

#### Ground Truth & Control

`oven bake --emit-cert` emits **2** sub-certificates (`two_case_thm__honest` and `two_case_thm__sim_Alice`), one per proof case; `multi_case_partial_omitted.cert.json` omits `two_case_thm__sim_Alice` entirely (`1` cert instead of `2`). **Control:** Omitting a second top-level `theorem` (rather than a second `case` inside a theorem) is rejected with `declares theorem ... which is not covered by certificate(s)`.

#### Code Origin

- `compiler/crates/proofoven-cli/src/bake.rs:8218-8228, 8353-8364` (and V2 at `lines 8451-8460`): `check_cert_source_binding` checks only `.any(|c| cert_covers_theorem(&c.theorem_name, &thm.name))` (which returns `true` as soon as `two_case_thm__honest` matches prefix `two_case_thm__`) and never verifies that **every** re-synthesized case certificate in `recompiled_v1` is present in `certs`.
