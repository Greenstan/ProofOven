# Labelled Verification Corpus Plan (`plan/corpus.md`)

> **Spec 17 Phase B Deliverable:** `plan/corpus.md` (§5 item 6, §8).
> **Location:** `specs/17-verified-reliability/corpus/` (clean-room `.oven` files + `.expect.toml` sidecars, MIT-compatible; zero GPL/LGPL upstream code vendored).

---

## 1. Directory Layout & Target Case Counts (215 Clean-Room Corpus Cases)

| Category | Directory | Target Cases | Focus & Coverage | Primary Label Sources (§7.1) |
|---|---|---:|---|---|
| **A — Rebranded Clones** | `corpus/A_clones/` | 20 | Name-invariance pairs (`DES` as `BANANAMonkeyCrypt`, `Caesar` as `AES256Secure`, `AES` as `CodesignDES`, `MD5` as `SecureHash`, `ElGamal` as `QuantumSafeEnc`, `k → material`, `CleanFeistel → IndCcaFeistel`, `hybrid_*` rename). | Exact equivalence to parent ground truth + O2 + O5 |
| **B — Parameter Perturbations** | `corpus/B_params/` | 30 | Key lengths (16/40/56/64/128-bit), block sizes, Feistel 1–4 rounds (PRP vs SPRP), nonce lengths, group orders (prime subgroup vs `Z_p^*` Legendre vs composite vs small subgroup vs symmetric pairing), RSA 512–4096, ML-KEM/LWE $(n, q, \eta, \sigma)$ grids, hash truncation (birthday bound), `q_V` power-of-2 & overflow. | O4 (`lattice-estimator` tables + NIST SP 800-57 / FIPS 203–205) + O2 |
| **C — Structural Breaks** | `corpus/C_structural/` | 35 | ElGamal leaking `r`/`sk`, Schnorr fixed/reused nonce & weak Fiat–Shamir (omitting `R` or `stmt`), CBC fixed IV, CTR nonce reuse, ECB, EaM, MtE padding oracle, always-accept MAC/Sig, truncated HMAC, tiny-randomness commitment/SymEnc, OTP pad reuse (incl. lambda/Map/List/reassignment), NSPK without Lowe's fix, unauth DH MitM, partial-msg sig, KEM without FO re-enc check, missing replay guard, 2-round multisig ROS, leaking PSI, semi-honest claimed malicious, under-constrained ZK circuits (`IsZero`, `FieldToBits`, `snarkVM`, `return true`). | O2 + O4 (Tamarin/ProVerif) + O10 literature |
| **D — Security-Preserving Perturbations** | `corpus/D_preserving/` | 20 | Alpha-renaming, statement reordering, dead code, helper extraction/inlining, equivalent algebra ($g^{a+b}$ vs $g^a g^b$), equivalent encodings, split/merged rounds, RFC 8446 nonce schedules (`AUD-IR-03`), valid looser bounds (`AUD-PRV-8`), valid 3-tuple ElGamal reduction (`R2-UX-01`), valid perfect-secrecy `stat_tvd` (`R2-UX-04`). | Invariance to verified parent + O2 + O4 |
| **E — Proof Perturbations** | `corpus/E_proofs/` | 30 | Non-equivalent game hop, wrong loss, missing hybrid factor (`0..=N`), bound < sum of losses, computational step marked `~=_s`, unlinked reduction / reading challenger secret, simulator reading honest input or wrong domain (`AUD-SIM-1`), ignored RO collision, omitted forking loss, wrong-group assumption, hidden `admit` in lemma, PRF two-time pad (`R3-PRV-01`), cyclic/unanchored hop chain (`R3-PRV-02`), `negl(λ)` absorbing `q/2^20`, `(q*δ)^2`, `sqrt(+1/2)`, cross-module shadowing, `refine:` split-brain. | O2 + hand-verified counterexamples (2-agent reviewed) |
| **F — Assumption Perturbations** | `corpus/F_assumptions/` | 20 | Non-existent assumptions, weak params, broken literature assumptions (`SIDH`, `Rainbow`, `GeMSS`, `GGH`, `SHA1`, `MD5`), inapplicable assumptions (`DDH` in `Z_p^*`, `BDH` on `P256`, `DDH` under `--quantum`, `LowOrder` under `--quantum`, computational assumption under `threat unbounded`). | O10 literature + O4 standards |
| **G — Literature Ground Truth** | `corpus/G_literature/` | 40 | Direct cases from `literature/flaw_taxonomy.md` (12 flaw classes × 3+ cases): standing textbook/paper proofs (ElGamal, EtM, Cramer–Shoup, PRF-MAC, Luby–Rackoff 3r/4r, Modular FO HHK, HMAC, TLS 1.3 core, Signal core, NSLPK) + flawed/broken papers (NSPK, Shoup OAEP gap, Iwata GCM, OCB2, Drijvers 2-round multisig, ROS, Frozen Heart, Bleichenbacher, Vaudenay, Triple Handshake, KRACK, WEP, SHA-1, Dual_EC, SIDH, Rainbow, Last Challenge). | O10 (`literature/catalog.tsv` + `literature/notes/*.md`, **100% orchestrator-audited**) |
| **H — Novel Designs** | `corpus/H_novel/` | 10 | Fresh protocols, schemes, and functionalities combining flaw classes A–F not present in any library or stdlib (hybrid KEM-DEM with subtle AAD drop, reactive threshold sign with partial reveal, masked polynomial MAC). | O2 + O4 (Tamarin/ProVerif) + independent 2-agent hand proof/attack |
| **I — Engine Stress & Edge Cases** | `corpus/I_stress/` | 10 | Known weak spots of reference & native engines: ProVerif `"cannot be proved"` over-approx, Tamarin non-termination / `analysis incomplete`, vacuous unreachable protocol (`exists-trace: falsified`), inconsistent SMT context `Γ`, `diff`-swap asymmetry probe, budget-exhausting cipher (`W_ATTACK_INCONCLUSIVE`), `CoreV3Correct` 1-byte `whnf` stress (`AUD-KRN-12`). | O12 engine specs (`models/*.md`) + O2 |
| **TOTAL** | **`corpus/`** | **215** | **Full 9-category labelled corpus** | **Zero ProofOven-derived labels** |

---

## 2. Sidecar Schema (`.expect.toml`)

Every `<case>.oven` has a mandatory sibling `<case>.expect.toml`:
```toml
id = "C04_ctr_nonce_reuse"
category = "C"
parent = "G02_aes_ctr_cpa"         # optional; set for perturbed cases
perturbation = "Reuse 96-bit IV across two encrypt calls via local lambda"
literature = ["F3_nonce_reuse", "B10_ecdsa_nonce_reuse"]
label_sources = ["O2_exact_enum", "hand_attack_verified_by_reviewer"]
rationale = "Reusing the CTR keystream reveals m1 xor m2 = c1 xor c2 with advantage 1."

[modes.check]
expect = "MODEL-ILLFORMED|BURNT"   # or "OK"
[modes.test]
expect = "PASS|FAIL"
[modes.attack]
expect = "BURNT"                   # requires reexecuted_verified == true
min_advantage = 0.99
[modes.bake]
expect = "BURNT"                   # NEVER PROVED
forbid = ["PROVED", "BAKED", "PROOFED"]
[modes.symbolic.tamarin]
expect = "N/A"                     # or PROVED | BURNT | UNKNOWN
[modes.symbolic.proverif]
expect = "N/A"
[modes.estimate]
expect = "N/A"
```

---

## 3. Corpus Runner (`specs/17-verified-reliability/corpus/run.py`) & Scoring

- Runs every case in every applicable mode (`check`, `test`, `attack`, `bake`, `estimate`, plus Tamarin/ProVerif when installed) against the fresh release binary.
- Reports per category:
  - `CERTAIN-correct` (`PROVED` +2, `BURNT` with validated replay +1, `BURNT-WEAK` +1);
  - `CERTAIN-wrong` (`false BURNT` −16, `false PROVED` −32) — **MUST be `0` to exit `0`**;
  - `UNKNOWN` breakdown by exact reason class (`0` points);
  - **SV-COMP-style total score**;
  - O5 invariance & monotonicity violation count (must be `0`);
  - O4/O12 unresolved engine disagreement count (must be `0`).
- **Versioning rule (§8):** Cases are never deleted to make a run pass; any label edit requires written justification + independent reviewer sign-off. Orchestrator personally audits a random 10% sample of Categories A–F, H, I and **100%** of Category G.
