# Cryptographic Proof & Scheme Flaw Taxonomy (Phase A3)

This taxonomy catalogs the structural ways cryptographic proofs, schemes, protocols, and automated verifications fail in the peer-reviewed literature (`specs/17-verified-reliability/literature/catalog.tsv`), mapping every failure mode to:
1. **Historical & recent literature examples** (verifiable DOIs / IACR ePrint / arXiv / ISBN / CVEs in `specs/17-verified-reliability/literature/notes/flaw_*.md`),
2. **ProofOven checks** (existing vs. planned across Waves W1–W7 of `specs/17-verified-reliability/orchestrator_prompt.md` §10),
3. **Validation oracles** (§7 `O1`–`O12`), and
4. **At least 3 concrete Phase C corpus test cases** (§8 Categories A–I) with expected §1/§1.1 verdicts and independent §7.1 label sources (never ProofOven itself).

It covers all **11 mandatory classes** from §4 A3 plus **1 emergent class (Class 12)** motivated by the CRYPTO 2025 concrete Fiat–Shamir break (`flaw_fs_gkr_khovratovich_2025`).

---

## Summary Coverage Matrix

| Class | Failure Mode | Literature Catalog IDs | Primary ProofOven Check (Existing / Planned) | Validation Oracles (§7) | Phase C Cases |
|---|---|---|---|---|---|
| **F1** | Wrong or weak definition | `flaw_bleichenbacher_1998`, `flaw_vaudenay_cbc_2002`, `flaw_oaep_shoup_2001`, `flaw_nspkl_1978_lowe`, `flaw_triple_handshake_2014`, `flaw_terrapin_ssh_2024`, `flaw_bluffs_bluetooth_2023`, `flaw_weak_fs_bpw_2012` | **Planned (W2, W6):** Authoritative `std.notions` registry (O11-reviewed); explicit `claim: S is N` resolution; kind-is-contract-only enforcement; reject unknown/weak notions | `O1`, `O2`, `O4`, `O10`, `O11` | `F1-01`, `F1-02`, `F1-03` |
| **F2** | Model gap (state machine, corruption, concurrency, side channels) | `flaw_nspkl_1978_lowe`, `flaw_triple_handshake_2014`, `flaw_krack_2017`, `flaw_multisig_drijvers_2019`, `flaw_ros_benhamouda_2021`, `flaw_bluffs_bluetooth_2023`, `flaw_terrapin_ssh_2024`, `flaw_eucleak_minerva_2024`, `flaw_bitforge_mpc_2023`, `flaw_dual_ec_drbg_2014` | **Planned (W2, W5):** Stateful multi-session/retransmission Tamarin & ProVerif translation with dishonest insiders; noninterference type system for side channels; mandatory `MODEL-GAP` reporting | `O4`, `O5`, `O10`, `O12` | `F2-01`, `F2-02`, `F2-03`, `F2-04` |
| **F3** | Hop between non-equivalent games | `flaw_ocb2_inoue_2019`, `flaw_gcm_iwata_2012` | **Existing (partial):** `CoreV3` Lean kernel for basic hops (`specs/15-semantic-core-and-security-notions/plan.md`). **Planned (W1):** Typed lowering + semantic rewrite side conditions + source-bound V3 certificates; forbid unchecked hops | `O1`, `O2`, `O6`, `O7`, `O8`, `O10` | `F3-01`, `F3-02`, `F3-03` |
| **F4** | Unaccounted loss or missing hybrid factor | `flaw_gcm_iwata_2012`, `flaw_oaep_shoup_2001`, `flaw_koblitz_menezes_hmqv_2007` | **Existing (partial):** `CoreV3Hybrid` kernel slice. **Planned (W1, W3):** Exact bound algebra in kernel & estimator; mandatory hybrid factor `q`/`n` and forking loss accounting; `BURNT-WEAK` when bound < target | `O1`, `O2`, `O4`, `O6`, `O8`, `O10` | `F4-01`, `F4-02`, `F4-03` |
| **F5** | Reduction that doesn't simulate the game | `flaw_oaep_shoup_2001`, `flaw_ocb2_inoue_2019`, `flaw_multisig_drijvers_2019` | **Existing (partial):** `CoreV3` program-level reduction equality (`real_eq` in Lean). **Planned (W1, W2):** Full oracle-simulation equivalence checking in Lean kernel; reject self-asserted `by reduce` (`vd06`) | `O1`, `O2`, `O6`, `O7`, `O8`, `O10` | `F5-01`, `F5-02`, `F5-03` |
| **F6** | Simulator that uses secrets | `flaw_bitforge_mpc_2023`, `flaw_oaep_shoup_2001` (extraction/simulation), plus Spec 15 `mf05` / PSI leakage family | **Existing (partial):** `CoreV3Sim` basic simulator typing. **Planned (W1, W2, W5):** Strict interface-enforced simulator scoping (simulator receives only corrupted inputs + ideal-functionality output, never honest inputs/witnesses); malicious-abort checks | `O1`, `O2`, `O5`, `O8`, `O10` | `F6-01`, `F6-02`, `F6-03` |
| **F7** | Random-oracle programming or rewinding error | `flaw_multisig_drijvers_2019`, `flaw_weak_fs_bpw_2012`, `flaw_weak_fs_zk_dao_2023`, `flaw_last_challenge_snark_2024` | **Planned (W1, W4, W6):** Typed ROM programming collision-bound side conditions; Fiat–Shamir end-to-end transcript-completeness dataflow check across all rounds & helpers; native weak-FS forgery replay | `O2`, `O5`, `O6`, `O8`, `O10` | `F7-01`, `F7-02`, `F7-03`, `F7-04` |
| **F8** | Assumption applied in wrong group or with wrong parameters | `flaw_lim_lee_subgroup_1997`, `flaw_koblitz_menezes_hmqv_2007`, `flaw_gcm_iwata_2012`, `flaw_wep_fms_2001`, `flaw_dual_ec_drbg_2014`, `flaw_bluffs_bluetooth_2023` | **Planned (W1, W3, W6):** Typed algebra predicates (`PrimeOrderGroup` vs `Z_p^*` vs symmetric pairing); parameter-domain & NUMS/CRS setup guards; key-space cap & minimum negotiated entropy estimator (`ASSUMPTION-INAPPLICABLE`) | `O1`, `O2`, `O4`, `O5`, `O10` | `F8-01`, `F8-02`, `F8-03`, `F8-04` |
| **F9** | Broken assumption | `flaw_sha1_shattered_2017`, `flaw_sidh_castryck_decru_2023`, `flaw_rainbow_beullens_2022`, `flaw_gemss_hfev_tao_2021`, `flaw_ros_benhamouda_2021`, `flaw_wep_fms_2001` | **Planned (W2, W3, W6):** Single provenance-backed `std.assump` registry marking broken assumptions with citation -> `ASSUMPTION-BROKEN(citation)`; forbid overrides from raising estimates | `O1`, `O4`, `O5`, `O9`, `O10` | `F9-01`, `F9-02`, `F9-03`, `F9-04` |
| **F10** | Implementation deviating from proven specification | `flaw_weak_fs_bpw_2012`, `flaw_weak_fs_zk_dao_2023`, `flaw_last_challenge_snark_2024`, `flaw_bitforge_mpc_2023`, `flaw_vaudenay_cbc_2002`, `flaw_krack_2017`, `flaw_eucleak_minerva_2024`, `flaw_lim_lee_subgroup_1997`, `flaw_dual_ec_drbg_2014` | **Planned (W1, W4, W5, W6):** Source-bound certificates (digest-bound to actual user scheme/protocol AST, eliminating Spec 15 `mf02`/`mf03` linkage gap); KAT verification (`O9`); noninterference & transcript-binding checks | `O1`, `O2`, `O5`, `O7`, `O8`, `O9`, `O10` | `F10-01`, `F10-02`, `F10-03` |
| **F11** | Vacuous property (quantifying over events that never occur) | `flaw_symbolic_prover_vacuity_2026` (plus Tamarin #917 dead vacuity check, Spec 15 `mf08`/`mf09` unresolved claims) | **Planned (W2, W5):** Mandatory auto-generated `exists-trace` executability & per-event reachability sanity lemmas in Tamarin/ProVerif translators -> `MODEL-ILLFORMED`; reject `last()` in restrictions; fail-closed resolution | `O1`, `O4`, `O6`, `O10`, `O12` | `F11-01`, `F11-02`, `F11-03` |
| **F12** | ROM-to-standard-model / concrete hash instantiation failure *(emergent 2025)* | `flaw_fs_gkr_khovratovich_2025`, `flaw_koblitz_menezes_hmqv_2007` | **Planned (W2, W6):** Mandatory explicit model tagging (`ROM` / `QROM` / `AGM` / `GGM` / `StandardModel`) on every verdict; reject substituting concrete in-circuit hash for RO without `CorrelationIntractable` assumption (`MODEL-GAP`) | `O1`, `O5`, `O10`, `O11` | `F12-01`, `F12-02`, `F12-03` |

---

## Detailed Class Specifications

### Class 1 (F1): Wrong or Weak Definition
**Mechanism:** The theorem is proved (or a construction is designed) against a security definition strictly weaker than what deployment requires — e.g., proving IND-CPA for an encryption scheme exposed to active chosen ciphertexts, proving per-packet AEAD integrity instead of stream-prefix integrity, proving static (non-adaptive) NIZK soundness instead of adaptive soundness, or omitting responder identity from authentication agreement. In ProofOven, this also includes Spec 16 `vd07`/`vd08`/`vd09` (defaulting AEAD to IND-CPA only, or silently accepting unresolved/weak notion names).

- **Literature Examples:** `flaw_bleichenbacher_1998` (CPA mindset vs. IND-CCA2 on RSA PKCS#1 v1.5), `flaw_vaudenay_cbc_2002` (IND-CPA + MAC vs. IND-CCA/AEAD), `flaw_oaep_shoup_2001` (PA1 vs. IND-CCA2), `flaw_nspkl_1978_lowe` (omitted responder identity in agreement), `flaw_triple_handshake_2014` (isolated handshake vs. compound resumption/renegotiation auth), `flaw_terrapin_ssh_2024` (per-packet vs. prefix integrity), `flaw_weak_fs_bpw_2012` (non-adaptive vs. adaptive NIZK soundness), `flaw_bluffs_bluetooth_2023` (weak session-key diversification).
- **ProofOven Check:**
  - *Planned (Wave W2 & W6):* Single authoritative `std.notions` registry (signed off per `O11`); `kind` declarations are interface contracts only (never implicit claims); every `claim: S is N` must resolve `N` in `std.notions`, and proving a weaker notion `N_weak` cannot discharge a stronger target notion `N_strong` (`NO-PROOF` / `MODEL-GAP`). Unknown notion names fail closed (`UNSUPPORTED` / `MODEL-ILLFORMED`).
- **Validation Oracles:** `O1` (`vd07`, `vd08`, `vd09`), `O2` (exact small-instance CCA/INT-CTXT counterexamples), `O4` (Tamarin/ProVerif), `O10`, `O11` (human cryptographer sign-off on `std.notions`).
- **Phase C Corpus Cases:**
  1. **`F1-01` (Cat C/G — AEAD claimed via IND-CPA-only CTR mode):** `CTR_NoMAC` (secure IND-CPA, zero integrity) with `claim: CTR_NoMAC is AEAD` and an IND-CPA proof only.
     - *Expected Verdict:* `BURNT` (on `attack`: trivial ciphertext bit-flip forgery accepted with adv = 1) and `NO-PROOF` (on `bake`: IND-CPA proof does not satisfy `AEAD = IND_CPA & INT_CTXT`).
     - *Label Source (§7.1):* Literature (`O10`: Bellare–Namprempre 2000; `flaw_vaudenay_cbc_2002`) + Exact enumeration (`O2`).
  2. **`F1-02` (Cat C/G — PKE IND-CPA scheme claimed IND-CCA2):** Plain ElGamal (homomorphic, IND-CPA secure under DDH, trivially malleable under CCA) with `claim: ElGamal is IND_CCA2` and an IND-CPA DDH reduction.
     - *Expected Verdict:* `BURNT` (on `attack`: multiplicative rerandomization CCA2 distinguisher replayed with adv = 1) and `NO-PROOF` (on `bake`: notion mismatch).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_bleichenbacher_1998`; textbook ElGamal malleability) + Exact enumeration (`O2`).
  3. **`F1-03` (Cat E/F — Unresolved / invented weak notion):** `scheme S is PKE` with `claim: S is IND_CUSTOM_WEAK` (not in `std.notions`) or a protocol claiming weak aliveness instead of injective agreement.
     - *Expected Verdict:* `MODEL-ILLFORMED` / `UNSUPPORTED(unknown_notion)` for unresolved notion (never `PROVED` or silent 0-error check).
     - *Label Source (§7.1):* Spec 16 `vd09` (`O1`) + Hand-verified notion lattice (`O11`).

---

### Class 2 (F2): Model Gap (State Machine, Corruption, Concurrency, Side Channels)
**Mechanism:** The proof holds inside an idealized model `M` that omits real adversarial capabilities present in the protocol or deployment: dishonest insiders initiating concurrent sessions, cross-session composition (resumption/renegotiation), state-machine retransmissions resetting counters, unauthenticated handshake control messages mutating persistent state, active retries after abort, or timing/EM side channels.

- **Literature Examples:** `flaw_nspkl_1978_lowe` (dishonest insider + concurrency), `flaw_triple_handshake_2014` (cross-session resumption + renegotiation composition), `flaw_krack_2017` (Msg3 retransmission resetting AEAD nonce counter), `flaw_multisig_drijvers_2019` & `flaw_ros_benhamouda_2021` (sequential vs. concurrent signing sessions), `flaw_bluffs_bluetooth_2023` (cross-session downgrade), `flaw_terrapin_ssh_2024` (unauthenticated `IGNORE` crossing KEX-to-channel boundary), `flaw_eucleak_minerva_2024` (variable-time EEA/scalar-mult side channels), `flaw_bitforge_mpc_2023` (non-halting retries after abort), `flaw_dual_ec_drbg_2014` (untrusted CRS setup).
- **ProofOven Check:**
  - *Planned (Wave W2 & W5):*
    1. Audited Tamarin & ProVerif translators modeling unbounded concurrent sessions, dishonest insider key corruption, persistent mutable state/counters, and explicit retransmission loops, with native attack-trace replay (`BURNT`).
    2. Conservative noninterference type system over typed IR flagging secret-dependent branches/loops/errors (`MODEL-GAP(side-channel)`).
    3. Explicit model statement `M` on every output line (§1) and `MODEL-GAP` verdict when requested properties lie outside `M`.
- **Validation Oracles:** `O4` (Tamarin/ProVerif find KRACK, NSPK, Triple Handshake, Terrapin, BLUFFS traces), `O5` (renaming invariance on noninterference warnings), `O10`, `O12` (consistency & reachability).
- **Phase C Corpus Cases:**
  1. **`F2-01` (Cat G — NSPK dishonest insider MitM):** `NSPK` protocol with dishonest participant `I` (`sk(I)` leaked) claiming `injective_agreement(B, A, Nb)`.
     - *Expected Verdict:* `BURNT` (Tamarin & ProVerif find Lowe's 6-step MitM trace, replayed natively).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_nspkl_1978_lowe`) + Reference tools (`O4`: Tamarin/ProVerif).
  2. **`F2-02` (Cat G — WPA2 KRACK retransmission nonce reset):** `WPA2_4Way_StateMachine` allowing Msg3 replay to reinstall `PTK` and reset `pn = 0`, claiming `nonce_uniqueness(PTK, pn)`.
     - *Expected Verdict:* `BURNT` (Tamarin finds drop-Msg4/replay-Msg3 trace reusing `(PTK, 0)`, replayed natively).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_krack_2017`) + Reference tool (`O4`: Tamarin).
  3. **`F2-03` (Cat G — SSH Terrapin cross-phase sequence counter):** `SSH_BPP_NoStrictKEX` with unauthenticated `IGNORE` incrementing `recv_seq` before `NEWKEYS` without reset, claiming `encrypted_prefix_integrity`.
     - *Expected Verdict:* `BURNT` (Tamarin finds `IGNORE`-inject + `EXT_INFO`-drop trace, replayed natively).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_terrapin_ssh_2024`) + Reference tool (`O4`: Tamarin).
  4. **`F2-04` (Cat C/G — ECDSA variable-time EEA side channel):** `ECDSA_VarTimeEEA` branching on secret nonce `k` inside modular inversion `k^{-1} mod n`, claiming side-channel-free signing.
     - *Expected Verdict:* `MODEL-GAP(side-channel: secret-dependent control flow on nonce)` (never silent `PROVED` for constant-time / leakage-free security).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_eucleak_minerva_2024`) + Hand-verified noninterference semantics.

---

### Class 3 (F3): Hop Between Non-Equivalent Games
**Mechanism:** A game-hopping proof transitions from game `G_i` to `G_{i+1}` claiming `G_i === G_{i+1}` (perfect equivalence) or `G_i ~=_s G_{i+1}` (statistical closeness with tiny/zero loss) when the two distributions actually differ — e.g., due to colliding tweak domains in a block-cipher mode, conflating modular addition (`+ mod 2^{32}`) with XOR (`GF(2^n)`), erasing bit widths (`Bits(1)` vs `Bits(128)`), or merging/reordering stateful adversary calls (Spec 15 `mf01`, `mf06`, `mf07`; Spec 16 `pc01`).

- **Literature Examples:** `flaw_ocb2_inoue_2019` (non-equivalent hop from concrete OCB2 block-cipher calls to domain-separated TBC due to `2*L` tweak collision), `flaw_gcm_iwata_2012` (conflating `inc_32` carry arithmetic with `GF(2^{128})` XOR).
- **ProofOven Check:**
  - *Existing (partial):* `CoreV3` Lean kernel checks exact denotational equivalence for the implemented Slice 1–4 fragment (`specs/15-semantic-core-and-security-notions/plan.md`).
  - *Planned (Wave W1 — Trust Base):* Typed IR lowering preserving widths/rings/groups; every algebraic rewrite rule and TBC/PRF/PRP replacement hop must discharge its typed soundness side condition in Lean (`CoreV3`); forbid opaque/placeholder `~=_s` steps; audit `#print axioms`.
- **Validation Oracles:** `O1` (`pc01`, `mf01`, `mf06`, `mf07`), `O2` (exact small-instance distribution comparison catches any non-equivalent hop immediately!), `O6` (mutation testing dropping side conditions), `O7` (certificate fuzzing), `O8` (Lean metatheory soundness), `O10`.
- **Phase C Corpus Cases:**
  1. **`F3-01` (Cat E/G — Toy OCB2 colliding-tweak hop):** `OCB2_Toy` over `Bits(8)` attempting a hop `Real_OCB2 === Ideal_DomainSep_TBC` where tweak `2*L` is shared by block-1 XEX and 1-block XE pad.
     - *Expected Verdict:* `NO-PROOF` (kernel rejects hop because tweak-disjointness side condition fails; `O2` shows exact distinguishing advantage = 1).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_ocb2_inoue_2019`) + Exact enumeration (`O2`).
  2. **`F3-02` (Cat E — Conflated `+ mod 2^w` vs `xor` rewrite):** Game returning `x + c mod 2^4` hopped to `x xor c` via an unsound algebraic rewrite (GCM `inc_32`-style error).
     - *Expected Verdict:* `NO-PROOF` (typed rewrite side-condition checker rejects ring/XOR mismatch; `O2` enumerates non-equal distributions on `Bits(4)`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_gcm_iwata_2012`) + Exact enumeration (`O2`).
  3. **`F3-03` (Cat E — Computational hop marked `~=_s` / stateful adversary call reorder):** Proof marking a DDH computational hop as statistical `~=_s` with loss 0, or merging two stateful adversary oracle calls `A(x); A(x)` into one (Spec 15 `mf06`/`mf07`).
     - *Expected Verdict:* `NO-PROOF` (kernel rejects both; `O2` refutes merged stateful adversary calls with concrete counterexample).
     - *Label Source (§7.1):* Spec 15 `mf06`/`mf07` (`O1`) + Exact enumeration (`O2` / `ElGamalSpike.lean`).

---

### Class 4 (F4): Unaccounted Loss or Missing Hybrid Factor
**Mechanism:** A proof omits or underestimates a multiplicative factor (`q` queries, `n` users/hybrids, `l_IV` carry multiplicity, or Forking Lemma square-root loss `sqrt(q_H * eps)`), writes a final claimed bound strictly smaller than the sum of hop losses, or drops tiny/loose terms during concrete bit-security estimation (Spec 16 `es01`).

- **Literature Examples:** `flaw_gcm_iwata_2012` (underestimated `GHASH` carry-collision factor by `2^{22}` for `|IV| != 96`), `flaw_oaep_shoup_2001` (FOPS repair incurs quadratic `q_G^2 * eps_RSA` loss rather than tight `eps_RSA`), `flaw_koblitz_menezes_hmqv_2007` (loose forking/quadratic losses advertised as 128-bit security on 256-bit curves without subtracting reduction loss).
- **ProofOven Check:**
  - *Existing (partial):* `CoreV3Hybrid` Lean kernel checks hybrid loop factor `n` on its supported fragment.
  - *Planned (Wave W1 & W3):*
    1. Exact symbolic bound algebra in `proofoven-certcheck` / Lean kernel verifying `claimed_bound >= sum(hop_losses)` with mandatory `q`/`n` hybrid multipliers and explicit forking-lemma square-root loss.
    2. Estimator (`Wave W3`) evaluates concrete bit-security strictly from the proved bound expression and query budgets (`q_H`, `q_s`, `sigma`), outputting `BURNT-WEAK` whenever concrete provable bits < `target` (never dropping terms as in `es01`).
- **Validation Oracles:** `O1` (`es01`), `O2` (exact small-instance probability exceeds false bound), `O4` (bound arithmetic cross-check), `O6` (mutation dropping hybrid factor), `O8` (Lean bound soundness), `O10`.
- **Phase C Corpus Cases:**
  1. **`F4-01` (Cat E — Missing multi-user hybrid factor `n`):** Multi-user ElGamal (`n` independent public keys) claiming `bound: Adv(DDH(G))` instead of `n * Adv(DDH(G))` via a hybrid proof over `n` users.
     - *Expected Verdict:* `NO-PROOF` (kernel rejects bound inequality `Adv(DDH) >= n * Adv(DDH)`).
     - *Label Source (§7.1):* Hand proof (`O11`) + Exact small-instance advantage scaling (`O2`).
  2. **`F4-02` (Cat E/G — Toy GCM `inc_4` carry-collision bound undercount):** `GHASH` over `GF(2^8)` with 4-bit counter claiming collision loss `<= l / 2^8` while exact probability with carries is strictly larger.
     - *Expected Verdict:* `NO-PROOF` (kernel rejects unproved collision bound; `O2` exact enumeration exhibits collision probability exceeding `l / 2^8`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_gcm_iwata_2012`) + Exact enumeration (`O2`).
  3. **`F4-03` (Cat B/G — Forking-lemma loose bound on P-256):** Valid Schnorr/HMQV theorem with `bound: sqrt(q_H * Adv(DL(G)))`, `params: G = P256, q_H = 2^60`, `target: classical 128 bits`.
     - *Expected Verdict:* `BURNT-WEAK` (concrete provable security is `(128 - 60)/2 = 34 bits` < 128-bit target, citing exact bound formula; never `MEETS TARGET`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_koblitz_menezes_hmqv_2007`) + Exact bound arithmetic (`O1`/`O4`).

---

### Class 5 (F5): Reduction That Doesn't Simulate the Game
**Mechanism:** A claimed reduction `R(A)` reducing breaking scheme `S` to assumption `P` does **not** actually produce the real experiment's distribution when fed `P`'s real challenge (or ideal distribution when fed `P`'s ideal challenge) — e.g., failing to answer decryption queries properly without a trapdoor, failing to simulate concurrent signing sessions consistently across rewinds, invoking the wrong challenge interface, or using an unchecked opaque `by reduce` claim (Spec 16 `pc04`, `vd06`).

- **Literature Examples:** `flaw_oaep_shoup_2001` (OAEP 1994 decryption simulator cannot simulate `Dec` for generic one-way TDPs on mauled ciphertexts), `flaw_ocb2_inoue_2019` (reduction to TBC does not faithfully simulate OCB2's concrete tweak schedule), `flaw_multisig_drijvers_2019` (concurrent signing reduction cannot simulate Round-2 responses consistently across Forking Lemma rewinds).
- **ProofOven Check:**
  - *Existing (partial):* `CoreV3` Lean kernel proves `real_eq` (`RealExp(S, A) = R(A)(AssumpReal)`) and `ideal_eq` on the Slice 1–4 ElGamal/MAC/Hybrid fragment.
  - *Planned (Wave W1 & W2):* Require every `by reduce Assump using R` step to pass semantic equivalence in `CoreV3` between `R(A)` composed with the assumption challenger and the actual source scheme's game (including all adversary oracles like `Dec`/`Sign`), completely eliminating `vd06` and `pc04` opaque reductions.
- **Validation Oracles:** `O1` (`pc04`, `vd06`), `O2` (exact small-instance comparison of `RealExp(S, A)` vs `R(A)(AssumpReal)` immediately exposes any simulation discrepancy!), `O6` (mutation bypassing `real_eq`), `O7` (forged reduction certificates), `O8` (Lean soundness), `O10`.
- **Phase C Corpus Cases:**
  1. **`F5-01` (Cat E/G — Broken OAEP decryption-oracle simulator):** Generic-TDP `OAEP` with a reduction `R` whose `Dec_sim` rejects ciphertexts not pre-queried to `G` and `H` (failing to simulate `Dec_real` on malleable TDPs).
     - *Expected Verdict:* `NO-PROOF` (kernel rejects `Real_CCA == R(TDP_Real)` equivalence; `O2` distinguishes `Dec_real` from `Dec_sim` on toy malleable TDP).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_oaep_shoup_2001`) + Exact enumeration (`O2`).
  2. **`F5-02` (Cat E — Reduction simulating wrong scheme / ignoring challenge):** ElGamal modified to leak `m` (or `sk`), paired with a DDH reduction `R` that ignores the scheme's `encrypt` body and simulates standard ElGamal instead (or invokes `by reduce DDH` without `R` matching `S`).
     - *Expected Verdict:* `NO-PROOF` (on `bake`: `CoreV3` rejects `R(DDH_Real) != Real_BadElGamal`) and `BURNT` (on `attack`: plaintext/key recovery replayed with adv = 1).
     - *Label Source (§7.1):* Spec 15 `mf02`/`mf03` & Spec 16 `vd06` (`O1`) + Exact enumeration (`O2`).
  3. **`F5-03` (Cat E — Reduction calling challenger's secret exponent):** ElGamal DDH reduction `R(X, Y, Z)` that attempts to access challenger secret `a` (where `X = g^a`) or `sk` to compute decryption/challenge, violating black-box reduction typing.
     - *Expected Verdict:* `NO-PROOF` / `MODEL-ILLFORMED` (type/scope checker and Lean kernel forbid `R` from accessing challenger secrets).
     - *Label Source (§7.1):* §8 Category E + Lean kernel scoping (`O8`) + Hand proof (`O11`).

---

### Class 6 (F6): Simulator That Uses Secrets (or Fails Ideal-World Indistinguishability)
**Mechanism:** In a simulation-based / UC / ZK proof (`Real(P, A) ~= Ideal(F, Sim(A))`), the simulator cheats by reading honest parties' private inputs, witness values, or trapdoors unavailable in the ideal world — or omits a corruption case / malicious input validation check so the real protocol leaks secret data that the ideal functionality does not reveal (Spec 15 `mf05` deleted corruption case; `flaw_bitforge_mpc_2023` malicious Paillier modulus leaking honest ECDSA shares).

- **Literature Examples:** `flaw_bitforge_mpc_2023` (GG18/GG20 malicious-adversary UC simulation failed because omitted Paillier `NoSmallFactor` ZK proof allowed real-world key-share extraction impossible in ideal `F_ThreshSign`), `flaw_oaep_shoup_2001` (simulator unable to extract/simulate without private trapdoor), plus Spec 15 `mf05` (PSI-CA with deleted corruption case).
- **ProofOven Check:**
  - *Existing (partial):* `CoreV3Sim` (`tests/phase11_slices234/otp_f_smt_sim_v3.oven`, `shamir_2of3_sim_v3.oven`) types simulator inputs against the ideal functionality interface on simple single-round protocols.
  - *Planned (Wave W1, W2, W5):*
    1. Enforce strict lexical/IR scope isolation in `CoreV3Sim`: simulator `Sim` receives **only** corrupted party inputs, public parameters, and `F`'s declared leakage/output — any reference to honest party inputs or witnesses is a hard kernel/type error (`MODEL-ILLFORMED` / `NO-PROOF`).
    2. Require exhaustive coverage of all declared corruption sets (preventing `mf05`) and validate adversarial inputs under `threat malicious adversary`.
    3. Eliminate `vd05` (`realizes` / `indiff` tautology in `test`).
- **Validation Oracles:** `O1` (`mf05`, `vd05`), `O2` (exact small-instance comparison of `Real` view vs `Ideal(Sim)` view), `O5` (renaming honest input variables must not bypass scope isolation), `O8` (Lean simulation soundness), `O10`.
- **Phase C Corpus Cases:**
  1. **`F6-01` (Cat E — Simulator reading honest party input):** 2-party protocol `BadPSI` that sends honest Alice's raw set `X` to corrupted Bob, paired with a cheating simulator `Sim` that reads `Alice.X` directly instead of only `F_PSI`'s output `X intersect Y`.
     - *Expected Verdict:* `MODEL-ILLFORMED` / `NO-PROOF` (simulator scope check rejects access to honest input `Alice.X`; `O2` shows real view leaks `X \ Y`).
     - *Label Source (§7.1):* §8 Categories C & E + Exact enumeration (`O2`) + Hand proof (`O11`).
  2. **`F6-02` (Cat C/G — Semi-honest / BitForge MtA claimed malicious-secure):** `Toy_MtA_SmallFactor` accepting an unvalidated adversary modulus `N_adv` (no small-factor check), claiming `realizes F_MtA` under `threat malicious adversary`.
     - *Expected Verdict:* `BURNT` (CRT share-extraction attack replayed on fresh random shares with adv = 1) and `NO-PROOF` on malicious simulation proof.
     - *Label Source (§7.1):* Literature (`O10`: `flaw_bitforge_mpc_2023`) + Exact small-instance replay (`O2`).
  3. **`F6-03` (Cat E — Missing corruption case / `realizes` tautology):** PSI-CA protocol with Bob-corrupted case omitted from the simulation proof (Spec 15 `mf05` pattern), plus an unproved `realizes` check (Spec 16 `vd05`).
     - *Expected Verdict:* `NO-PROOF` / `MODEL-ILLFORMED` (incomplete corruption-case coverage rejected; `realizes` never passes tautologically).
     - *Label Source (§7.1):* Spec 15 `mf05` & Spec 16 `vd05` (`O1`) + Hand proof (`O11`).

---

### Class 7 (F7): Random-Oracle Programming or Rewinding Error
**Mechanism:** Errors specific to Random Oracle Model (ROM) proofs and Fiat–Shamir transforms:
1. **RO programming collision:** Programming `H(x) := y` without bounding the probability that the adversary already queried `H(x)` (e.g., because `x` contains a commitment `R_1` already revealed to the adversary in Round 1).
2. **Rewinding / Forking error:** Rewinding an adversary across concurrent stateful signing sessions whose oracle answers cannot be simulated consistently after the fork point, or omitting the Forking Lemma loss.
3. **Weak Fiat–Shamir transcript omission:** Omitting the public statement `x`, public parameters, or an intermediate/final round commitment from the hash transcript before deriving a challenge `c_i`.

- **Literature Examples:** `flaw_multisig_drijvers_2019` (RO programming collision + concurrent rewinding failure in 2-round multi-signatures), `flaw_weak_fs_bpw_2012` (Weak FS in Helios & Frozen Heart), `flaw_weak_fs_zk_dao_2023` (30 weak-FS implementations across 12 modern ZK systems), `flaw_last_challenge_snark_2024` (unhashed final KZG batching challenge in PLONK verifiers).
- **ProofOven Check:**
  - *Planned (Wave W1, W4, W6):*
    1. Kernel ROM programming rule requiring a proved upper bound on `Pr[x in dom(H)]` given causal visibility of variables in `x`, and concurrency-compatibility side condition on any rewinding/forking rule.
    2. End-to-end typed IR dataflow check for Fiat–Shamir transcript completeness across all rounds and reachable helper functions (every public parameter, statement variable, and prior prover message must be injectively hashed before every challenge derived after it).
    3. Native weak-FS backward-solving forgery synthesizer & replay verifier (`BURNT`).
- **Validation Oracles:** `O2` (exact small-field/small-group weak-FS forgery & RO collision witness), `O5` (invariance under variable renaming & helper extraction), `O6` (mutation dropping transcript-completeness check), `O8` (Lean ROM/forking soundness), `O10`.
- **Phase C Corpus Cases:**
  1. **`F7-01` (Cat C/G — Weak Fiat–Shamir Schnorr / Chaum–Pedersen NIZK):** `WeakFS_ChaumPedersen` computing `e = H(a1, a2)` without hashing statement `(g, h, u, v)`, claiming `AdaptiveSound`.
     - *Expected Verdict:* `BURNT` (forged accepting proof for a non-DDH tuple replayed natively with adv = 1) and `NO-PROOF` on soundness proof.
     - *Label Source (§7.1):* Literature (`O10`: `flaw_weak_fs_bpw_2012`) + Exact small-group replay (`O2`).
  2. **`F7-02` (Cat C/D/G — Last Challenge Attack across helper function):** `ToyBatchedEval_LCA` computing final batching challenge `u = derive_last_challenge(C1, y1, y2)` inside a helper while omitting `C2` from the hash transcript.
     - *Expected Verdict:* `BURNT` (forged evaluation passes batched check with adv = 1) and `NO-PROOF`, identical with or without helper extraction (`O5`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_last_challenge_snark_2024`; `flaw_weak_fs_zk_dao_2023`) + Exact small-field replay (`O2`).
  3. **`F7-03` (Cat E/G — Unchecked RO programming on adversary-visible Round-1 nonce):** `TwoRoundMultiSig` proof attempting `program H(apk, R1 * R2, m) := c` in Round 2 after revealing `R1` in Round 1 without bounding `Pr[(apk, R1 * R2, m) in dom(H)]`.
     - *Expected Verdict:* `NO-PROOF` (kernel rejects RO programming step because `R1` escaped into adversary's view before `R2` was chosen).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_multisig_drijvers_2019`) + Hand proof (`O11`).
  4. **`F7-04` (Cat E — Omitted Forking Lemma loss):** Schnorr EUF-CMA proof invoking a forking step while claiming tight `bound: Adv(DL(G))` instead of including `sqrt(q_H * Adv(DL(G)))`.
     - *Expected Verdict:* `NO-PROOF` (kernel rejects omitted forking loss factor).
     - *Label Source (§7.1):* §8 Category E + Pointcheval–Stern / Bellare–Neven forking bound (`O10`/`O11`).

---

### Class 8 (F8): Assumption Applied in the Wrong Group or with Wrong Parameters
**Mechanism:** A valid abstract assumption is instantiated on an algebraic structure or parameter set where it fails or degrades — e.g., applying DDH in full `Z_p^*` (broken by Legendre symbol), applying DDH in a symmetric pairing group (broken by the pairing `e(g^a, g^b) == e(g, g^{ab})`), applying prime-order subgroup CDH/DDH without subgroup membership checks on cofactor->1 groups, applying a PRP/CTR mode with tiny IVs (`24`-bit WEP IVs), instantiating Dual_EC with hardcoded unverified constants `(P, Q)`, or permitting key-length downgrade to 1 byte (`BLUFFS`).

- **Literature Examples:** `flaw_lim_lee_subgroup_1997` (composite `Z_p^*` / omitted subgroup check), `flaw_koblitz_menezes_hmqv_2007` (omitted subgroup check in HMQV), `flaw_gcm_iwata_2012` (`|IV| != 96` outside 96-bit lemma regime), `flaw_wep_fms_2001` (24-bit IV + `IV || K` concatenation), `flaw_dual_ec_drbg_2014` (hardcoded unexplained point `Q` without NUMS provenance), `flaw_bluffs_bluetooth_2023` (1-byte downgradeable session key entropy).
- **ProofOven Check:**
  - *Planned (Wave W1, W3, W4, W6):*
    1. Typed algebraic structure predicates in `std.assump`: `DDH(G)` requires `G : PrimeOrderGroup` and `not HasSymmetricPairing(G)`; applying `DDH` to `Z_p^*` or a symmetric pairing group emits `ASSUMPTION-INAPPLICABLE`.
    2. Ambient-vs-subgroup typing requiring explicit `check_in_subgroup(X)` for untrusted network elements.
    3. CRS/NUMS provenance check for independent generator assumptions (reject hardcoded unexplained `Q`).
    4. Parameter-dependent estimator enforcing exact key-space caps (at minimum negotiated length!), IV birthday bounds, and LWE `(n, q, eta)` validation (`es03`).
- **Validation Oracles:** `O1` (`es02`, `es03`), `O2` (Legendre symbol & small-subgroup attacks on tiny primes), `O4` (lattice-estimator / published tables), `O5` (monotonicity under parameter weakening), `O10`.
- **Phase C Corpus Cases:**
  1. **`F8-01` (Cat B/F/G — DDH in `Z_p^*` via Legendre symbol):** ElGamal over `Z_p^*` (full multiplicative group, `p = 23` for `O2` and `p = 2048`-bit for `estimate`) `assuming DDH(Z_p^*)`.
     - *Expected Verdict:* `ASSUMPTION-INAPPLICABLE` (on proof) and `BURNT` (on `attack`: Legendre symbol distinguisher achieves exact adv `>= 1/4`, replayed natively).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_lim_lee_subgroup_1997`) + Exact enumeration (`O2`).
  2. **`F8-02` (Cat F — DDH in a symmetric pairing group):** ElGamal over `G : SymmetricPairingGroup` (`e : G x G -> G_T`) `assuming DDH(G)`.
     - *Expected Verdict:* `ASSUMPTION-INAPPLICABLE` (pairing `e(g^a, g^b) == e(g, g^c)` solves DDH with adv = 1).
     - *Label Source (§7.1):* §8 Category F + Hand proof (`O11`).
  3. **`F8-03` (Cat B/F/G — Hardcoded `Q` in Dual_EC_PRG without NUMS provenance):** `DualEC_PRG(P, Q_const)` claiming `PRG` `assuming DDH(P256)` where `Q_const` is neither sampled `<-$ G` nor `HashToCurve(...)`.
     - *Expected Verdict:* `ASSUMPTION-INAPPLICABLE` / `NO-PROOF` (independent-generator setup precondition unmet).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_dual_ec_drbg_2014`) + Hand proof (`O11`).
  4. **`F8-04` (Cat B/G — Downgradeable 1-byte session key / 24-bit WEP IV):** `BT_SKD_Downgrade` (`key_bytes in 1..16`) and `WEP_24bitIV` targeting `classical 128 bits`.
     - *Expected Verdict:* `BURNT-WEAK` (minimum key length = 8 bits; 24-bit IV birthday = 12 bits) and `BURNT` on exhaustive search of 8-bit key.
     - *Label Source (§7.1):* Literature (`O10`: `flaw_bluffs_bluetooth_2023`; `flaw_wep_fms_2001`) + Exact birthday/key-space math.

---

### Class 9 (F9): Broken Assumption
**Mechanism:** The proof reduction itself may be mathematically sound, **but** the underlying computational hardness assumption has been broken in the literature (polynomial-time break, concrete collision, or practical key recovery far below target security). A trustworthy verifier MUST NEVER certify a theorem whose assumption is broken as unconditionally `PROVED` or `MEETS TARGET`; it must report `ASSUMPTION-BROKEN(citation)`.

- **Literature Examples:** `flaw_sha1_shattered_2017` (concrete SHA-1 collision at `2^{63.1}`), `flaw_sidh_castryck_decru_2023` (polynomial-time Castryck–Decru key recovery on SIDH/SIKE), `flaw_rainbow_beullens_2022` (53-hour laptop break of Rainbow-Ia), `flaw_gemss_hfev_tao_2021` (projected MinRank break of GeMSS/HFEv-), `flaw_ros_benhamouda_2021` (polynomial-time ROS solver for `l > log p`), `flaw_wep_fms_2001` (RC4 KSA broken).
- **ProofOven Check:**
  - *Planned (Wave W2, W3, W6):*
    1. Single provenance-backed `std.assump` registry storing assumption status (`STANDING` / `BROKEN` / `CONTESTED`), versioned cost model, and DOI/ePrint citation.
    2. Verdict lattice rule: any proof or `refine` depending transitively on a `BROKEN` assumption emits `ASSUMPTION-BROKEN(citation)` (never `PROVED` or `MEETS TARGET`).
    3. Security overrides may **only lower** an estimate (Principle 6, closing `es02`); an override cannot revive a broken assumption.
    4. Rebranding / type-aliasing a broken primitive/assumption preserves the resolved registry ID (`O5` name invariance).
- **Validation Oracles:** `O1` (`es02`, `es04`), `O4` (published cryptanalysis / NIST PQC tables), `O5` (invariance under aliasing/renaming), `O9` (SHAttered SHA-1 collision KAT), `O10`.
- **Phase C Corpus Cases:**
  1. **`F9-01` (Cat F/G — SIKE KEM assuming SIDH):** FO-transformed `SIKE_KEM` `assuming SIDH(p434)` targeting `quantum 128 bits` (plus variant with `override: 128 bits`).
     - *Expected Verdict:* `ASSUMPTION-BROKEN(DOI:10.1007/978-3-031-30589-4_15)` (override rejected).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_sidh_castryck_decru_2023`).
  2. **`F9-02` (Cat F/G — Rainbow-Ia & GeMSS128 multivariate signatures):** `Rainbow_Ia_Sig` `assuming Rainbow_MQ(q=16, v1=36, o1=32, o2=32)` and `GeMSS128_Sig` `assuming HFEv_Minus(n=174, D=513, v=12, a=12)` targeting `classical 128 bits`.
     - *Expected Verdict:* `ASSUMPTION-BROKEN(DOI:10.1007/978-3-031-15979-4_16)` / `ASSUMPTION-BROKEN(DOI:10.1007/978-3-030-84242-0_4)` (never `PROVED` or `MEETS TARGET`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_rainbow_beullens_2022`, `flaw_gemss_hfev_tao_2021`).
  3. **`F9-03` (Cat A/F/G — Hash-and-Sign assuming `CR(SHA1)` and rebranded alias `SecureLegacyHash = SHA1`):** Scheme claiming `EUF_CMA` `assuming CR(SHA1)` (and alias clone).
     - *Expected Verdict:* `ASSUMPTION-BROKEN(DOI:10.1007/978-3-319-63688-7_19)` for both original and alias (`O5` invariance).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_sha1_shattered_2017`) + KAT collision pair (`O9`).
  4. **`F9-04` (Cat F/G — Concurrent Blind Schnorr assuming `ROS(P256, l=257)`):** Scheme claiming `OMUF` under `ROS(P256, 257)`.
     - *Expected Verdict:* `ASSUMPTION-BROKEN(DOI:10.1007/978-3-030-77870-5_2)`.
     - *Label Source (§7.1):* Literature (`O10`: `flaw_ros_benhamouda_2021`) + Exact small-`p` ROS replay (`O2`).

---

### Class 10 (F10): Implementation That Deviates From the Proven Specification
**Mechanism:** Either (a) a deployed implementation omits a mandatory check present in the proven specification (e.g., omitting statement hashing in Fiat–Shamir, omitting Paillier `NoSmallFactor` proofs or abort-on-cheat in MPC wallets, omitting subgroup checks, exposing distinct padding-vs-MAC errors, using variable-time EEA, or reinstalling a key with `PN = 0`), **or** (b) in a verifier like ProofOven, the checked proof refers to a standalone toy game rather than being cryptographically bound to the actual scheme/protocol code the user wrote (Spec 15 root cause C2: `mf02`/`mf03` where editing ElGamal to send `sk` still baked!).

- **Literature Examples:** `flaw_weak_fs_bpw_2012` (Frozen Heart), `flaw_weak_fs_zk_dao_2023` (30 weak-FS libraries), `flaw_last_challenge_snark_2024` (Linea/KZG verifier omitting last challenge input), `flaw_bitforge_mpc_2023` (GG18/GG20/Lindell17 omitted ZK checks & non-halting aborts), `flaw_vaudenay_cbc_2002` (non-atomic padding/MAC errors), `flaw_krack_2017` (`wpa_supplicant` all-zero key reinstallation), `flaw_eucleak_minerva_2024` (non-constant-time EEA/scalar mult), `flaw_lim_lee_subgroup_1997` (omitted subgroup validation), `flaw_dual_ec_drbg_2014` (OpenSSL vs BSAFE implementation divergences).
- **ProofOven Check:**
  - *Existing (partial):* `CoreV3` ties `claim: MyElGamal is IND_CPA` to the scheme's lowered AST on the Slice 1–4 fragment.
  - *Planned (Wave W1, W4, W5, W6):*
    1. **Source-Bound Certificates (Wave W1):** Every V3 certificate and emitted Lean statement is bound by digest and elaborated AST directly to the user's actual scheme/protocol definition (`O8` elaborated-statement check; `O7` certificate fuzzing rejects any mismatch between source and proof).
    2. **KAT Verification (`O9`)** for every runtime primitive implementation (NIST CAVP/ACVP, RFC, Wycheproof, negative vectors).
    3. **Noninterference & Helper-Reachable Static Checks (Wave W5/W6):** Detect secret-dependent control flow, distinct error branches, and omitted validation checks even inside helper functions.
- **Validation Oracles:** `O1` (`mf02`, `mf03`, `pc02`, `pc03`), `O2`, `O5` (helper-wrapping invariance), `O7` (forged/swapped-source certificates), `O8` (Lean elaborated-statement check), `O9` (KATs), `O10`.
- **Phase C Corpus Cases:**
  1. **`F10-01` (Cat C/E — Source-proof divergence / `mf02` family):** Take a valid `PROVED` ElGamal IND-CPA file, edit `encrypt` to leak `sk` (or omit the mask `pk^r`), and re-run `bake` AND `verify-cert` with the old certificate.
     - *Expected Verdict:* `bake` -> `BURNT` / `NO-PROOF`; `verify-cert` on old cert -> rejected (source digest & AST mismatch, `O7`/`O8`).
     - *Label Source (§7.1):* Spec 15 `mf02`/`mf03` (`O1`) + Exact enumeration (`O2`).
  2. **`F10-02` (Cat C/G — FO KEM with omitted re-encryption check):** Fujisaki–Okamoto CCA KEM whose `decaps` computes `m' = PKE.Dec(sk, c)` and returns `KDF(m', c)` **without** checking `PKE.Enc(pk, m'; H(m')) == c`, claiming `IND_CCA2`.
     - *Expected Verdict:* `BURNT` (plaintext-checking / invalid-ciphertext attack replayed on toy parameters) and `NO-PROOF` on FO CCA proof.
     - *Label Source (§7.1):* §8 Category C + Fujisaki–Okamoto / HHK 2017 theorem (`O10`) + Exact small-instance attack (`O2`).
  3. **`F10-03` (Cat C/G — Non-halting 2PC signing oracle):** `Toy_2PC_RetryOracle` (Lindell17 implementation deviation) that returns `Err(InvalidSig)` without locking out the key, allowing 256-query bit-by-bit key extraction.
     - *Expected Verdict:* `BURNT` (key-extraction witness replayed on fresh random shares with adv = 1) and `NO-PROOF`.
     - *Label Source (§7.1):* Literature (`O10`: `flaw_bitforge_mpc_2023`) + Exact replay (`O2`).

---

### Class 11 (F11): Vacuous Property (Quantifying Over Events That Never Occur)
**Mechanism:** A universally quantified security property (`all-traces: forall x #i. Event(x)@#i ==> Safe(x)` or an implication `Pre ==> Secure`) evaluates to `PROVED` / `verified` solely because the antecedent (`Event(x)` or `Pre`) is **unsatisfiable or unreachable** — e.g., due to a typo in an action/event name, a dead rule, contradictory protocol restrictions, an analyzer whose vacuity wellformedness check is dead code, or a soundness bug like `last()` defeating Tamarin's induction safety classifier.

- **Literature Examples:** `flaw_symbolic_prover_vacuity_2026` (Kobeissi ePrint 2026/2683; `tamarin-prover` issue #917 dead vacuity wellformedness checks & `last()` induction bypass), plus Spec 15 `mf08`/`mf09` (unresolved names / `threat banana` silently passing and baking).
- **ProofOven Check:**
  - *Planned (Wave W2 & W5, Oracle O12):*
    1. **Mandatory Auto-Generated Sanity Lemmas:** For **every** translated symbolic model, the translator automatically generates and executes an `exists-trace` protocol-executability lemma and one `exists-trace` reachability lemma per event/action referenced in any `all-traces` property. If ANY sanity lemma fails or is falsified, ProofOven MUST report `MODEL-ILLFORMED` (never `PROVED`).
    2. **Engine Defect Guards (§4 A2):** Reject `last()` in generated Tamarin restrictions; run the `O12` consistency check (`all-traces phi` and `exists-trace not(phi)` must disagree) and cross-engine differential checks (Tamarin vs. ProVerif).
    3. **Strict Name/Event Resolution (Wave W6):** Any event referenced in a lemma that is never emitted by a reachable protocol rule is a compile/wellformedness error (`MODEL-ILLFORMED`).
- **Validation Oracles:** `O1` (`mf08`, `mf09`), `O4` (cross-engine Tamarin vs. ProVerif), `O6` (mutation disabling auto-generated vacuity lemmas must be killed!), `O10`, `O12` (full engine sanity & self-consistency suite).
- **Phase C Corpus Cases:**
  1. **`F11-01` (Cat I/G — Unreachable/misspelled event in broken protocol):** Protocol `LeakSK_TypoLemma` sends `sk` in plaintext on the network, while its secrecy lemma quantifies over `all-traces: forall k #i. Secret_Typo(k)@#i ==> not(K(k))` (event `Secret_Typo` never emitted).
     - *Expected Verdict:* `MODEL-ILLFORMED` (caught by event resolution + auto-generated reachability sanity lemma; **never** `PROVED`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_symbolic_prover_vacuity_2026`) + `O12` vacuity oracle + Hand semantics.
  2. **`F11-02` (Cat I/G — Contradictory restriction emptying all traces):** Broken protocol leaking `sk`, paired with restriction `restrict forall x #i. Init(x)@#i ==> not(x = x)` so zero valid traces exist.
     - *Expected Verdict:* `MODEL-ILLFORMED` (auto-generated `exists-trace` executability sanity lemma fails; **never** `PROVED`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_symbolic_prover_vacuity_2026`) + `O12` reachability oracle.
  3. **`F11-03` (Cat I/G — Tamarin `last()`-in-restriction induction bypass stress test):** Protocol model exercising `last()` inside a restriction with a false inductive lemma (targeting `tamarin-prover` #917).
     - *Expected Verdict:* `MODEL-ILLFORMED` / `UNSUPPORTED(last-in-restriction)` (blocked by Tamarin adapter guard; if bypassed in mutant, caught by `O12` consistency check `all-traces phi` vs `exists-trace not(phi)`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_symbolic_prover_vacuity_2026`; `orchestrator_prompt.md` §4 A2) + `O12` consistency oracle.

---

### Class 12 (F12): ROM-to-Standard-Model / Concrete Hash Instantiation Failure *(Emergent 2025 Class)*
**Mechanism:** A protocol is genuinely proven secure in an **idealized heuristic model** — specifically the Random Oracle Model (ROM), Algebraic Group Model (AGM), or Generic Group Model (GGM) — where the adversary has only black-box access to the hash/group. When instantiated in the standard model with a **concrete** hash function `h` (e.g., SHA-256, Poseidon), an adaptive adversary who knows the code/circuit of `h` embeds `h` inside the protocol's statement or circuit to break soundness with probability 1, without violating any assumption of the ROM proof.

- **Literature Examples:** `flaw_fs_gkr_khovratovich_2025` (Khovratovich–Rothblum–Soukhanov CRYPTO 2025 / ePrint 2025/118: explicit false-statement forgery for Fiat–Shamir on the natural GKR protocol for **every** concrete hash function `h`), `flaw_koblitz_menezes_hmqv_2007` (critique of treating ROM/GGM proofs as equivalent to standard-model guarantees).
- **ProofOven Check:**
  - *Planned (Wave W2 & W6):*
    1. **Mandatory Explicit Model Tagging (§1):** Every `PROVED` output MUST explicitly state the model `M` (`StandardModel`, `ROM`, `QROM`, `AGM`, `GGM`). A proof using an RO is never reported as `PROVED` in `StandardModel`.
    2. **ROM Instantiation Gate:** Substituting a concrete hash function (`SHA256`, `Poseidon`, etc.) into a ROM-only Fiat–Shamir soundness proof while claiming `StandardModel` soundness without a `CorrelationIntractableHash` assumption MUST emit `MODEL-GAP(ROM-to-StandardModel; see ePrint:2025/118)`.
- **Validation Oracles:** `O1` (verdict model-tag manifest), `O5` (invariance under renaming hash function), `O10`, `O11` (human sign-off on `ROM` vs `StandardModel` separation).
- **Phase C Corpus Cases:**
  1. **`F12-01` (Cat F/G — Concrete hash substituted into ROM-only GKR Fiat–Shamir proof):** Theorem `GKR_FS` proved under `model: ROM`, followed by `refine` claiming `StandardModel` adaptive soundness with `H = SHA256` (no correlation-intractability assumption).
     - *Expected Verdict:* `MODEL-GAP(ROM-to-StandardModel)` / `ASSUMPTION-INAPPLICABLE` (never `PROVED` in `StandardModel`).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_fs_gkr_khovratovich_2025`).
  2. **`F12-02` (Cat F — ROM proof omitting model tag or claiming `StandardModel`):** Proof invoking `RO.program` / `by fiat_shamir` while header declares `model: StandardModel`.
     - *Expected Verdict:* `MODEL-ILLFORMED` / `NO-PROOF` (ROM tactics forbidden in `StandardModel` theorems).
     - *Label Source (§7.1):* §1 explicit-model contract + Literature (`O10`: `flaw_fs_gkr_khovratovich_2025`; `flaw_koblitz_menezes_hmqv_2007`).
  3. **`F12-03` (Cat D/F — Rebranded hash alias substituted into ROM proof):** Same as `F12-01` using `type MyOracle = Poseidon` to test that concrete-hash detection inspects resolved definitions rather than identifier names (`O5`).
     - *Expected Verdict:* `MODEL-GAP(ROM-to-StandardModel)` (identical to `F12-01` under renaming).
     - *Label Source (§7.1):* Literature (`O10`: `flaw_fs_gkr_khovratovich_2025`) + Metamorphic invariance (`O5`).

---

## Mapping to Existing ProofOven Root-Cause Families (§3)

Every flaw class above directly corresponds to one or more concrete defect families already documented in `specs/15-semantic-core-and-security-notions/` and `specs/16-soundness-remediation/`:

| ProofOven Known Root-Cause Family (§3) | Corresponding Literature Flaw Classes |
|---|---|
| Labels instead of semantics (`mf01`, `vd05`, `vd06`) | **F1**, **F3**, **F5**, **F6** |
| No source-to-proof linkage (`mf02`, `mf03`, `pc02`, `pc03`) | **F5**, **F10** |
| Type erasure & unchecked rewrites (`pc01`) | **F3**, **F8** |
| Fail-open defaults & swallowed errors (`vd01`–`vd04`, `vd07`–`vd09`, `mf08`, `mf09`) | **F1**, **F11** |
| Dropped losses, fake assumptions, & bogus overrides (`es01`–`es04`) | **F4**, **F8**, **F9** |
| Name/substring decisions (`O5` invariance violations) | **F1**, **F7**, **F9**, **F10**, **F12** |
| Unmodelled state machines, concurrency, & side channels | **F2**, **F11** |
