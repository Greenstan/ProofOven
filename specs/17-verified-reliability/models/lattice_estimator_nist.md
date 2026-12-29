# Reference-Tool Study: `lattice-estimator`, NIST PQC Categories, and Cryptanalytic Cost Models

**Scope:** Phase A2 reference-tool study for ProofOven Spec 17 (`specs/17-verified-reliability/orchestrator_prompt.md`, §2 principle 6, §4 A2, §5.4, §7 O4).
This note documents Albrecht et al.'s `lattice-estimator`, NIST PQC Security Categories 1–5 (FIPS 203/204/205), concrete ML-KEM/ML-DSA benchmark tables, published reference complexity formulas for classical/quantum/code-based attacks, known estimator bugs/discrepancies, and ProofOven's estimator provenance and cross-checking architecture.

---

## 1. Albrecht et al.'s `lattice-estimator`

### 1.1 Identity, Dependencies, and License

- **Repository:** `https://github.com/malb/lattice-estimator` (maintained by Martin R. Albrecht et al.; successor to the 2015 LWE Estimator from Martin R. Albrecht, Rachel Player, and Sam Scott, *"On the concrete hardness of Learning with Errors"*, *Journal of Mathematical Cryptology*, 2015).
- **License:** **GNU LGPL-3.0-or-later (`LGPLv3+`)**.
- **Runtime Dependency:** Requires **SageMath** (licensed **GPLv3**; multi-GB install, invoked via `sage -python` or a Sage Docker container).
- **ProofOven Licensing & Packaging Rule (§5.4, §14):** Never vendor or link `lattice-estimator` or SageMath into MIT-licensed ProofOven. Ship versioned, provenance-tagged **precomputed tables** (generated offline from pinned commits) and support optional live cross-checking via an external SageMath/Docker process. Ask user approval before installing SageMath/Docker locally (§14).

### 1.2 Supported Hardness Problems

`lattice-estimator` estimates the concrete classical and quantum cost of solving:
- **LWE (`LWE.Parameters`):** Plain Learning With Errors parameterized by $(n, q, \chi_s, \chi_e, m)$. **Ring-LWE** and **Module-LWE** (used in ML-KEM, ML-DSA) are evaluated by reducing to plain LWE of dimension $n_{\text{eff}} = k \cdot n$ (forgetting algebraic ring/module structure; see §1.5 for caveats).
- **SIS / MSIS (`SIS.Parameters`):** Short Integer Solution (relevant to ML-DSA EUF-CMA unforgeability).
- **NTRU (`NTRU.Parameters`):** NTRU-family assumptions (including dense-sublattice / overstretched NTRU checks).

### 1.3 Attack Models Implemented

The estimator optimizes attack parameters (number of samples $m$, BKZ block size $\beta$, guessing dimension $\zeta$, FFT/MitM split) across all major known algorithms and takes the **minimum** cost:

| Attack Family | Estimator Entry Point | Core Technique |
| --- | --- | --- |
| **Primal uSVP** | `LWE.primal_usvp` | Kannan's embedding of LWE error into a Unique-SVP lattice; solved via BKZ-$\beta$. |
| **Primal BDD** | `LWE.primal_bdd` | Lattice reduction (BKZ-$\beta$) followed by Babai nearest-plane / enumeration decoding. |
| **Primal Hybrid** | `LWE.primal_hybrid` | Combines BKZ-$\beta$ with Meet-in-the-Middle (MitM) / exhaustive guessing over a subset of secret coordinates (effective for sparse/small secrets). |
| **Dual** | `LWE.dual` | Finds a short vector in the dual lattice to distinguish LWE samples from uniform. |
| **Dual Hybrid** | `LWE.dual_hybrid` | Combines dual lattice sieving with guessing / FFT distinguishing (including **MATZOV 2022** optimizations). |
| **Coded-BKW** | `LWE.bkw` | Sample-heavy Blum-Kalai-Wasserman collision/reduction attack (requires huge $m$; typically non-competitive for bounded-sample KEMs). |
| **Arora-Ge** | `LWE.arora_ge` | Algebraic linearization / Gröbner-basis attack (effective only for very small noise / abundant samples). |
| **Exhaustive / MitM** | `LWE.mitm` / guessing | Direct search over the secret distribution support. |

### 1.4 Core-SVP and Concrete Gate Cost Models (`estimator.reduction.RC`)

Lattice reduction (BKZ-$\beta$) dominates modern lattice attacks; its cost depends critically on the chosen **SVP oracle cost model** (`estimator.reduction.RC`):

| Model Class (`RC.*`) | Regime | Core Asymptotic Formula ($\log_2$ ops/gates) | Reference / Notes |
| --- | --- | --- | --- |
| **`RC.ADPS16`** / **`RC.BDGL16`** (Core-SVP classical) | Classical | $0.292\,\beta$ *(exact $\log_2\sqrt{3/2} \approx 0.29248\,\beta$)* | Becker–Ducas–Gama–Laarhoven (SODA 2016) / Alkim–Ducas–Pöppelmann–Schwabe (USENIX 2016). **Core-SVP** counts 1 SVP oracle call and ignores polynomial factors, BKZ tours, and memory access costs (conservative lower bound on classical sieving). |
| **`RC.LaaMosPol14`** (Core-SVP quantum, classic) | Quantum | $0.265\,\beta$ | Laarhoven–Mosca–Pollock (2014) / ADPS16: Grover-accelerated lattice sieving. Standard NIST Round 3 quantum Core-SVP baseline. |
| **`RC.ChaLoy21`** (Core-SVP quantum, improved) | Quantum | $0.257\,\beta$ | Chailloux & Loyer (ASIACRYPT 2021), *"Lattice sieving via quantum random walks"*: locality-sensitive filtering + quantum random walks (assumes QRAM). |
| **`RC.MATZOV`** | Classical (gates) | $\approx 0.292\,\beta + 16.4$ *(plus tour/FFT overheads)* | MATZOV (April 2022), *"Report on the Security of LWE: Improved Dual Lattice Attack"*: concrete gate-count model + FFT-accelerated dual-hybrid attack; used as modern concrete-gate default in `lattice-estimator`. |
| **`RC.Kyber`** | Classical/Quantum | Kyber-spec Core-SVP wrapper | Historical model used to reproduce CRYSTALS-Kyber submission tables (see bug `#246` below). |

**Critical Model Caveat (Ducas–Pulles, CRYPTO 2023):**
Léo Ducas and Ludo Pulles (CRYPTO 2023) scrutinized the **heuristic independence assumptions** underlying MATZOV-style FFT dual-hybrid attacks, showing that correlations among filtered dual vectors can invalidate naive advantage estimates in certain parameter regimes. Consequently, ProofOven must **always label the exact cost model** (e.g., `RC.BDGL16 (Core-SVP)` vs. `RC.MATZOV (dual-hybrid)` vs. `RC.ChaLoy21`) and never silently treat one model's bit-count as universal ground truth.

### 1.5 Known Bugs, Discrepancies, and Limitations in `lattice-estimator`

Documented issues in `malb/lattice-estimator` directly motivate ProofOven's differential and provenance guards:

1. **Issue `#246` (`LWE.dual_hybrid` silent omission under `RC.Kyber`):** `Kyber.short_vectors` lacked the `sieve_dim` parameter, causing `LWE.dual_hybrid` to fail/be omitted under `RC.Kyber` — hiding lower dual-hybrid costs relative to BDD for Kyber-512/768/1024.
2. **Issue `#219` (MATZOV sawtooth optimization misses):** The MATZOV $\zeta/t$ search grid (`early_abort_range`, `step=10`) can jump over global minima on sawtooth-shaped cost surfaces, over-estimating security if not searched carefully.
3. **Issue `#249` (MATZOV sample count $m = n$ behavior):** Questions around whether `dual_hybrid` optimally exploits $m \neq n$ samples.
4. **Issues `#38`, `#53`, `#74`, `#75` (High-dimension numerical instability):** MPFR precision errors and execution timeouts for large lattice dimensions (e.g., $n \ge 2^{15}$, relevant to FHE parameter sets).
5. **Structural / Algebraic Blind Spot:** Reducing Ring-LWE / Module-LWE / NTRU to plain LWE ignores potential **algebraic attacks** (e.g., subfield/overstretched NTRU attacks, cyclotomic unit attacks, or bad-modulus NTT structure). ProofOven must record *"Model assumes no algebraic speedup over plain LWE"* in the output metadata.

---

## 2. NIST PQC Security Categories 1–5 (FIPS 203, 204, 205)

### 2.1 Category Definitions, Gate Floors, and `MAXDEPTH`

In the NIST PQC Call for Proposals (2016) and subsequent standardization reports, NIST defined five security strength categories anchored to concrete **classical** and **quantum** gate counts of reference symmetric primitives (AES key search and SHA collision search):

| NIST Category | Reference Primitive & Attack | Nominal Security | Classical Gate Floor (NIST 2016) | Quantum Gate Floor (NIST 2016) | Standardized PQC Instances |
| :---: | --- | --- | --- | --- | --- |
| **1** | **AES-128** exhaustive key search | 128-bit classical | $\approx 2^{143}$ gates | $\approx 2^{170} / \text{MAXDEPTH}$ | **ML-KEM-512** (FIPS 203), **SLH-DSA-\*-128{s,f}** (FIPS 205) |
| **2** | **SHA-256 / SHA3-256** collision search | 128-bit collision | $\approx 2^{146}$ gates | *(collision; quantum BHT/CNS models)* | **ML-DSA-44** (FIPS 204) |
| **3** | **AES-192** exhaustive key search | 192-bit classical | $\approx 2^{207}$ gates | $\approx 2^{233} / \text{MAXDEPTH}$ | **ML-KEM-768** (FIPS 203), **ML-DSA-65** (FIPS 204), **SLH-DSA-\*-192{s,f}** (FIPS 205) |
| **4** | **SHA-384 / SHA3-384** collision search | 192-bit collision | $\approx 2^{210}$ gates | *(collision; quantum models)* | *(none in FIPS 203/204/205)* |
| **5** | **AES-256** exhaustive key search | 256-bit classical | $\approx 2^{272}$ gates | $\approx 2^{298} / \text{MAXDEPTH}$ | **ML-KEM-1024** (FIPS 203), **ML-DSA-87** (FIPS 204), **SLH-DSA-\*-256{s,f}** (FIPS 205) |

**Role of `MAXDEPTH`:**
Because Grover's algorithm parallelizes poorly (splitting search across $S$ quantum processors reduces depth only by $\sqrt{S}$, increasing total quantum gate work by $\sqrt{S}$), NIST bounds the maximum sequential quantum circuit depth an adversary can run as `MAXDEPTH`:
- **$2^{40}$**: ~1 year of sequential logical gates at plausible near-term clock rates.
- **$2^{64}$**: ~1 year at ~100 GHz–1 THz logical gate rates (common conservative reference).
- **$2^{96}$**: ~1,000 years at atomic/physical speed-of-light limits.

For a symmetric cipher of key length $k$ with oracle circuit cost $G_{\text{AES}}$, Grover search constrained to depth $\le \text{MAXDEPTH}$ requires roughly $2^k / \text{MAXDEPTH}$ total quantum gate effort (up to circuit depth/width factors, yielding NIST's $2^{170}/\text{MAXDEPTH}$, $2^{233}/\text{MAXDEPTH}$, $2^{298}/\text{MAXDEPTH}$ floors based on Grassl et al.'s AES quantum circuits).

---

## 3. Concrete PQC Benchmark Tables (FIPS 203 & FIPS 204)

### 3.1 ML-KEM (FIPS 203 / CRYSTALS-Kyber v3.02)

All ML-KEM parameter sets operate over $R_q = \mathbb{Z}_q[X]/(X^{256}+1)$ with $n = 256$, $q = 3329$, and centered binomial distribution $\text{CBD}_\eta$:

| Parameter Set | NIST Cat. | $k$ | $(\eta_1, \eta_2)$ | $(d_u, d_v)$ | Core-SVP Classical (`BDGL16`, $0.292\beta$) | Core-SVP Quantum (`LaaMosPol14`, $0.265\beta$) | BKZ $\beta$ / MATZOV Gates |
| --- | :---: | :---: | :---: | :---: | :---: | :---: | --- |
| **ML-KEM-512** | 1 | 2 | $(3, 2)$ | $(10, 4)$ | **118 bits** | **107 bits** | `UNVERIFIED` *(exact $\beta \approx 406\text{–}407$ & MATZOV gates to be populated via pinned `lattice-estimator` run in Phase C)* |
| **ML-KEM-768** | 3 | 3 | $(2, 2)$ | $(10, 4)$ | **183 bits** | **166 bits** | `UNVERIFIED` *(exact $\beta \approx 625\text{–}626$ & MATZOV gates to be populated via pinned run)* |
| **ML-KEM-1024** | 5 | 4 | $(2, 2)$ | $(11, 5)$ | **256 bits** | **232 bits** | `UNVERIFIED` *(exact $\beta \approx 873\text{–}874$ & MATZOV gates to be populated via pinned run)* |

*Note:* The Core-SVP numbers (`118 / 183 / 256` classical, `107 / 166 / 232` quantum) are the published CRYSTALS-Kyber v3.02 Core-SVP floors (omitting polynomial/memory factors). Under concrete gate models (e.g., `RC.MATZOV` or NIST's gate-count comparisons against AES-128's $2^{143}$ classical gates), ML-KEM-512's classical gate security sits around the Category 1 threshold (and has been actively debated under MATZOV vs. Ducas-Pulles).

### 3.2 ML-DSA (FIPS 204 / CRYSTALS-Dilithium)

All ML-DSA parameter sets operate over $R_q = \mathbb{Z}_q[X]/(X^{256}+1)$ with $n = 256$, $q = 8380417 = 2^{23} - 2^{13} + 1$, relying on **MSIS** (strong unforgeability) and **MLWE** (key recovery / zero-knowledge):

| Parameter Set | NIST Cat. | $(k, \ell)$ | $\eta$ | Reported Core-SVP Classical Range | Exact MSIS / MLWE Split (Classical & Quantum) |
| --- | :---: | :---: | :---: | :---: | --- |
| **ML-DSA-44** (Dilithium2) | 2 | $(4, 4)$ | 2 | ~123–128 bits | `UNVERIFIED` *(populate exact Dilithium Table 2 MSIS/MLWE bits and pinned `lattice-estimator` output in Phase C)* |
| **ML-DSA-65** (Dilithium3) | 3 | $(6, 5)$ | 4 | ~186–192 bits | `UNVERIFIED` *(populate exact MSIS/MLWE split via pinned `lattice-estimator` run in Phase C)* |
| **ML-DSA-87** (Dilithium5) | 5 | $(8, 7)$ | 2 | ~255–265 bits | `UNVERIFIED` *(populate exact MSIS/MLWE split via pinned `lattice-estimator` run in Phase C)* |

---

## 4. Published Reference Formulas (Non-Lattice Primitives)

ProofOven's estimator (`compiler/crates/proofoven-estimators/`) covers classical, symmetric, hash, code-based, and quantum adversaries in addition to lattices. Every formula must be explicitly versioned and cited:

### 4.1 General Number Field Sieve (GNFS) — Factoring & Prime-Field DLP

- **Asymptotic complexity** for modulus $N$ (integer factoring, RSA) or prime $p$ (finite-field DLP $\mathbb{F}_p^*$):
  $$L_N\!\left[\frac{1}{3},\, c\right] = \exp\!\left((c + o(1))\,(\ln N)^{1/3}(\ln \ln N)^{2/3}\right), \qquad c = \left(\frac{64}{9}\right)^{1/3} \approx 1.922999$$
- **Concrete calibration caveat:** Evaluating $\log_2 L_N[1/3, 1.923]$ literally omits the $o(1)$ prefactor/constant offset and can drift by 10–20 bits from standards. ProofOven must calibrate against published standards (**NIST SP 800-57 Part 1 Rev. 5** / ECRYPT-CSA / Lenstra-Verheul): e.g., RSA/FF-DLP 2048-bit → 112 bits, 3072-bit → 128 bits, 7680-bit → 192 bits, 15360-bit → 256 bits — explicitly citing the calibration formula and offset!
- **Quantum regime:** Shor's algorithm solves factoring and DLP in polynomial time $O((\log N)^3)$ (broken against CRQC: `ASSUMPTION-BROKEN` under quantum threat model).

### 4.2 Pollard's Rho (Generic Group DLP / ECDLP)

- **Complexity** in a cyclic group of **prime** order $r$:
  $$T_{\text{rho}}(r) = \sqrt{\frac{\pi r}{2}} \quad \text{group operations} \implies \log_2 T_{\text{rho}}(r) \approx \frac{1}{2}\log_2 r + 0.326 \text{ bits}$$
- **Composite-order / Pohlig–Hellman Guard (Principle 5 & Corpus Category B):** If the group order $N = \prod p_i^{e_i}$ is composite or has a small subgroup factor $p_{\min}$, Pollard's rho + Pohlig–Hellman reduces security to $\frac{1}{2}\log_2 p_{\max}$ (and subgroup confinement / Legendre-symbol attacks can break DDH completely in $\mathbb{Z}_p^*$ in $O(1)$!). ProofOven MUST inspect the prime-order subgroup parameter and NEVER apply $\frac{1}{2}\log_2 p$ blindly to $\mathbb{Z}_p^*$ or composite-order groups.
- **Quantum regime:** Shor's algorithm breaks ECDLP in polynomial time.

### 4.3 Information Set Decoding (ISD) — Code-Based Cryptography (Syndrome Decoding)

For an $[n, k]$ binary linear code (rate $R = k/n$) with error weight $t$ (e.g., Classic McEliece, HQC, BIKE):
- **Prange (1962):** Expected iterations $\binom{n}{t} / \binom{n-k}{t}$, each costing polynomial Gaussian elimination ($\approx (n-k)^2 n$ bit ops).
- **Asymptotic full-distance / worst-case binary ISD exponents** ($\text{Time} = 2^{\tau n + o(n)}$):
  - **Stern (1988):** $\tau \approx 0.0556$ (single-level meet-in-the-middle weight splitting).
  - **BJMM (Becker–Joux–May–Meurer, EUROCRYPT 2012):** $\tau \approx 0.0493\text{–}0.0494$ (multi-level representation technique).
  - **May–Ozerov (EUROCRYPT 2015):** $\tau \approx 0.0473$ (nearest-neighbor search subroutine; note that concrete finite-length instances often suffer large prefactors where BJMM/Stern outperform May-Ozerov).
- **Concrete estimation:** For concrete $(n, k, t)$ parameters, asymptotic $\tau n$ alone is insufficient; ProofOven should cross-check concrete ISD costs against published reference estimators (e.g., Esser–Bellini `CryptographicEstimators`, `https://github.com/Crypto-TII/CryptographicEstimators`, license `UNVERIFIED` — check before adoption).

### 4.4 BKW (Blum–Kalai–Wasserman) — LPN & LWE

- **Asymptotic complexity:** Subexponential $2^{O(n / \log n)}$ time and **sample** complexity when unbounded samples are available (e.g., LPN).
- **Concrete LWE parameterization:** Albrecht–Player–Scott (2015) / `lattice-estimator` (`LWE.bkw`) optimizes step count $a$ and block width $b$ (with coded-BKW + LF1/LF2 hypothesis testing).
- **Sample-budget guard:** BKW requires $m \approx 2^{b}$ samples; if a scheme exposes only bounded samples (e.g., $m = O(n)$ in ML-KEM), BKW is inapplicable unless the estimator explicitly models the available sample budget $m$.

### 4.5 Symmetric Key Search, Collisions, and Grover's Algorithm

- **Classical exhaustive search (universal key-space cap):** For any scheme with key space $\mathcal{K}$, classical security is **strictly capped** at $\le \log_2 |\mathcal{K}|$ bits (regardless of how strong the internal primitive or proof reduction claims to be!).
- **Classical collision search (birthday bound):** For an $n$-bit hash/MAC/tag output, generic collision cost is $\le 2^{n/2}$ evaluations ($n/2$ bits; memory-less via Pollard rho / van Oorschot–Wiener parallel collision search).
- **Grover's algorithm (quantum unstructured search):**
  - Unbounded depth: $O(\sqrt{|\mathcal{K}|}) = O(2^{k/2})$ oracle queries ($\frac{1}{2}\log_2 |\mathcal{K}|$ query bits).
  - Under NIST `MAXDEPTH` constraint ($D \in \{2^{40}, 2^{64}, 2^{96}\}$): parallelizing Grover over $S$ instances yields only $\sqrt{S}$ depth reduction, raising total gate work to $\Omega(2^k \cdot G_{\text{oracle}} / D)$ when $D < 2^{k/2}$.
  - ProofOven MUST report whether a quantum estimate is **query-only ($k/2$)** or **MAXDEPTH-bounded gate cost**, citing the exact `MAXDEPTH` value.

---

## 5. Recommendations for ProofOven's Estimator Architecture (Wave W3 & Oracle O4)

1. **Mandatory Provenance Tuple on Every Number (§2 Principle 6):**
   Every concrete bit-security figure emitted by `oven estimate` or `oven bake` MUST carry structured provenance:
   - `assumption_id` (resolved registry ID, never a string heuristic);
   - `parameters` (exact evaluated values from the user's program, e.g., $n, k, q, \eta, |\mathcal{K}|$; **missing parameters MUST produce `ASSUMPTION-UNRESOLVED` / `UNSUPPORTED`, never silent defaults!**);
   - `attack_family` (e.g., `primal_usvp`, `dual_hybrid`, `gnfs`, `pollard_rho`, `key_space_cap`, `grover`);
   - `cost_model` (e.g., `core-svp-bdgl16-0.292b`, `core-svp-chaloy21-0.257b`, `matzov-2022-gates`, `nist-sp800-57-gnfs`, `nist-2016-maxdepth-2^64`);
   - `source` (paper/standard citation OR `precomputed-table` pinned to exact `malb/lattice-estimator` commit SHA + SageMath version, OR `live-sage` run metadata).
2. **Precomputed Tables vs. Live `lattice-estimator` Runs (§5.4):**
   - **Default (fast, zero-Sage, MIT-clean):** Ship a versioned, checksummed table file (e.g., `lattice_tables.toml` / `.json`) containing precomputed `lattice-estimator` outputs across standard PQC parameter sets (ML-KEM-512/768/1024, ML-DSA-44/65/87, plus perturbation grid for Corpus Category B) generated offline from a pinned `malb/lattice-estimator` commit across `RC.BDGL16`, `RC.LaaMosPol14`, `RC.ChaLoy21`, and `RC.MATZOV`.
   - **Interpolation / Out-of-Table Parameters:** Never silently extrapolate or substitute a nearby table entry to report `MEETS TARGET` / `PROVED`! If a user supplies custom LWE/MLWE parameters outside the precomputed table and no live Sage backend is enabled, emit `UNKNOWN(ENGINE-UNAVAILABLE: lattice-estimator / SageMath required for custom LWE parameters)` (or run an audited conservative lower bound clearly tagged as experimental/uncertain, never `PROVED`).
   - **Optional Live Cross-Check (Oracle O4 & `--estimator-backend sage`):** Invoke `malb/lattice-estimator` via Docker/SageMath subprocess, pin its git commit, capture exact stdout, and fail CI if any precomputed table entry diverges from the live run.
3. **Monotone Composition & Conservative Bounds:**
   - Always take the **minimum** over: (a) the generic key-space cap $\log_2 |\mathcal{K}|$ (classical) / Grover bound (quantum), (b) generic output/birthday caps, (c) every applicable attack family in the selected threat model, and (d) any proved reduction loss subtracted from the assumption's concrete hardness.
   - User/catalog **overrides may only lower** an estimate (§2 Principle 6); attempting to override upward MUST be rejected or downgrade the verdict to `ADMITTED(override)`.
   - If the proved concrete bound falls below the user's stated target security level $\lambda$, report **`BURNT-WEAK`** citing the exact cost model and version (§1).
4. **Adapter Guards for Known `lattice-estimator` Pitfalls:**
   - Never invoke deprecated `RC.Kyber` (issue `#246`); pin an upstream commit where `#246` and `#219` are audited/fixed, and always run `primal_usvp`, `primal_bdd`, `primal_hybrid`, `dual`, and `dual_hybrid` explicitly so a silent exception in one attack cannot be skipped (fail closed if any attack throws an exception!).
   - Catch MPFR/numerical errors (`#38`/`#53`/`#74`) and map them to `INCONCLUSIVE(estimator-error)` rather than ignoring the failing attack.
