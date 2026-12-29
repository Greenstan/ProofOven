# Reference-Tool Study: hax (Cryspen) and Related Verified-Crypto / E-Graph / ZK Papers

**Scope:** Phase A2 reference-tool study for ProofOven Spec 17 (`specs/17-verified-reliability/orchestrator_prompt.md`, §4 A2).
This note studies **hax (Cryspen)** as prior art for translating a mainstream programming language into multiple formal verification backends (ProVerif, F\*, Rocq/SSProve, EasyCrypt, Lean) and documenting a minimal Trusted Computing Base (TCB), followed by a dedicated benchmark and capability synthesis of seven curated papers in `research/`.

---

## 1. hax (Cryspen)

### 1.1 Identity, Citations, and License

- **Repository:** `https://github.com/cryspen/hax` (developed by Cryspen and Inria).
- **Primary Papers:**
  - Karthikeyan Bhargavan, Maxime Buyse, Lucas Franceschino, Lasse Letager Hansen, Franziskus Kiefer, Jonas Schneider-Bensch, and Bas Spitters, *"hax: Verifying Security-Critical Rust Software using Multiple Provers"*, VSTTE / IACR ePrint 2025/142 (`https://eprint.iacr.org/2025/142`).
  - Karthikeyan Bhargavan, Lasse Letager Hansen, Franziskus Kiefer, Jonas Schneider-Bensch, and Bas Spitters, *"Formal Security and Functional Verification of Cryptographic Protocol Implementations in Rust"*, ACM CCS.
- **License:** **Apache-2.0** (verified on `cryspen/hax`). Ecosystem crates (e.g., `libcrux`) use permissive Apache-2.0 / MIT licensing. Compatible with MIT-licensed ProofOven as an external reference tool / inspiration; do not copy code without explicit approval.

### 1.2 Semantics and Translation Architecture

hax does not define a standalone verification logic; instead, it bridges **executable Rust** (restricted to a pure/functionalizable, panic-analyzable subset annotated with `hax-lib` contracts) to existing proof assistants and protocol verifiers.

The pipeline splits cleanly into two halves:

1. **Frontend Extraction (Rust, hooked into `rustc`):**
   - `hax-driver` invokes `rustc` and extracts typed compiler IRs via `hax-frontend-exporter`: **HIR** (High-Level IR), **THIR** (Typed High-Level IR — type-checked, lightly desugared function bodies that preserve high-level expression structure while resolving types), and **MIR** (Mid-Level IR).
   - A stateful translation trait (`SInto`) converts `rustc` internal types (`thir::ExprKind`, `thir::StmtKind`, trait impls, attributes) into a backend-agnostic hax AST, stripping compiler-internal ID indirections.
2. **Engine Transformation Phases (OCaml, with ongoing Rust rewrite):**
   - The engine runs a backend-specific sequence of **typed AST transformation phases**.
   - Each phase takes an AST parameterized by a type-level feature set and emits an AST with specific Rust features eliminated (e.g., resolving trait bounds and associated types, rewriting mutable borrows and imperative loops into functional state-passing / monadic combinators, desugaring `match` and local `self`, resugaring tuples).
   - Enforcing feature elimination in the engine's type system guarantees that a backend printer never encounters an unlowered Rust construct silently.
3. **Backend Printers:**
   - **F\*:** Primary production backend (used for `libcrux`). Targets F\*'s dependently-typed, SMT-backed refinement-type system for panic freedom, integer-bounds safety, functional correctness against mathematical specifications, and secret independence.
   - **ProVerif:** Translates Rust protocol state machines (e.g., TLS 1.3 / Bertie, OpenMLS, HPKE) into applied pi-calculus / ProVerif models for automated symbolic secrecy and authentication verification.
   - **Rocq (formerly Coq) / SSProve:** Extracts functional Rust into Rocq for interactive proofs and state-separating computational cryptographic proofs in SSProve.
   - **EasyCrypt:** Targets EasyCrypt's probabilistic relational Hoare logic (pRHL) for computational game-based proofs. *(Note: exact current feature coverage and maintenance status of the EasyCrypt and SSProve backends relative to F\*, Rocq, Lean, and ProVerif is `UNVERIFIED` without inspecting a pinned `cryspen/hax` commit.)*
   - **Lean:** Targets Lean 4 (and interacts with the Charon/Aeneas ecosystem for Rust-to-Lean verification).

### 1.3 Trusted Computing Base (TCB) Documentation and Minimization

hax explicitly delineates its TCB into five layers:

1. **Translation Toolchain:** `cargo-hax`, `hax-driver`, `hax-frontend-exporter`, and the engine transformation phases. A bug in any lowering pass can cause the verified formal model to diverge from Rust semantics.
2. **Core Library Models (`hax-core-models`):** Hand-written formal models of Rust's `core`, `alloc`, and `std` primitives (slices, integers, iterators, bit operations). Any discrepancy between a model and `rustc`'s actual runtime behavior breaks end-to-end soundness.
3. **Backend Provers and Solvers:** F\* + Z3, ProVerif, Rocq kernel, EasyCrypt + SMT solvers, or Lean kernel.
4. **Rust Compiler and Hardware (`rustc` / LLVM / CPU):** Unlike Jasmin or CompCert, hax verifies Rust source, not compiled assembly. Compiler miscompilations or constant-time-breaking LLVM optimizations remain in the TCB.
5. **User Specifications, Contracts, and Annotations:** `hax-lib` pre-/post-conditions (`requires`, `ensures`), mathematical reference specs, and any excluded/opaque items or external `assume val` axioms.

**How hax minimizes TCB:**
- Uses `rustc`'s own type-checked THIR/MIR rather than writing a custom Rust parser/typechecker.
- Factors lowering into small, typed, auditable passes rather than ad-hoc backend printers.
- Keeps Rust implementations mostly pure/safe so minimal `unsafe` code sits outside extraction.

### 1.4 Known Translation-Gap Pitfalls and Soundness Critiques

Independent security research—most notably Nadim Kobeissi / Symbolic Software's 2026 analysis (*"Verification Facade: Masquerading Insecure Cryptographic Implementations as Verified Code"*)—highlights structural failure modes in translation-based verification pipelines like hax:

1. **The "Verification Facade" (Silent Model Divergence):**
   - A project can pass extraction and backend proof checks with clean CI badges while the verified formal model silently diverges from the compiled Rust code.
   - Standard functional KATs (e.g., encrypt-then-decrypt) do not catch edge-case divergence between the extracted model and compiled binary.
2. **Escape Hatches (`#[hax_lib::exclude]`, `#[hax_lib::opaque]`, `#[hax_lib::opaque_type]`, `assume val`):**
   - Developers use `#[exclude]` or `#[opaque]` to bypass unsupported Rust idioms (e.g., `unsafe` SIMD intrinsics, complex loops, I/O) and supply hand-written F\* `assume val` fills.
   - Over-reliance or silent skipping of critical paths (e.g., rejection-sampling loops or arithmetic bounds checks) leaves unverified holes inside code marketed as "formally verified".
3. **Integer Semantics, Overflow, and Panic Modeling:**
   - Rust debug vs. release overflow behavior (`wrapping_*` vs. panicking arithmetic) must be modeled faithfully; if the extracted model assumes mathematical integers or omits panic branches, a panic or wrap-around in compiled Rust can violate security or availability.
4. **Mutable Borrows, Loops, and `unsafe` Intrinsics:**
   - Functionalization of mutable state and loops restricts expressivity; hardware-accelerated paths (e.g., AVX2/NEON vectorization in `libcrux`) often require separate hand-written models or remain outside automatic extraction.

### 1.5 Status and Failure Reporting

hax is a **translator**, not a verdict-issuing prover itself; failures occur at extraction time (Rust compiler/hax diagnostics for unsupported constructs, phase invariant errors) or downstream in the target backend (F\*, ProVerif, Rocq, EasyCrypt, Lean). Exact verbatim `cargo-hax` CLI error/diagnostic strings and exit codes are `UNVERIFIED` (not captured from a pinned binary).

### 1.6 Upstream Benchmarks and Case Studies

- **`libcrux` (`libcrux-ml-kem`, `libcrux-ml-dsa`, SHA-3, ChaCha20-Poly1305):** Cryspen's flagship high-assurance Rust crypto library, implementing FIPS 203 ML-KEM-512/768/1024 and FIPS 204 ML-DSA with F\* proofs via hax for panic freedom, functional correctness, and secret independence (adopted/evaluated by Google, Signal, Mozilla). *(Exact LoC counts and F\* verification runtimes for `libcrux-ml-kem` are `UNVERIFIED` without direct access to the ePrint 2025/142 PDF.)*
- **Protocol implementations:** Bertie (TLS 1.3 in Rust), OpenMLS, HPKE — extracted to ProVerif for symbolic security properties.

### 1.7 What ProofOven Should Adopt (and Avoid) from hax

| Practice | Adopt / Guard in ProofOven |
| --- | --- |
| **Typed multi-phase IR lowering** | **Adopt:** ProofOven's translators to Tamarin, ProVerif, CryptoVerif, EasyCrypt, and Lean should use typed phase-by-phase lowering where unsupported constructs fail closed (`UNSUPPORTED(construct, location)`) rather than emitting silent stubs. |
| **Explicit TCB inventory** | **Adopt:** Document translators, core-library models, external provers, and specifications explicitly in `plan/tcb.md` (§2 principle 2). |
| **Escape-hatch auditing** | **Guard:** Never allow an `exclude`, `opaque`, or `assume` / `admit` annotation to yield `PROVED`. Any abstracted or excluded item on a proof path MUST downgrade the verdict to `ADMITTED(listed)` or `UNSUPPORTED`. |
| **Differential testing of extracted models** | **Adopt:** Follow O2/O4/O9 — run exact small-instance semantics and KATs on both the ProofOven source semantics and the translated backend model to prevent a "verification facade". |
| **Artifact provenance** | **Adopt:** Persist the exact translated model file and its SHA-256 digest alongside every `PROVED` verdict (§1.1). |

---

## 2. Research Library Benchmark & Capability Study (`research/`)

This section summarizes seven curated papers stored in `research/`, recording each paper's core capability, TCB/soundness posture, exact benchmark methodology and published numbers (verified directly from the local PDFs), and concrete takeaways for ProofOven.

### 2.1 HACL\* Modularity & Zero-Cost Specialization (`research/ho2021_hacl_star_modularity.pdf`)

- **Citation:** Son Ho, Aymeric Fromherz, and Jonathan Protzenko, *"Modularity, Code Specialization, and Zero-Cost Abstractions for Program Verification"*, arXiv:2102.01644v3 (July 2023).
- **Capability & Architecture:** Solves the tension between modular, functor-style verified code and idiomatic, zero-overhead C extraction in F\*/Low\* + KaRaMeL. Introduces an index-parameterized pattern and an annotation DSL (`[@Specialize]`, `[@Eliminate]`) processed by a 620-LoC **Meta-F\*** elaborator-reflection tactic that rewrites static call graphs into higher-order combinators, then partially evaluates and monomorphizes them at extraction time without code-size explosion or runtime dictionaries. Also introduces a formal generic **Block API → Streaming API** state-machine transformer (wrapping error-prone `alloc`/`init`/`update_block`/`update_last`/`finish`/`free` into a single-state safe streaming API using ghost `seen` byte sequences).
- **TCB & Soundness:** The Meta-F\* rewriting tactic lives entirely in **user-space (untrusted)**; every generated term is re-typechecked by the F\* kernel against user-annotated specialized signatures. F\*'s normalizer, typechecker, Z3 SMT solver, Letouzey-style extraction, KaRaMeL C compiler, and C compiler remain in the TCB. Low\*'s `ST` effect proves spatial/temporal safety and constant-time discipline, but cannot prove absence of heap memory leaks (checked externally via `-fsanitize=memory`).
- **Benchmarks (exact reported figures):**
  - Scale: HACL\* + EverCrypt reached **105k LoC of F\*** compiling to **72k LoC of C** (30k LoC of generated C directly impacted by these techniques); 30 HPKE variants generated from one generic implementation.
  - **Table 1 (Re-verification overhead of tactic-rewritten call graphs):** ChaCha20 `6s (+27%)`, Poly1305 `43s (+17%)`, ChaCha-Poly `19s (+34%)`, Curve25519 `74s (+88%)`, HPKE `231s (+132%)`. The authors flag the `+132%` HPKE outlier as likely **Z3 SMT sensitivity** to slightly reshaped verification conditions.
  - **Table 2 (Streaming API across 14 instantiations — MD5, SHA1, 4×SHA2, 3×Poly1305, 4×Blake2, EverCrypt agile hashing):** `1,667` F\* LoC for generic API/interfaces + `2,533` F\* LoC for instances (`4,200` F\* LoC total) → `8,265` C LoC; verification `334s` total (`103.5s` API + instances), extraction `47.6s`. Cut proof-to-code ratio from **1.11** (old non-generic EverCrypt streaming) to **0.51** (~2× productivity gain). Six streaming hash implementations shipped in CPython 3.12.
- **What ProofOven Can Adopt:**
  - **Untrusted metaprogramming re-checked by the kernel:** ProofOven tactics, rewrite macros, and scheme-specialization generators must stay outside the TCB, with every elaborated output re-checked by the Lean/V3 kernel (§2 principle 2).
  - **SMT brittleness awareness:** Minor syntactic reshaping of VCs can cause >2× SMT verification-time swings; ProofOven's solver adapters must enforce deterministic resource limits and isolate per-obligation VCs.
  - **Explicit state-machine contracts:** Capturing informal crypto folk-knowledge (like block vs. streaming APIs) as formal typed interfaces aligns with ProofOven's `kind` contracts (§3).

### 2.2 Fiat-Crypto (`research/erbsen2019_fiat_crypto.pdf`)

- **Citation:** Andres Erbsen, Jade Philipoom, Jason Gross, Robert Sloan, and Adam Chlipala, *"Simple High-Level Code For Cryptographic Arithmetic – With Proofs, Without Compromises"*, IEEE S&P 2019. **License:** MIT (`https://github.com/mit-plv/fiat-crypto`).
- **Capability & Architecture:** Synthesizes fastest-known constant-time C implementations of finite-field modular arithmetic (both unsaturated Solinas/pseudo-Mersenne and saturated word-by-word Montgomery) from short high-level Coq functional templates using CPS partial evaluation + a **certified Coq compiler** (linearization, constant folding, interval **word-size bounds inference** over first-order de Bruijn ASTs converted from PHOAS). Non-obvious algebraic identities (e.g., Karatsuba) use an `equivalently(e1, e2)` combinator whose equality side condition is discharged by Coq's `ring` tactic.
- **TCB & Soundness:** Remarkably small TCB: **Coq kernel + short whiteboard-level specs + simple C pretty-printer + C compiler** (no SMT solver and no CAS in the TCB!). Limitations explicitly acknowledged: stops at C (GCC 7.1.1 miscompiled P-256 saturated code; Clang 4.0 segfaulted), and constant-time is guaranteed by construction only for straight-line code.
- **Benchmarks (exact reported figures):**
  - **X25519 scalar multiplication** (Intel Broadwell i7-5600U kernel module, avg of 15,000 trials, GCC 7.3 `-O3 -fwrapv`): Fiat-Crypto Variant B `152,195` cycles vs. `amd64-64` asm `151,586`, `OLHFR` asm `121,444`, `sandy2x` asm `154,313`, HACL\* `154,982`, `curve25519-donna` 64-bit `168,502`; 32-bit Fiat-Crypto `310,585` vs. `donna32` `529,812`. Deployed in BoringSSL (Chrome 64+, Android, Cloudflare).
  - **P-256 mixed Jacobian+affine addition:** Fiat-Crypto A `1,143` cycles (icc) vs. OpenSSL 64-bit C `1,151` (clang); assembly `nistz256` ~`550` (+ADX) / ~`650` (AMD64). Deployed in BoringSSL (Chrome 65+).
  - **80 prime fields scraped from `curves@moderncrypto.org`** (Tables I & II, 1,000× 256-bit Montgomery ladder on x86 Haswell 64-bit & ARMv7-A 32-bit): **1.25× to 10× speedup** over variable-time GMP `mpn` (and larger over constant-time `mpn_sec`). Several larger 32-bit Montgomery primes hit Coq's 1-hour proof/compilation timeout (Ltac reification + `Qed` memory bottlenecks).
  - **Appendix A (26-bug real-world crypto survey):** Categorizes 26 real CVEs/bugs across carrying (`CVE-2017-3732`, `ed25519-amd64-64-24k`), canonicalization, limb overflow (`CVE-2014-3570`), missing EC edge cases (point at infinity, invalid-curve attacks), and crypto primitive parameter errors (`socat#7` non-prime DH modulus, CryptoNote composite-order double-spend).
- **What ProofOven Can Adopt:**
  - **Proof-carrying algebraic side conditions (`equivalently`):** Mirrors ProofOven Principle 5 — a rewrite fires only when its typed soundness side condition is discharged in the kernel.
  - **No SMT/CAS in the trusted kernel:** Keeping ProofOven's V3 kernel checked strictly by Lean (without trusting external SMT/CAS tools) matches Fiat-Crypto's minimal-TCB gold standard.
  - **Corpus seed from Appendix A:** The 26 concrete bug families (especially non-prime DH moduli, composite-order subgroups, canonicalization/overflow) directly inform ProofOven corpus Categories B & C (§8).

### 2.3 `egg`: Fast and Extensible Equality Saturation (`research/willsey2020_egg_equality_saturation.pdf`)

- **Citation:** Max Willsey, Chandrakana Nandi, Yisu Remy Wang, Oliver Flatt, Zachary Tatlock, and Pavel Panchekha, *"egg: Fast and Extensible Equality Saturation"*, arXiv:2004.03082v3 / POPL 2021 (~5,000 LoC Rust; `https://github.com/egraphs-good/egg`).
- **Capability & Architecture:** General-purpose Rust equality saturation library solving the term-rewriting phase-ordering problem. Introduces:
  1. **Deferred rebuilding:** Splits each iteration into a read-only e-matching phase, a write-only merge phase, and a single amortized `rebuild()` restoring hashcons and congruence invariants (Theorem 3.1 proves termination and congruence restoration). Makes equality saturation invariant to rewrite-rule ordering.
  2. **E-class analyses:** Lifts join-semilattice abstract interpretation (`make`, `join`, `modify`) directly into the e-graph, enabling constant folding, free-variable tracking, conditional rewrites (`lhs => rhs if cond`), and dynamic appliers.
  3. **Rule scheduling:** Backoff scheduler prevents expansive rules (associativity/distributivity) from exploding the e-graph.
- **TCB & Soundness:** Equality saturation is only as sound as its rewrite rules and e-class analysis semilattice laws (idempotence of `modify`, lattice axioms for `join`). Importantly, `egg` as presented in this paper does **not** emit machine-checked proofs (though proof-producing e-graphs were later added via Flatt et al., FMCAD 2022). It also has no built-in binding/alpha-equivalence support and restricts an e-graph to a single language enum and single analysis type.
- **Benchmarks (exact reported figures):**
  - **Deferred vs. eager rebuilding** (32 tests across `math` and `lambda` suites, 100-iter limit, 2020 MacBook Pro): **88× geometric-mean speedup** on congruence closure and **21× overall EqSat speedup** (asymptotic speedup growing with rewrite count; Spearman $r = 0.98$ between `repair` calls and congruence time).
  - **TASO equality verification** vs. Z3: Z3 `24.65s` vs. `egg` `1.56s` (**15×**), or `0.52s` batched (**47×**).
  - **Herbie (~500 floating-point benchmarks, no timeouts):** Initial Racket simplifier `5,022.0 min` (98.1% of runtime) → `+batching` `49.4 min` → `+rebuilding` `22.4 min` → `egg` backend **`1.4 min`** (4.8% of runtime, **>3,000× speedup**, eliminating timeouts).
  - **Spores (linear algebra → relational algebra):** Derived all **84** hand-written Apache SystemML rules plus novel rewrites giving **1.2×–5×** end-to-end speedups; all compilations `< 1s`.
  - **Szalinski (CAD decompilation):** **~1,000× faster** than OCaml prototype; scaled to **>2,000** real-world 3D models.
- **What ProofOven Can Adopt:**
  - **Untrusted algebraic proposer for `proofoven-rewrite`:** Use e-graph equality saturation strictly as an **untrusted proposer** to discover algebraic equivalences (e.g., $g^{a+b} = g^a \cdot g^b$, XOR cancellations) and extract proof explanations that are independently re-checked by ProofOven's Lean/V3 kernel (Principle 2).
  - **Rule-order invariance & bounded budgets:** Adopt `egg`'s phase-split iterations and explicit node/iteration/time limits, returning `INCONCLUSIVE(budget)` on limit exhaustion rather than guessing.

### 2.4 `egglog`: Unifying Datalog and Equality Saturation (`research/zhang2023_egglog.pdf`)

- **Citation:** Yihong Zhang, Yisu Remy Wang, Oliver Flatt, David Cao, Philip Zucker, Eli Rosenthal, Zachary Tatlock, and Max Willsey, *"Better Together: Unifying Datalog and Equality Saturation"*, arXiv:2304.04332v4 / PLDI 2023 (~4,200 LoC Rust).
- **Capability & Architecture:** Unifies Datalog-style relational fixpoint analyses with equality saturation in a statically typed, multi-sort logic language. Stores relations as **partial functional maps** equipped with `:merge` expressions (unifying user-defined sorts for congruence closure, or joining interpreted lattice values). Uses **Generic Join** (worst-case optimal relational e-matching) and **semi-naïve evaluation** (Theorem 4.1 proves equivalence to naïve evaluation under inflationary fixpoint semantics $F_P = R^\infty \circ T_P^\uparrow$). Supports multiple datatypes, multiple cooperating analyses (unlike `egg`'s single analysis), and multi-patterns naturally.
- **TCB & Soundness:** Fixes real soundness bugs caused by ad-hoc encodings: replaces Herbie's unsound syntactic rewrites (e.g., $x/x \to 1$ without $x \neq 0$) with composable sound interval + $\neq$ analyses, and eliminates two soundness bugs in Soufflé's `cclyzer++` custom equivalence encoding. However, `egglog` itself is still an untrusted engine (proof generation is explicitly listed as future work in §7) and allows non-terminating programs (evaluated up to a finite iteration bound $n$).
- **Benchmarks (exact reported figures, Apple M2, 16 GB RAM):**
  - **Math EqSat micro-benchmark** (100 iterations, median of 7 runs, BackOff scheduler): `egglogNI` (non-incremental) **3.34× faster** than `egg`; full incremental `egglog` **9.27× faster** than `egg` while exploring a slightly larger e-graph.
  - **Steensgaard points-to analysis** on `postgresql-9.5.2` binaries (20s timeout): Soufflé `eqrel` timed out on all but 1 benchmark; `cclyzer++` was unsound and timed out on 3; `egglog` was **4.96× faster** than the fastest sound Soufflé encoding (`patched`), **1.94× faster** than `cclyzer++`, and **1.59× faster** than `egglogNI`.
  - **Herbie sound ruleset** (289 benchmarks): `egglog` sound analyses ran **faster** than Herbie's unsound ruleset (**73.91 min** vs. **81.91 min**) while generating **0 unsound programs**, achieving better accuracy on 104 benchmarks (unsound beat sound on 135; 1 outlier overflowed `egglog`'s rational type).
- **What ProofOven Can Adopt:**
  - **Composable typed side-condition propagation:** Cryptographic rewrites require multiple interacting facts (types, bit-widths, group/field domains, invertibility / non-zero, secrecy/taint, freshness). `egglog`'s relational + lattice + congruence model is directly superior to untyped syntactic rewriting for proposing *sound* side-conditioned rewrites (Principle 5).
  - **Still untrusted until certified:** Any equality proposed by `egglog`-style saturation must emit a derivation checked by the kernel, and finite iteration cutoffs must map to `NO-PROOF` / `INCONCLUSIVE(budget)`.

### 2.5 Simplifying MBA Expressions Using E-Graphs (`research/lee2024_simplifying_mba_egraphs.pdf`)

- **Citation:** Seoksu Lee, Hyeongchang Jeon, and Eun-Sun Cho, *"Simplifying MBA Expression Using E-Graphs"*, arXiv:2404.05431v1 (April 2024).
- **Capability & Architecture:** Applies Rust `egg` to simplify linear and polynomial Mixed Boolean-Arithmetic (MBA) expressions (mixing bitwise $\vee, \wedge, \oplus, \neg$ with integer $+, -, \times$) using AST-size cost extraction and a curated set of algebraic/Boolean rewrite rules.
- **TCB & Soundness (Critical Cautionary Findings):**
  - The implementation hardcodes a 16-bit preprocessing hack: converting bitwise negation `~` to `& 0xffff` (§3) — illustrating **type/width erasure** that is unsound for arbitrary bit-widths!
  - The authors explicitly observe (§3) that adding too many uncurated rules caused the simplifier to *"simplify to one value with a completely different semantic from the previous one"* — i.e., **unsound rewrite rules silently corrupt equivalence**.
- **Benchmarks (Table 1, exact reported figures):**
  - **Tigress** (323 exprs): `267` succeeded, `56` failed (**82.66%**), 69% simplification ratio, `3.98s` (vs. GAMBA `126s`).
  - **Qsynth Custom EA** (501 exprs): `493` succeeded, `8` failed (**98.40%**), 65.67% ratio, `72.79s` (vs. GAMBA `576s`, same 8 failures).
  - **MBA Solver Linear** (1,008 exprs): `818` succeeded (**81.15%**), `41.13s`.
  - **MBA Solver Non-poly** (1,003 exprs): `949` succeeded (**94.61%**), `239.04s`.
  - **MBA Solver Poly** (1,008 exprs): `587` succeeded, `421` failed (**58.23%**), `27.15s`.
  - Average `< 0.1s` per expression; SSPAM exceeded 5 minutes on single long expressions.
- **What ProofOven Can Adopt:**
  - **Concrete warning for `proofoven-rewrite`:** Never adopt unverified bitvector/MBA rewrite rules or width-erasing normalizations (`Bits(n)` → fixed width). Every bitvector/arithmetic rewrite rule in ProofOven MUST be width-parametric and backed by a Lean soundness lemma (Principle 5).
  - **Benchmark dataset awareness:** MBA expression suites (Tigress/Qsynth/MBA-Solver) are useful stress tests for algebraic equivalence proposers if paired with an independent SMT/Lean equivalence check.

### 2.6 Formal Verification of Zero-Knowledge Circuits in ACL2 (`research/coglio2023_formal_verification_zk_circuits.pdf`)

- **Citation:** Alessandro Coglio, Eric McCarthy, and Eric W. Smith (Kestrel Institute / Aleo Systems), *"Formal Verification of Zero-Knowledge Circuits"*, 18th ACL2 Workshop (ACL2-2023), EPTCS 393, pp. 94–112, `doi:10.4204/EPTCS.393.9` (CC-BY license).
- **Capability & Architecture:** Establishes a rigorous relational framework for ZK arithmetic circuits over prime fields $\mathbb{F}_p$:
  - Defines external gadget semantics $R_e = \{\vec{\phi} \mid \exists \vec{\phi}'.\, R(\vec{\phi}, \vec{\phi}')\}$ (existentially quantifying internal witness variables) and splits correctness $R_e = S$ into **soundness** ($R_e \subseteq S$, preventing under-constrained forged witnesses) and **completeness** ($S \subseteq R_e$, preventing over-constrained DoS/vacuity, requiring explicit witnesses for internal variables).
  - Progresses across three verification architectures in ACL2: (1) direct R1CS lifting in ACL2, (2) **Axe** DAG-based rewriter/substitutor for large flat circuits, and (3) **compositional verification** via a **detached proof-generating extension** and a new hierarchical formalism **PFCS (Prime Field Constraint Systems)** that keeps internal variables existentially scoped inside named relations.
- **TCB & Soundness:** ACL2 theorem prover kernel + prime-field library + formal specifications. Explicitly identifies **extraction as a TCB risk** (§5.2): instrumenting Rust/Circom libraries to dump R1CS JSON/s-expressions is initially trusted; the target architecture eliminates this by validating extracted flat constraints syntactically against proof-generating ACL2/PFCS constructions ("detached proof-generating extension"). Explicitly notes a key soundness pitfall (§3): **soundness alone is vacuous** — a gadget with zero solutions is trivially sound ($R_e = \emptyset \subseteq S$); completeness proofs prevent vacuity.
- **Benchmarks & Real Bugs Found (exact reported figures):**
  - Verified gadgets from **Ethereum Semaphore** (Circom: EC ops, multiplexers, MiMC), **Zcash Jubjub** (Rust: EC ops, BLAKE2s parts), and **Aleo `snarkVM`** (Rust: boolean, field, integer gadgets, and BLAKE2s).
  - Flat whole-gadget verification of `snarkVM` BLAKE2s in Axe took **several person-days** to develop and **several machine-hours** to run; compositional R1CS/PFCS verified parameterized families for generic prime $p$ and generic bit-width $n$ once and for all.
  - **2 real bugs discovered in `snarkVM`:** (i) field-to-bits gadget omitted the `< p` range check (allowing $0 \in \mathbb{F}_p$ to decompose as either all-zeros or the binary representation of $p$), and (ii) square-root gadget failed to constrain the sign/canonical root (allowing both $+r$ and $-r$).
- **What ProofOven Can Adopt:**
  - **Vacuity discipline:** Soundness without completeness/reachability is vacuous — directly reinforcing ProofOven's O12 mandatory reachability/executability sanity lemmas and `MODEL-ILLFORMED` verdict.
  - **Preserve compositional structure:** Flattening protocols/games/circuits before verification causes exponential proof blow-up; ProofOven should verify modular game hops / protocol components compositionally and validate flattening via equivalence proofs.
  - **Detached proof-generating validation:** Matches ProofOven Principle 4 (no self-certifying evidence) — check generated artifacts against the trusted source digest/AST independently.

### 2.7 AC4: Algebraic Computation Checker for ZK Circuit Constraints (`research/yang2024_ac4_zk_circuit_constraints.pdf`)

- **Citation:** Qizhe Yang, Boxuan Liang, Hao Chen, and Guoqiang Li, *"AC4: Algebraic Computation Checker for Circuit Constraints in Zero-Knowledge Proofs"*, arXiv:2403.15676v5 (Dec 2025).
- **Capability & Architecture:** Automated algebraic checker (`AC4`, implemented using SymPy) for Circom (R1CS) and Halo2 (PLONKish degree-$\le 2$ polynomial constraints over $\mathbb{F}_p$) detecting under-constrained and over-constrained bugs. Classifies circuits by constraint degree into:
  1. **Precisely linear** (71.6% of Circomlib) → exact Gauss-Jordan elimination ($O(n^3)$) checking output uniqueness.
  2. **K-coefficient linear** (6.2%) → undetermined-coefficient heuristic to find rank-dropping special inputs + Gauss-Jordan.
  3. **Higher-order / quadratic** (22.2%) → undetermined-coefficient heuristic + specialized binary-variable solver + Gröbner basis (**F5 algorithm**, worst-case $O(2^n)$–$O(2^{2^n})$).
- **Refined 6-Valued Verdict Classification (Key Design Innovation):**
  - **Precise / Definite (`PS`):** `precisely underconstrained`, `precisely exact-constrained`, `precisely overconstrained` (directly match ground truth).
  - **Relaxed / Partial (`AS`, assuming input-expression coefficients are non-zero):** `algebraically exact-constrained` (rules out over-constrained, but may still be under-constrained on special rank-dropping inputs) and `algebraically overconstrained` (rules out under-constrained, but may be exact-constrained).
  - **`unknown`:** emitted on OOM / timeout / unsolvable complexity.
- **TCB & Soundness:** Trusts SymPy's computer-algebra routines, R1CS/Halo2 parsers, and F5 Gröbner basis implementation; **does not emit independently checkable proof certificates**. Crucially, `AS` verdicts are explicitly **sound only as one-sided exclusions**, not full safety proofs (`algebraically exact-constrained` can still harbor under-constrained edge-case attacks!).
- **Benchmarks (exact reported figures, Intel i5-12500H, 16 GB RAM):**
  - **Circomlib dataset:** **176 circuits** (`66` utils + `110` core; `175` in Table 4 after 1 OOM on `Sha256compression` with >200k constraints / ~20k unknowns). Size split: 112 small (<100 constraints), 32 medium ([100, 1000)), 32 large ($\ge 1000$).
  - **AC4 vs. Picus vs. CIVER on Circomlib:**
    - **AC4:** `84%` overall PS in Table 3 (`89%` in Table 4 across 175 non-OOM circuits), `97%`–`99%` PS+AS; avg PS time `1.08s`–`2.05s` (two small quadratic outliers `BitSub@binsub` `128.26s` and `BitSum@binsum` `185.88s`; excluding them drops small avg to `0.04s` PS / `0.42s`).
    - **Picus (cvc5-ff + UCP):** `69.36%` solved rate, avg `365.52s` (`3,256.48s` avg on large circuits).
    - **CIVER:** `58.13%` solved rate, avg `1.19s` (fast average due to strict timeouts skipping hard circuits).
  - **Halo2 dataset:** **29 circuits** (10 small, 11 medium, 8 large — Poseidon, EVM ops, big-int arithmetic) evaluated against `halo2-analyzer` (cvc5-ff), showing higher solved rate and lower checking time.
- **What ProofOven Can Adopt:**
  - **Strict separation of definite vs. relaxed verdicts:** AC4's distinction between `precisely` (`PS`) and `algebraically` (`AS`) directly validates ProofOven §1's contract: any heuristic or non-zero-assumption relaxation must map to `UNKNOWN` (with a structured partial reason), NEVER to `PROVED`.
  - **Domain-specialized algebraic fast paths before general SMT:** Checking linear systems via exact linear algebra before invoking general SMT/Gröbner bases yields orders-of-magnitude speedups (applicable to ProofOven's linear/affine cryptanalysis detectors in W4, provided every candidate attack is replayed independently).
  - **Honest timeout/OOM reporting:** Always report both solved rate AND timeout/OOM counts (like Table 3/4 vs. CIVER's timeout-skewed average runtime).

---

## 3. Cross-Paper Summary Matrix for `models/benchmark_comparison.md`

| Tool / Paper | Primary Domain | Trusted Base | Primary Benchmark Suite & Headline Metric | Key Adoption for ProofOven |
| --- | --- | --- | --- | --- |
| **hax (Cryspen)** | Rust → F\*/ProVerif/Rocq/EasyCrypt/Lean | `rustc` THIR/MIR exporter + engine phases + `core` models + backend provers + `rustc`/LLVM | `libcrux` ML-KEM / ML-DSA, Bertie TLS 1.3, OpenMLS | Typed multi-phase translators; fail-closed on unsupported Rust/Oven; ban silent `exclude`/`opaque` → `PROVED`; differential testing against verification facades |
| **HACL\* Modularity (`ho2021`)** | Verified C crypto via F\*/Low\* | F\* kernel + Z3 + extraction + KaRaMeL + C compiler (Meta-F\* tactic is untrusted) | 105k F\* LoC → 72k C LoC; 14 streaming APIs (proof:code 1.11 → 0.51; 6 in CPython 3.12); Table 1 overhead +17%–+132% | Untrusted metaprogramming re-checked by kernel; watch SMT sensitivity to VC reshaping |
| **Fiat-Crypto (`erbsen2019`)** | Verified finite-field C arithmetic | Coq kernel + pretty-printer + C compiler (no SMT/CAS) | X25519 (152k cycles), P-256 (1,143 cycles), 80 primes (1.25×–10× vs. GMP); 26-bug survey | Minimal TCB; proof-discharged rewrite side conditions (`equivalently`); Appendix A bug corpus |
| **`egg` (`willsey2020`)** | Equality saturation (Rust) | Untrusted unless proof-producing; rules + analysis laws | 32 tests (88× congruence / 21× EqSat); TASO (15×–47× vs. Z3); Herbie (>3,000×); Szalinski (~1,000×) | Phase-split rebuilding & bounded budgets for untrusted algebraic equivalence proposer (`proofoven-rewrite`) |
| **`egglog` (`zhang2023`)** | Datalog + EqSat (Rust) | Untrusted (proof gen future work); statically typed rules | Math (3.34×–9.27× vs. `egg`); PostgreSQL points-to (4.96× vs. sound Soufflé); Herbie (289 benches: 73.9m sound vs. 81.9m unsound) | Composable typed analyses (types/domains/taint) + rewriting for sound side-condition propagation |
| **MBA E-Graphs (`lee2024`)** | Bitvector/MBA simplification | Untrusted `egg` + rule set (width-erasing `0xffff` bug noted!) | 5 datasets (3,843 exprs): 58.23%–98.40% success, <0.1s/expr vs. GAMBA 126–576s | Cautionary example: never erase bit-widths or accept unverified rewrite rules (Principle 5) |
| **ACL2/PFCS ZK (`coglio2023`)** | ZK circuit verification (R1CS/PFCS) | ACL2 kernel + specs (extraction removed from TCB via detached validation) | Semaphore, Zcash Jubjub, Aleo `snarkVM` (2 real bugs found; BLAKE2s Axe hours vs. compositional generic-$p,n$) | Soundness+completeness duality (vacuity prevention); compositional proofs; detached validation |
| **AC4 (`yang2024`)** | Automated ZK constraint checking | SymPy CAS + F5 Gröbner + parsers (no proof certificates) | 176 Circomlib (84–89% PS, 97–99% PS+AS, ~1–2s vs. Picus 69.4% / 365s) + 29 Halo2 | Explicit definite (`PS`) vs. relaxed (`AS`) vs. `unknown` verdict separation; never promote partial checks to `PROVED` |
