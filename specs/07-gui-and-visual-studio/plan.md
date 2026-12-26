# Module 07 — ProofOven Visual Studio & GUI Workbench

**Status:** Draft Specification  
**Target Path:** `specs/07-gui-and-visual-studio/plan.md`  
**Related Modules:** Language & IR (`01`), Stdlib & Assumptions (`02`), Execution, Tracing & LaTeX (`03`), Security Prover & Complexity (`04`), Cryptanalysis Engine (`05`), Rust Runtime & `oven` CLI (`06`)

---

## 1. Executive Summary & Design Goals

ProofOven's Visual Studio / GUI Workbench lowers the barrier to authoring, debugging, analyzing, and publishing cryptographic constructions and proofs without sacrificing formal rigor, reproducibility, or power-user ergonomics.

**Core Principles:**
1. **Zero Lock-In (`.oven` Is the Single Source of Truth):** Every visual node, wire, protocol lane, and parameter knob maps deterministically to valid `.oven` source code via a bidirectional CST (concrete syntax tree) sync layer. Comments, formatting, and hand-edited constructs are preserved.
2. **Shared Rust Core Everywhere:** GUI, `oven` CLI, batch CI runner, and IDE LSP extension all link against the same Module 06 canonical Rust crates (`proofoven-syntax`, `proofoven-ir`, `proofoven-eval`, `proofoven-rewrite`, `proofoven-prover`, `proofoven-cryptanalysis`, `proofoven-lean-bridge`, `proofoven-latex`, `proofoven-gui-core`). Zero divergent semantics between visual and headless workflows.
3. **Inspectable Down to the Bit:** Cryptographers can scrub time `t = 0 .. T`, step *into* nested subcomponents (round → S-box → Boolean gates / field ops), and inspect each party's exact view (inputs, random coins, nonces, RO tables, corruption model).
4. **Non-Blocking Streaming Architecture:** Heavy solver runs (LLL/BKZ, MILP/SAT, parameter sweeps) and multi-million-event execution traces stream incrementally over binary IPC with backpressure, cancellation tokens, and virtualized rendering.

---

## 2. Recommended Architecture & Tech Stack

### 2.1 Option Comparison

| Criterion | **Tauri 2 (Rust + React/TS/Vite + React Flow / Canvas)** | **Pure Rust (`egui` / `iced`)** | **VS Code Extension (Webview + LSP)** |
| :--- | :--- | :--- | :--- |
| **Native binary size & startup** | ~10–18 MB; fast cold start (system WebView) | ~8–15 MB; instant cold start | Requires VS Code (~350 MB host) |
| **Rich graph & protocol canvas** | Excellent (React Flow for node graphs + HTML5 Canvas/WebGL for heatmaps & plots) | Good for simple widgets; heavy custom layout work for nested DAGs, splines, & Bezier routing | Good inside Webview, but constrained by VS Code panel chrome & CSP |
| **Code editor experience** | Monaco or CodeMirror 6 (full LSP diagnostics, inline badges) | Basic unless building a full text editor from scratch | Best-in-class native editor (already there) |
| **Math & LaTeX live preview** | Instant KaTeX + SVG/PDF TikZ preview via local tectonic/pdflatex | No native rich HTML/CSS/KaTeX rendering; requires embedding rasterizers | Good inside Webview preview |
| **Access to Rust core & parallelism** | Direct in-process Rust commands + async Tokio threads + binary IPC channels | Direct in-process Rust | Separate subprocess/WASM via stdio/JSON-RPC |
| **Accessibility, theming, & polish** | Full OS + web accessibility, crisp typography, dockable splits | Limited accessibility, custom styling burden | Inherits VS Code theme & a11y |
| **Standalone app UX** | Dedicated multi-window desktop studio (macOS, Linux, Windows) | Dedicated desktop app | Tied to developer IDE workflow |
| **Maintenance & contributor velocity** | High (clear Rust backend / TS frontend split) | Moderate-low (UI layout verbosity in Rust) | High for editor features, awkward for full workbench |

### 2.2 Justification & Hybrid Recommendation

**Recommended Choice: Tauri 2 Desktop Studio (primary) + Optional VS Code LSP Extension (companion).**

- **Tauri 2** delivers native desktop performance, small binaries, direct access to multi-threaded Rust solvers and SIMD/Arrow buffers without serialization penalties of Electron+Node subprocesses, and first-class UI libraries for node graphs (`@xyflow/react` / React Flow), code editing (`CodeMirror 6` or `Monaco`), high-density plots (`uPlot` / `Canvas2D` / `WebGL`), and live math (`KaTeX`).
- **Shared Core Crates** ensure that adding an **optional VS Code Extension** later is thin glue: it speaks standard LSP to `proofoven-lsp` (a slim wrapper over the same Rust crates) and can optionally launch/focus the Tauri Studio on the active `.oven` file or open a read-only proof-tree preview. Terminal, Vim/Neovim, and VS Code users never feel forced into the GUI; visual users get a full-featured cryptographic workbench.

### 2.3 High-Level Architecture Diagram

```mermaid
flowchart TB
    subgraph UI["Frontend (React 19 + TypeScript + Vite)"]
        direction LR
        LIB["A. Library Browser"]
        COMP["B. Two-Way Composer\n(React Flow + CodeMirror 6)"]
        TRACE["C. Trace & Party\nView Inspector"]
        PROOF["D. Proof DAG &\nComplexity Plotter"]
        LAB["E. Cryptanalysis Lab\n& LaTeX Preview"]
    end

    subgraph IPC["Tauri 2 IPC Bridge"]
        CMD["Typed Commands\n(invoke / JSON-RPC)"]
        CHAN["Binary Streaming Channels\n(Arrow IPC / Framed MsgPack)"]
        CANCEL["CancellationToken Registry"]
    end

    subgraph CORE["Shared Rust Core Workspace (Module 06 Canonical Crates)"]
        direction TB
        SYN["proofoven-syntax\n(Lossless CST, Formatter, LSP)"]
        IR["proofoven-ir\n(3-Layer Typed IR + Salsa DB)"]
        EVAL["proofoven-eval\n(Deterministic Step Tracer, Views & Sweeps)"]
        PRV["proofoven-prover + proofoven-rewrite\n(Game-Hop DAG, Complexity & egg)"]
        LEAN["proofoven-lean-bridge\n(Lean 4 Kernel & VCVio Bridge)"]
        SOLV["proofoven-cryptanalysis\n(CRT, Coppersmith, LLL/BKZ, MILP/SAT)"]
        TEX["proofoven-latex\n(cryptocode / TikZ Generator)"]
    end

    UI <--> CMD
    UI <--> CHAN
    UI --> CANCEL
    CMD --> CORE
    CHAN --> CORE
    CANCEL --> EVAL & SOLV & PRV & LEAN

    VSC["Optional VS Code Extension"] -.->|"LSP (stdio)"| SYN
    CLI["oven CLI / CI (proofoven-cli)"] -.-> CORE
```

---

## 3. Core Workspaces & Views

The Studio uses a **dockable multi-pane workbench layout** (splitters, tab groups, pop-out secondary windows for dual-monitor proof inspection) with five primary workspaces sharing a unified **Selection & Sync Bus** (selecting a component in the composer highlights it in the `.oven` editor, trace inspector, proof diff, and LaTeX preview simultaneously).

### A. Primitive, Protocol & Assumption Library Browser

A searchable, faceted catalog backed by ProofOven's typed primitive/assumption registry (`.ovenlib` manifests + workspace-local definitions).

- **Categories:**
  - **Symmetric:** Block ciphers (SPN, Feistel, ARX), S-boxes (AES, Present, Ascon, Keccak-f), permutations, stream ciphers, MACs, AEADs.
  - **Public-Key:** RSA, DH/ECDH, ElGamal, Paillier, Pedersen, BLS/pairings.
  - **Post-Quantum (PQC):** LWE/MLWE/RLWE, NTRU, SIS/MSIS, code-based (McEliece/HQC), hash-based (SPHINCS+/XMSS), isogenies.
  - **Quantum Primitives & Models:** QROM, unitary oracles, BB84/QKD, quantum commitments, superposition queries.
  - **ZKP / SNARK / STARK:** Sigma protocols, Bulletproofs, Groth16, PLONK, FRI/STARK, sumcheck, lookup arguments.
  - **MPC / PSI / FHE / PPML:** Garbled circuits, GMW/BGW/SPDZ, OT/OLE, OPRF/PSI, BFV/BGV/CKKS/TFHE, secure aggregation.
  - **Time-Lock & VDF:** RSW time-lock puzzles, Wesolowski/Pietrzak VDFs, sequential squaring.
  - **Obfuscation & Functional Encryption:** iO, FE, puncturable PRFs, witness encryption.
  - **Hardness Assumptions:** DDH, CDH, DL, RSA/Strong-RSA, Factoring, LWE, SIS, Decisional/Computational Bilinear DH, PRF/PRP security, Collision Resistance, Indifferentiability, Knowledge-of-Exponent, Generic Group / Algebraic Group Model (GGM/AGM).
- **Item Card & Live Inspector:**
  - Renders canonical LaTeX notation, formal security game snippet, required/optional assumptions, and known attacks/caveats.
  - **Live Parameter Knobs:** Interactive sliders/inputs (e.g., modulus bit-length `n`, LWE dimension `d`, error `σ`, query bound `q`, rounds `r`) that immediately show derived metrics (estimated classical/quantum bit-security, state size, proof size, communication rounds).
  - **Drag-and-Drop Insertion:** Dragging a catalog item onto the Composer canvas instantiates a wired node *and* emits the matching `import` + declaration block in `.oven`. Dragging into the `.oven` editor inserts at the cursor with placeholder holes highlighted.

### B. Two-Way Visual Composer ("Circuit & Protocol Builder")

A dual-mode canvas synchronized strictly with the `.oven` text editor.

- **Two Sub-Modes (seamlessly switchable or overlaid):**
  1. **Circuit / Component Graph Mode (React Flow):** Directed dataflow graph for wiring subcomponents—S-boxes, ARX add/rotate/XOR blocks, round functions, hash/RO calls, commitment/opening boxes, ZKP provers/verifiers, and multiplexers. Supports hierarchical **compound nodes** (double-click to drill into a subcircuit with breadcrumb navigation).
  2. **Multi-Party Protocol Swimlane Mode:** Horizontal/vertical party lanes (e.g., `Prover`, `Verifier`, `Sender`, `Receiver`, `F_ideal`, `Adv`, `RO`) with ordered message arrows, local computation boxes, random-coin sampling badges, and round boundaries.
- **Strict Two-Way Sync Architecture (CST-Preserving):**
  - **Text → Graph:** Keystrokes pass through incremental parsing in `proofoven-syntax` (lossless CST preserving trivia/comments/spans) → typed HIR → diffed graph patch (`add/update/remove` nodes & edges). Manual node positions are stored separately in a `.oven.layout.json` sidecar (never polluting the canonical `.oven` proof file unless explicitly exported).
  - **Graph → Text:** Canvas mutations (wire connect, knob tweak, add message arrow, rename party) dispatch typed **AST Edit Intents** (never raw string concatenation) to `proofoven-syntax`, which applies a minimal span-scoped text edit. Formatting, comments, and unrelated declarations remain untouched.
  - **Conflict & Partial-Parse Handling:** When `.oven` contains syntax errors during typing, the canvas enters a soft *stale-sync* state (dimmed badge + inline error marker) without wiping the user's node layout or discarding edits. Unrepresentable advanced DSL constructs render as **opaque source-backed nodes** that remain editable in text.

### C. Interactive Time-Step Execution & Subcomponent Trace Inspector

Turns abstract protocol executions and cipher rounds into an interactive debugger.

- **Timeline Scrubber & Step Controls:**
  - Global scrub slider `t = 0 .. T` with round/phase markers, breakpoints (e.g., break on RO collision, abort, S-box active transition, or predicate failure), play/pause speed control, and diff highlighting between `t-1` and `t`.
  - **Hierarchical Stepping:** `Step Over` advances one top-level step/round; `Step Into` expands nested subcomponents (e.g., `AES-128 Round 3` → `SubBytes` → `S-box[4]` → input byte `0x53` → affine/inverse steps → output byte `0xED`, with bit-level XOR diff and Hamming weight); `Step Out` collapses back up.
  - Breadcrumb stack mirrors the execution call frame so users always know which abstraction layer they are viewing.
- **Side-by-Side Per-Party View Panels:**
  - Synchronized multi-column panel (one column per party, pinnable/reorderable) updating live at the current timestamp `t`.
  - Each party panel displays:
    - **Corruption Badge:** `Honest` (green), `Semi-Honest` (amber), `Malicious` (red), `Aborting` (crimson), with optional toggle to inspect ideal vs. real corruption model.
    - **Inputs & Outputs:** Typed values in hex, binary, decimal, field element, or algebraic polynomial notation (user-toggleable).
    - **Transcript (Messages Sent / Received):** Highlighted with sequence numbers and sender/receiver tags.
    - **Nonces & Random Coins:** Sampled tape values, with reuse/collision warnings highlighted immediately.
    - **RO / Oracle Query Table:** Query input, response, programming flag (if programmed by a simulator/reduction), and query count vs. budget `q`.
    - **Internal State:** Registers, shares, secret keys, accumulators, and changed-byte heatmap relative to `t - 1`.

### D. Security Proof Tree, Game-Hop Diff & Complexity Dashboard

Combines formal game-hopping verification with quantitative concrete security analysis.

- **Interactive Game-Hop & Scenario DAG:**
  - Renders scenarios and hybrid transitions (`Real → H₀ → H₁ → ... → H_k → Ideal`, plus branching reductions and multi-assumption forks).
  - **Edge Status Encoding:**
    - **Green (Solid):** Mechanized proof verified (rewriter + Lean certificate checked, zero sorry/axioms beyond declared model).
    - **Amber (Warning):** Proof structurally valid, but **adequacy warning** present (e.g., missing query bound, unstated asymptotic-to-concrete loss, tight vs. loose factor mismatch, or classical proof under QROM target).
    - **Red (Dashed):** Unverified, failing Lean check, missing justification, or invalid syntactic hop.
  - **Edge Click Diff Inspector:** Clicking any hop edge opens a side-by-side structural diff of the game pseudocode / `.oven` source, highlighting added/removed/replaced lines, the exact **rewrite rule** invoked, the **assumption** consumed, the **distinguishing advantage bound** (`Adv(A) ≤ ε_hop`), and direct links to the generated **Lean 4 certificate** line.
- **Live Bit-Security & Complexity Curve Plotter:**
  - Plots **classical** and **quantum** (e.g., Grover / BHT / Kuperberg / Q-BKZ) break complexities in log₂ bits (`λ`) vs. sweepable parameters (`n`, `q`, `Γ`, `δ`, `σ`, rounds `r`).
  - **Bottleneck Highlighting:** Automatically marks the lowest-security curve as the active **bottleneck assumption** at the selected parameter point, renders horizontal target-security threshold lines (e.g., 128-bit, 192-bit, 256-bit), and lets users drag a vertical parameter crosshair to inspect exact breakdowns across every reduction term (`q² / 2^n`, `ε_LWE`, etc.).
  - Supports multi-scenario comparison overlays (e.g., comparing `Honest-Majority` vs. `Dishonest-Majority`, or `ROM` vs. `QROM`).

### E. Cryptanalysis Lab & Live LaTeX Exporter

Bridges constructive design, empirical/automated cryptanalysis, and publication-ready output.

- **One-Click Cryptanalysis Runners:**
  - Built-in runner panels (with parameter forms, preset profiles, live solver logs, and abort buttons) for:
    - **CRT (Chinese Remainder Theorem):** Small-exponent / broadcast attack solver with visual congruence table.
    - **Coppersmith:** Univariate/multivariate small-roots finder (bounds visualizer showing root size vs. modulus `N^(1/d)`).
    - **LLL / BKZ Lattice Reduction:** Live basis-norm & Hermite factor progress chart, shortest vector inspector, and parameter feasibility check.
    - **MILP / SAT Differential & Linear Trail Finder:** Searches optimal characteristics across rounds and renders an interactive **Active S-Box Heatmap** (rounds × byte/nibble positions, color-coded by transition probability `2^-p` or linear bias, clickable to jump directly into the corresponding subcomponent in the Trace Inspector).
- **Live Side-by-Side LaTeX Exporter:**
  - Live-updating split view showing generated LaTeX source alongside rendered preview (instant **KaTeX** for inline games/reductions/equations, plus debounced background **TikZ / `cryptocode`** compilation to SVG/PDF).
  - Export targets: `cryptocode` protocol/game boxes, TikZ circuit & swimlane diagrams, proof-tree DAG figures, parameter/security summary tables, and standalone appendix bundles.
  - One-click **Copy Snippet**, **Export `.tex`**, **Export SVG/PDF**, and toggleable style presets (IACR ePrint, IEEE S&P, ACM CCS, LNCS).

---

## 4. IPC / Streaming Protocol & Performance

### 4.1 Design Targets

- **UI Frame Budget:** Maintain 60 fps scrolling and canvas pan/zoom even during active solver sweeps or 10M-event traces.
- **Cold-to-Interactive:** < 1.5 s to open a typical multi-file `.oven` project and render cached AST/proof status.
- **Memory Discipline:** Frontend holds only the active visible window of traces/rows; full trace archives remain memory-mapped (`mmap`) or indexed on disk in the Rust backend.

### 4.2 Dual-Channel Tauri 2 IPC

| Channel Type | Mechanism | Used For | Payload Format |
| :--- | :--- | :--- | :--- |
| **Control / RPC** | `tauri::command` (`invoke`) | AST edits, file ops, workspace queries, starting/stopping jobs, layout save | Typed JSON (generated via `ts-rs` / `specta` from Rust structs) |
| **High-Volume Streams** | `tauri::ipc::Channel<Vec<u8>>` | Trace frames, solver progress ticks, MILP/SAT trail candidates, parameter sweep curves | Binary frames: **Apache Arrow IPC** for tabular sweeps & trace pages; length-prefixed **MessagePack** for incremental events |
| **Cancellation & Backpressure** | `JobId` + `tokio_util::sync::CancellationToken` | Canceling long LLL/BKZ/MILP/SAT solves, abandoning stale parameter sweeps on slider drag | Explicit `cancel_job(job_id)` RPC + per-channel sequence IDs & credit-based pull window |

```rust
// Illustrative Rust IPC contract (proofoven-studio/src/ipc.rs)
pub struct JobHandle {
    pub job_id: Uuid,
    pub kind: JobKind, // Trace | Cryptanalysis(SolverKind) | Sweep | LatexCompile
}

pub enum StreamFrameHeader {
    Progress { job_id: Uuid, pct: f32, stage: String, eta_ms: Option<u64> },
    ArrowBatch { job_id: Uuid, schema_id: u32, row_offset: u64, row_count: u32 },
    TrailUpdate { job_id: Uuid, round_count: u32, active_sboxes: u32, log2_prob: f64 },
    Completed { job_id: Uuid, elapsed_ms: u64 },
    Cancelled { job_id: Uuid },
    Error { job_id: Uuid, code: String, message: String },
}
```

### 4.3 Streaming Strategies per Workload

1. **Huge Execution Traces (10⁵–10⁷+ steps):**
   - Rust `proofoven-eval` (`trace` module) executes deterministically and writes compressed columnar trace chunks (with periodic state checkpoints every `K` steps, e.g., `K = 1024`) to a scratch store (`mmap`-backed).
   - The frontend **never** loads the entire trace. Scrubbing the timeline requests `get_trace_window(run_id, start_t, end_t, depth)`; Rust replays from the nearest checkpoint if needed and returns an Arrow batch strictly covering the viewport window.
   - Trace timeline, RO query tables, and transcript logs use **virtualized windowing** (e.g., `@tanstack/react-virtual`).
2. **Live Solver Progress (LLL/BKZ, Coppersmith, MILP/SAT):**
   - Solvers run on dedicated Rayon/Tokio blocking pools so the UI and Tauri event loop stay responsive.
   - Progress updates are **coalesced/throttled** to at most **15–30 Hz** on the backend before sending over IPC, preventing message-queue floods when a SAT solver evaluates millions of nodes/sec.
   - Intermediate best solutions (e.g., better differential trail found) stream immediately so the heatmap updates live.
3. **Interactive Parameter Sweeps & Plots:**
   - Dragging a parameter knob cancels any superseded in-flight sweep token immediately (`supersede_key = "complexity_sweep"`), debounces 16–50 ms, and streams sampled curves in Arrow Float64 columns directly into `uPlot`/Canvas typed arrays (`Float64Array`) with zero JSON parse overhead.
4. **LaTeX Compilation:**
   - KaTeX renders inline expressions synchronously on the frontend (< 5 ms).
   - Full TikZ/`cryptocode` preview compilation runs in a single debounced background worker (300 ms idle delay, cancellation token on new edits) and caches rendered SVGs keyed by content hash.

---

## 5. Implementation Roadmap & Milestones

| Phase | Deliverable | Key Acceptance Criteria |
| :--- | :--- | :--- |
| **M1: Shell & Two-Way Core** | Tauri 2 skeleton, `ts-rs` IPC bindings, CodeMirror 6 `.oven` editor, Library Browser, minimal React Flow sync | Editing text updates graph; dragging/connecting updates `.oven` while preserving comments; sidecar layout saved separately |
| **M2: Trace & Party Views** | `proofoven-eval` (`trace`) checkpointed trace writer, Arrow windowing, timeline scrubber, Step Into/Over/Out, Per-Party View Panels | Smooth 60 fps scrubbing over a 100k-step trace; expand Round 3 → S-box 4 bits; RO table & coin reuse alerts visible |
| **M3: Proof DAG & Complexity** | Interactive Game-Hop DAG, hop edge diff viewer, Lean status badges, Canvas/uPlot bit-security & bottleneck plotter | Clicking any hop shows exact rewrite diff & Lean line; dragging `n`/`q` knobs updates classical/quantum curves live |
| **M4: Cryptanalysis Lab & LaTeX** | Runners for CRT, Coppersmith, LLL/BKZ, MILP/SAT trail finder + active S-box heatmap, `cryptocode`/TikZ preview & export | Cancelable live solver progress; clickable heatmap jumps to Trace Inspector; clean IACR/IEEE `.tex`/SVG export |
| **M5: Companion VS Code Extension** | Thin LSP client wrapping `proofoven-lsp` + "Open in ProofOven Studio" command | Shared diagnostics/autocomplete in VS Code; zero duplicated engine logic |

---

## 6. Key Risks & Mitigations

- **Two-Way Sync Drift:** Mitigated by keeping `.oven` CST as the sole authority, applying span-scoped AST edits rather than full regenerations, and supporting opaque source-backed nodes for unsupported syntax.
- **Large Graph Layout Performance:** React Flow stays fast up to ~500 visible nodes; beyond that, compound/hierarchical collapsing (defaulting closed subcircuits to single nodes) and ELK/Dagre worker-thread auto-layout prevent main-thread stalls.
- **Platform WebView Differences:** Linux WebKitGTK vs. macOS WKWebView vs. Windows WebView2 rendering quirks are handled via an automated CI visual smoke suite and feature-detecting Canvas2D/WebGL fallbacks.
- **Solver Availability / Portability:** Native Rust implementations handle CRT, lightweight LLL, and trace replay; optional external backends (e.g., `fplll`/BKZ, `CBC`/`Gurobi`/Z3/CaDiCaL, `tectonic`/TeX Live) are probed gracefully with clear install hints when absent.
