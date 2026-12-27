# ProofOven — Module 3 Architecture & Implementation Plan
## Multi-Party Execution, Simulation, Structured Tracing, and Publication-Ready LaTeX Export

**Status:** Draft Specification  
**Module Path:** `specs/03-execution-simulation-and-latex/plan.md`  
**Owner Crates (Module 06 Canonical Workspace):** `proofoven-eval` (internal modules: `exec`, `adv`, `trace`, `dap`) and `proofoven-latex`  
**Core Dependencies:** `proofoven-ir` (Module 01), Lean 4 Certifying Core & Theorem Registry (Module 04), `proofoven-cli` (`oven`) & `proofoven-gui-core` (Modules 06 & 07)

---

## Executive Summary

Module 3 turns a declarative ProofOven protocol specification into three tightly synchronized artifacts from a **single source of truth**:

1. **Executable Multi-Party Simulation (Rust Engine):** Runs arbitrary $N$-party, multi-round, reactive protocols under composable per-party corruption models, configurable network/channel semantics, and pluggable Random Oracles (ROM, programmable ROM, observable ROM, bounded QROM). Supports both bit-exact deterministic runs and massively parallel Monte Carlo / parameter sweeps via Rayon.
2. **Hierarchical View & Time-Travel Tracing:** Records complete per-party cryptographic **Views** and emits a step-indexed hierarchical execution tree down to nested subcomponents (e.g., S-boxes, key-schedule rounds, homomorphic polynomial evaluators, ZKP prover/verifier sub-steps). Exposes a time-travel debugger protocol (step-into, step-over, step-back, fork-and-inject, invariant breakpoints) and compact streaming exports (`JSONL`, Apache Arrow IPC / Parquet).
3. **Zero-Drift Publication LaTeX Compiler:** Compiles the exact same Core IR, execution scenarios, and Lean 4–verified theorem metadata into publication-ready LaTeX: `cryptocode`, `algorithm2e` / `algpseudocode`, TikZ sequence and subcomponent dataflow diagrams, and synchronized security theorem/bound tables tagged with cryptographic provenance hashes.

```mermaid
flowchart LR
    subgraph Inputs["Upstream Sources of Truth"]
        IR["ProofOven Typed Core IR<br/>(protocols, functionalities, subcomponents)"]
        Lean["Lean 4 Theorem Registry<br/>(bounds, assumptions, proof status)"]
        Scen["Scenario & Adversary Spec<br/>(corruption, network, attacks)"]
    end

    subgraph Runtime["Module 3a & 3b: Rust Engine"]
        Sched["Multi-Party & Channel<br/>Scheduler"]
        Oracles["Pluggable Oracles<br/>(ROM / pROM / oROM / QROM)"]
        Exec["Deterministic & Rayon<br/>Monte Carlo Runner"]
        Views["Per-Party View<br/>Recorder"]
        Trace["Hierarchical Trace Log<br/>(JSONL / Arrow / Parquet)"]
        DAP["Time-Travel Debugger<br/>(proofoven-dap)"]
    end

    subgraph Export["Module 3c: LaTeX Compiler"]
        DocIR["Semantic DocIR<br/>+ Macro Registry"]
        CC["cryptocode<br/>Procedures & Protocols"]
        Alg["algorithm2e /<br/>algpseudocode"]
        TikZ["TikZ Sequence &<br/>Dataflow Diagrams"]
        Tbl["Verified Theorem &<br/>Bound Tables"]
    end

    IR --> Exec
    Scen --> Sched
    Sched --> Exec
    Oracles <--> Exec
    Exec --> Views
    Exec --> Trace
    Trace <--> DAP
    Views --> DAP

    IR --> DocIR
    Lean --> DocIR
    Trace -. "optional overlay" .-> DocIR
    DocIR --> CC
    DocIR --> Alg
    DocIR --> TikZ
    DocIR --> Tbl
```

### Design Principles & Non-Goals

- **Zero Drift by Construction:** Simulation code, trace labels, and paper LaTeX originate from the same Core IR and Lean 4 theorem metadata. Manual editing of generated `.tex` blocks is detected by CI hash verification.
- **Deterministic First:** Parallel execution never changes RNG assignment or view contents for a given `(master_seed, run_id)`.
- **Explicit Adversarial Surface:** Honest party transitions, corruption wrappers, channel schedulers, and oracle simulators are strictly separated interfaces so researchers can mix and match threat models without rewriting protocol logic.
- **Non-Goals:** Module 3 is a research/verification simulator, not a constant-time production networking stack or a substitute for Lean 4 soundness proofs. Empirical Monte Carlo checks complement—and never override—formal proof obligations.

---

## 1. Multi-Party & Corruption Modeling

### 1.1 Arbitrary $N$-Party Protocols & Role Instantiation

A protocol specification defines typed **role templates** (e.g., `Client`, `Server`, `Committee[i]`, `Coordinator`) instantiated into a concrete cohort of $N$ parties (`PartyId(u32)`), supporting both fixed-size protocols ($N = 2, 3$) and parameterized cohorts ($N = n$, with index predicates such as `i in 1..n` or threshold quorums $t < n/2$).

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct PartyId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SessionId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RoundIndex(pub u32);

pub struct RoleInstance {
    pub party_id: PartyId,
    pub role_name: String,
    pub role_index: Option<u32>,         // e.g., Some(i) for P_i
    pub initial_params: ValueMap,        // public params, PKI handles, thresholds
    pub corruption: CorruptionPolicy,    // per-party corruption configuration
}

pub struct ProtocolSpec {
    pub id: ProtocolId,
    pub security_param_lambda: u32,
    pub parties: Vec<RoleInstance>,
    pub ideal_functionalities: Vec<FunctionalityRef>,
    pub rounds_spec: RoundScheduleSpec,  // Fixed(delta), Reactive, or UnboundedAsync
    pub channel_model: ChannelModel,
    pub oracle_profile: OracleProfile,
    pub core_ir_hash: [u8; 32],          // BLAKE3 of canonical TypedIR
}
```

### 1.2 Composable Per-Party Corruption Models

Each party independently carries a `CorruptionPolicy` combining a **behavior class** and a **corruption timing model**. Mixed-corruption protocols (e.g., honest dealer, semi-honest server, malicious clients, covert auditor) are first-class.

| Corruption Model | Operational Semantics in Engine | View / State Access | Abort / Deviation Rules |
| :--- | :--- | :--- | :--- |
| **`Honest`** | Runs unmodified Core IR `TransitionFn` on assigned coins and network messages. | Private to party (logged only in harness View). | Aborts only on protocol-defined verification checks. |
| **`SemiHonest`** (Honest-but-Curious) | Runs unmodified Core IR `TransitionFn`; adversary receives a read-only copy of the party's full View after each step. | Full inputs, coins, state, transcripts. | Cannot modify outgoing messages or deviate from control flow. |
| **`Malicious`** (Active) | Party transition is replaced by an adversary-controlled strategy $\mathcal{A}$ (scripted or arbitrary Rust callback). | Full control over inputs, coins, internal state, and outgoing messages. | May send arbitrary/malformed bytes, equivocate, replay, withhold, or abort selectively. |
| **`Covert { deterrence, abort_policy }`** | Adversary may choose to run honest logic *or* inject a cheat step. Cheat succeeds silently with probability $1 - \varepsilon$ or triggers an explicit `CheatingDetected { culprit }` event with probability $\varepsilon$ (configurable deterministic detector or randomized audit model). | Full View; extra `cheat_attempted: bool` flag recorded. | Configurable `BlameAndHalt` (public abort blaming culprit) or `SilentAbort`. |
| **`FailStop { crash_model }`** | Party executes honestly until triggered to halt (scheduled round, probabilistic failure rate, or adversary stop signal). | Pre-crash View preserved; optional post-crash leak policy. | Stops sending future messages; optionally drops in-flight batch (`PartialSend { sent_subset }`) or halts cleanly (`CleanBoundary`). |

#### Static vs. Adaptive Corruption

```rust
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CorruptionPolicy {
    pub behavior: CorruptionBehavior,
    pub timing: CorruptionTiming,
    pub erasures: ErasureMode,           // None vs. ForwardSecret (erased slots return Erased)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum CorruptionBehavior {
    Honest,
    SemiHonest,
    Malicious { strategy_id: StrategyId },
    Covert {
        deterrence_epsilon: f64,         // in (0, 1]
        audit_mode: CovertAuditMode,     // ExplicitCheck | RandomizedOracle
        abort_policy: CovertAbortPolicy,
    },
    FailStop {
        crash_trigger: CrashTrigger,     // AtRound(r) | Bernoulli(p) | AdversarySignal
        partial_send: bool,              // allow crashing mid-broadcast
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum CorruptionTiming {
    Static { initially_corrupted: bool },
    Adaptive {
        budget_group: Option<String>,    // e.g., "threshold_t" enforcing |C| <= t
        trigger: AdaptiveTrigger,        // Scripted | AdversaryDecided
        allow_coin_rewrite: bool,        // false for standard adaptive, true for rewinding/sanity
    },
}
```

When an **adaptive corruption** fires at step $t$ on party $P_i$:
1. The engine snapshots $P_i$'s current internal state, input, received/sent messages, and random tape (marking slots previously zeroized under `ErasureMode::ForwardSecret` as `Value::Erased`).
2. The snapshot is handed to the adversary controller, updating the global corruption set $\mathcal{C}_t = \mathcal{C}_{t-1} \cup \{i\}$ and checking any corruption-budget invariant (e.g., $|\mathcal{C}_t| \le t$).
3. Depending on the target `CorruptionBehavior`, subsequent activations of $P_i$ route through the corrupted wrapper (e.g., Semi-Honest eavesdrop or Malicious strategy).
4. An explicit `TraceEvent::PartyCorrupted` event is written to the trace log for causality analysis and LaTeX scenario annotations.

### 1.3 Multi-Round & Reactive Protocol Scheduling

ProofOven models three execution shapes through one unified reactive state machine:

- **Fixed-Round Interactive Protocols** (e.g., reactive PSI-CA over $\delta$ rounds, 2PC/3PC, threshold signing): explicit `round in 0..delta` barrier progression; supports rushing adversaries (corrupted parties receive honest parties' round-$r$ messages before producing their own round-$r$ messages) and non-rushing (simultaneous commit) modes.
- **Reactive / Multi-Session Functionalities** (e.g., UC-style reactive $\mathcal{F}$, online MPC preprocessing + evaluation): driven by an external environment $\mathcal{Z}$ issuing sequential typed commands (`Init`, `Input { party, val }`, `Eval { op }`, `Query`) while parties retain persistent internal state across activations and sessions.
- **Continuous / Asynchronous Protocols** (e.g., Signal Double Ratchet, MLS, async BFT): event-driven message queue where parties process arbitrary interleavings of sends, receives, key updates, and epoch transitions.

Each party activation is modeled as a pure, resumable transition returning effects:

```rust
pub enum PartyEffect {
    Send { to: Recipient, channel: ChannelId, payload: WireMsg },
    QueryOracle { oracle_id: OracleId, request: OracleReq, cont: ContinuationId },
    CallSubcomponent { component: ComponentId, args: Vec<Value>, cont: ContinuationId },
    EmitOutput { port: PortId, value: Value },
    RecordVerify { label: String, passed: bool, detail: Option<String> },
    Abort { reason: AbortReason, culprit: Option<PartyId> },
    Yield { next_state: StateHandle },
    Terminate,
}
```

Separating effects from execution makes it straightforward to pause at any message hop, oracle query, or nested subcomponent call—enabling deterministic replay, corruption interception, and step-by-step debugging without OS threads or async runtime nondeterminism.

### 1.4 Network & Channel Abstraction

```rust
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChannelModel {
    pub timing: TimingModel,
    pub security: ChannelSecurity,
    pub broadcast: BroadcastModel,
    pub rushing_adversary: bool,
    pub max_message_bytes: Option<usize>,
}

pub enum TimingModel {
    Synchronous { round_timeout_ticks: Option<u64> },
    PartiallySynchronous { gst_tick: u64, delta_bound: u64 },
    Asynchronous { delivery_policy: AsyncDeliveryPolicy }, // Fifo | AdversaryScheduled | RandomDelay
}

pub enum ChannelSecurity {
    Authenticated,                       // tamper-evident, sender ID unforgeable; eavesdropping allowed
    Unauthenticated,                     // Dolev-Yao: drop, delay, reorder, duplicate, inject, spoof
    Confidential,                        // adversary sees metadata/length, not plaintext
    Secure,                              // authenticated + confidential (ideal channel F_SMT)
}

pub enum BroadcastModel {
    None,
    PointToPointFanout,                  // equivocation possible by malicious sender
    IdealReliableBroadcast,              // F_BC: all honest parties agree on same msg
    EchoBroadcast,                       // simulated via explicit echo sub-protocol
}
```

Every message crossing the network carries a canonical `MsgEnvelope`:

```rust
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MsgEnvelope {
    pub msg_id: u64,
    pub session_id: SessionId,
    pub round: RoundIndex,
    pub claimed_sender: PartyId,
    pub true_sender: SenderOrigin,       // Honest(PartyId) | MaliciousInjected(PartyId) | Replayed(u64)
    pub receiver: Recipient,             // Single(PartyId) | Broadcast | Multicast(Vec<PartyId>)
    pub channel_id: ChannelId,
    pub send_tick: u64,
    pub deliver_tick: Option<u64>,
    pub wire_bytes: Vec<u8>,
    pub decoded_ast: Option<TypedValue>, // attached when schema decoding succeeds
    pub malformed: bool,
    pub metadata: MsgMetadata,           // tag, msg_type, tampered_fields, delay_reason
}
```

### 1.5 Pluggable Random Oracles & Ideal Functionalities

All oracles implement a uniform `OracleBackend` trait keyed by `(OracleId, DomainTag)` to enforce strict domain separation across sub-protocols and rounds.

```rust
pub trait OracleBackend: Send {
    fn query(&mut self, caller: CallerContext, req: OracleReq) -> OracleResp;
    fn snapshot(&self) -> OracleSnapshot;
    fn restore(&mut self, snap: &OracleSnapshot);
    fn transcript(&self) -> &[OracleTranscriptEntry];
}
```

| Backend | Key Capabilities | Primary Use Cases |
| :--- | :--- | :--- |
| **`StandardRom`** | Lazy-sampled uniform table `H(domain, x) -> y` backed by seeded CSPRNG; optional domain-separation checks and collision warnings. | Baseline simulation, Fiat–Shamir transforms, hash-to-curve/group, commitment schemes. |
| **`ProgrammableRom`** | Adds `program(domain, x, y) -> Result<(), EquivocationErr>` and pre-commitment hooks for simulators/reductions. Flags if an honest/adversarial query already fixed `x`. | Testing UC/FS extractability, zero-knowledge simulation proofs, equivocation checks. |
| **`ObservableRom`** | Streams every `(caller, domain, x, y)` query to a privileged reduction/adversary hook in real time (and tracks query counts per party against budget $q_H$). | Measuring concrete query complexity and verifying extractor/simulator visibility. |
| **`QuantumRom` (Bounded)** | Simulates quantum superposition queries $\sum_x \alpha_x \|x, y\rangle \mapsto \sum_x \alpha_x \|x, y \oplus H(x)\rangle$ over bounded finite domains (configurable $n_{\text{bits}} \le 16$ exact statevector, or Zhandry compressed-oracle sparse representation for larger inputs with small query depth $q$). | Prototyping post-quantum Fiat–Shamir, Fujisaki–Okamoto, and QROM security tests. **Limitation:** explicitly documented and enforced with memory/depth caps so exponential blowup fails fast with a diagnostic rather than hanging. |
| **Ideal Functionalities** | Pluggable built-ins: $\mathcal{F}_{\text{CRS}}$, $\mathcal{F}_{\text{OT}}$, $\mathcal{F}_{\text{ZK}}$, $\mathcal{F}_{\text{PKI}}$, $\mathcal{F}_{\text{Auth}}$, $\mathcal{F}_{\text{Com}}$. | Hybrid-model execution (`Π^{F_OT}`) and Real-vs-Ideal simulation testing. |

---

## 2. Computer-Sense Protocol Execution & View Recording (Rust Engine)

### 2.1 Crate Layout & Core Architecture

```text
crates/
├── proofoven-eval/
│   └── src/
│       ├── exec/        # Party VM, scheduler, channel models, oracles, RNG tree, Rayon runner
│       ├── adv/         # AdversaryStrategy trait, attack combinators, scenario DSL runner, monitors
│       ├── trace/       # Hierarchical event model, checkpoint/delta store, JSONL/Arrow/Parquet
│       └── dap/         # Time-travel debugger protocol (proofoven-dap)
└── proofoven-latex/     # DocIR, macro registry, cryptocode/algorithm2e/TikZ/table backends, drift checker
```

### 2.2 Deterministic & Parallel Monte Carlo Execution

#### Order-Independent Seeded RNG Tree
To guarantee bit-for-bit identical randomness regardless of thread scheduling or parallel sweep order, every random tape is derived hierarchically from a single 256-bit `master_seed`:

```text
tape_key = HKDF-Expand(master_seed, encode(run_id, session_id, party_id, round, tape_label))
coin_stream = ChaCha20Rng::from_seed(tape_key)
```

- Single deterministic run: `--seed 0xdeadbeef --run-id 0` reproduces every nonce, scalar, message byte, and trace sequence number identically across macOS/Linux/CI.
- Parallel Monte Carlo / parameter sweep (`rayon`):

```rust
pub struct SweepConfig {
    pub master_seed: [u8; 32],
    pub num_runs: u64,
    pub param_grid: ParamGrid,           // Cartesian, LatinHypercube, or Sobol sequences
    pub max_parallelism: Option<usize>,  // defaults to Rayon global pool
    pub trace_mode: TraceMode,           // Full | SummaryOnly | OnFailureOnly | Sampled(rate)
    pub stop_on_first_violation: bool,
    pub confidence_level: f64,           // e.g., 0.99 for Wilson score CI bounds
}
```

- **Streaming Aggregation:** Each Rayon worker accumulates online statistics using **Welford's algorithm** (mean/variance of runtime, rounds, bytes, group ops, RO queries) and **Wilson score confidence intervals** for Bernoulli outcomes (abort rates, covert detection rate vs. theoretical $\varepsilon$, empirical distinguishing advantage $|\Pr[\mathcal{D}(\text{View}_{\text{real}})=1] - \Pr[\mathcal{D}(\text{View}_{\text{ideal}})=1]|$).
- **Memory & Disk Safety:** Under `TraceMode::OnFailureOnly`, workers keep a compact per-run ring buffer and materialize full traces to disk *only* when an invariant or distinguisher triggers. Re-running with the logged `(master_seed, run_id, params)` reconstructs the full trace on demand.

### 2.3 Complete Per-Party View Schema

Every party $P_i$ produces a self-contained, serializable `PartyView` capturing everything required by standard cryptographic definitions ($\mathsf{View}_i^{\Pi} = (x_i, r_i, m_{i,1}, \dots, m_{i,k})$) plus operational telemetry needed for debugging and cryptanalysis:

```rust
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PartyView {
    pub run_id: u64,
    pub session_id: SessionId,
    pub party_id: PartyId,
    pub role: String,
    pub corruption_history: Vec<CorruptionEvent>,

    // Inputs & Outputs
    pub inputs: Vec<TaggedValue>,            // private inputs + auxiliary input z_i
    pub public_params: Vec<TaggedValue>,
    pub outputs: Vec<PartyOutput>,           // Value(v) | Bottom | Abort { reason, culprit }

    // Randomness & Nonces
    pub random_tapes: Vec<RandomTapeRecord>, // label, derived_key_id, consumed_bytes, draws[]
    pub nonces: Vec<NonceRecord>,            // value_hash, label, scope, reuse_detected_at

    // Communication Transcript
    pub sent_messages: Vec<MsgEnvelope>,
    pub received_messages: Vec<MsgEnvelope>,

    // Oracle & Functionality Transcript
    pub oracle_transcript: Vec<OracleTranscriptEntry>,

    // Internal Persistent State Evolution
    pub initial_state: StateSnapshot,
    pub state_deltas: Vec<StateDelta>,       // indexed by TraceSeqNo

    // Verification, Security & Abort Events
    pub verification_events: Vec<VerifyEvent>, // MAC/sig/ZK/hash/cardinality checks
    pub abort_events: Vec<AbortEvent>,

    // Resource Metrics
    pub metrics: PartyMetrics,               // bytes_sent/recv, ro_queries, field_ops, group_ops, rounds
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OracleTranscriptEntry {
    pub seq_no: u64,
    pub oracle_id: OracleId,
    pub domain_tag: String,
    pub input_digest: [u8; 32],
    pub input_value: Option<SerializedValue>,  // omitted if --redact-secrets
    pub output_value: SerializedValue,
    pub was_programmed: bool,
    pub was_cache_hit: bool,
    pub caller_site: SourceSpan,
    pub round: RoundIndex,
}
```

#### Global Run Transcript & Real-vs-Ideal View Comparator
Alongside individual `PartyView`s, the engine produces a `RunTranscript` containing:
- Total ordered message delivery log (preserving causal happens-before edges).
- Global adversary view $\mathsf{View}_{\mathcal{A}}$ (union of corrupted parties' views + intercepted network metadata + oracle queries made by $\mathcal{A}$).
- Optional **Real-vs-Ideal Distinguisher** trait (`trait Distinguisher { fn distinguish(&self, view: &JointView) -> bool; }`) to empirically estimate distinguishing advantage over $M$ paired trials and flag unexpected leakage channels before investing in a full formal proof.

### 2.4 Adversarial Strategies & Live Scenario Scripting

Adversarial behavior is expressed either in Rust (for complex adaptive/algebraic attacks) or in declarative ProofOven `scenario {}` blocks (inline in `.oven` files or standalone `.scenario.oven` files):

```rust
pub trait AdversaryStrategy: Send {
    fn on_init(&mut self, ctx: &AdvContext);
    fn schedule_delivery(&mut self, in_flight: &[MsgEnvelope], ctx: &AdvContext) -> DeliveryDecision;
    fn intercept_message(&mut self, msg: MsgEnvelope, ctx: &AdvContext) -> InterceptAction;
    fn corrupt_party_decision(&mut self, party: PartyId, ctx: &AdvContext) -> bool;
    fn corrupted_party_step(&mut self, party: PartyId, view: &PartyView, ctx: &AdvContext) -> Vec<PartyEffect>;
    fn on_oracle_query(&mut self, entry: &OracleTranscriptEntry, ctx: &AdvContext);
}
```

#### Built-In Attack Combinators & Scenario Library

| Scenario / Combinator | Behavior | Invariant Typically Tested |
| :--- | :--- | :--- |
| **`Replay { match_filter, target_round, copy_count }`** | Captures matching envelope and re-injects it in a later round or parallel session. | Freshness, session-binding, anti-replay tags. |
| **`Drop / Delay / Reorder`** | Suppresses, stalls past timeout, or permutes in-flight envelopes. | Liveness, async termination, crash-resistance. |
| **`MalformedInject { strategy }`** | Bit-flips wire bytes, substitutes non-canonical encodings, low-order group elements (small-subgroup attack), invalid ZK proofs, or truncated fields. | Strict parsing, subgroup checks, graceful abort without secret leak. |
| **`FaultNonceReuse { party, tape_label, target_rounds }`** | Forces identical nonce/randomness across two rounds or sessions (e.g., ECDSA/AEAD nonce reuse). | Key-recovery detection, nonce-uniqueness invariant monitors. |
| **`RushingSubstitute { corrupt_party, fn }`** | Delays corrupt party's reply until honest round-$r$ message arrives, then computes a malleable response. | Non-malleability, commitment binding, independence of inputs. |
| **`CrossSessionReflect`** | Forwards a message from `SessionId(1)` into `SessionId(2)` with swapped roles. | Domain separation, transcript session ID inclusion. |
| **`CovertCheatAttempt { at_round }`** | Triggers the covert cheating branch to verify detection probability matches claimed deterrence $\varepsilon$. | Empirical detection rate within Wilson CI of $\varepsilon$. |

#### Example Scenario Block (`.oven` / `.scenario.oven`)

```oven
scenario "psi_ca_replay_and_nonce_reuse" {
    protocol: PSI_CA(delta = 4, set_size = 16)
    seed: 0xC0FFEE_2026
    network: { timing: sync, security: authenticated, rushing: true }

    // Exact concrete values (`=`) and deterministically seeded random draws (`<-$`) mix freely:
    inputs {
        Server.set_Y = { 0x01:256, 0x02:256, 0x03:256 };
        Client.set_X[r in 1..=4] <-$ Uniform<Set<Elem, 16>>
            where |Client.set_X[r] ∩ Server.set_Y| == 2;
        Client.coins("nonce_r2") = 0x0000_0001:256;   // optional exact coin-tape pin
    }

    parties {
        Client: malicious(strategy: "replay_r2")
        Server: semi_honest
    }

    attack replay_r2 {
        on msg(from: Client, round: 2) as captured {
            forward captured
            inject captured into (to: Server, round: 3)
        }
    }

    monitor invariants {
        no_nonce_reuse(all_honest)
        abort_on_replay(Server, round: 3)
        cardinality_bound(|S_C ∩ S_S| == out_card when no_abort)
    }
}
```

---

## 3. Subcomponent Time-Stepped Execution & Structured Tracing

### 3.1 Hierarchical Execution Tree

Protocol execution is recorded as a strictly nested tree of step-indexed spans, allowing seamless drill-down from high-level protocol rounds all the way to individual cryptographic primitives:

```text
Run(run_id=0, seed=0xdeadbeef)                          [seq 0]
└── Session(sid=1)                                      [seq 1]
    └── Round(r=2)                                      [seq 2]
        ├── PartyActivation(party=Server, step=14)      [seq 3]
        │   ├── Subcomponent("OPRF.BlindEval")          [seq 4]
        │   │   ├── Subcomponent("HashToGroup")         [seq 5]
        │   │   │   └── OracleCall(RO, dom="H1")        [seq 6]
        │   │   └── PrimitiveOp("EC.ScalarMul")         [seq 7]
        │   ├── Subcomponent("AHE.AddCiphertext")       [seq 8]
        │   │   └── Subcomponent("PolyNTT.Mul")         [seq 9..21]
        │   ├── StateMutation(slot="srv_acc_ct")        [seq 22]
        │   └── MsgSend(msg_id=42 -> Client)            [seq 23]
        └── PartyActivation(party=Client, step=9)       [seq 24]
            ├── MsgRecv(msg_id=42)                      [seq 25]
            ├── Subcomponent("ZKP.VerifySchnorr")       [seq 26]
            │   └── VerifyEvent(passed=true)            [seq 27]
            └── InvariantCheck("no_nonce_reuse")        [seq 28]
```

Additional supported subcomponent examples include:
- **Symmetric primitives:** DES/AES SubBytes (S-box lookups with input/output byte values), ShiftRows, MixColumns, Feistel rounds, key schedule expansion rounds, ChaCha20 quarter-rounds.
- **Hash & sponge primitives (opt-in `--into-primitives` / `SHA256_trace`):** SHA-256 (padded 512-bit message blocks, message schedule `W[0..64]`, and per-round `(a..h)` compression state transitions), SHA-3 / Keccak-f[1600] sponge rounds (`theta`, `rho`, `pi`, `chi`, `iota`), and BLAKE3 compression chunks. Disabled by default so normal `roast`/`sweep`/`bench` runs keep zero-overhead fast paths.
- **Lattice / HE primitives:** NTT/INTT butterfly stages, modulus switching, relinearization, noise-budget tracking per ciphertext.
- **Zero-Knowledge primitives:** Prover commit/blind generation, Fiat–Shamir challenge derivation, response computation, verifier equation checks.

### 3.2 Trace Event Schema

```rust
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TraceEvent {
    pub seq_no: u64,                     // monotonically increasing global step index
    pub parent_seq: Option<u64>,         // forms exact execution tree
    pub depth: u16,
    pub lamport_ts: u64,                 // causal logical clock across parties
    pub run_id: u64,
    pub session_id: SessionId,
    pub round: RoundIndex,
    pub party_id: Option<PartyId>,       // None for global scheduler/oracle events
    pub call_site: SourceSpan,           // file, line, col, Core IR node ID
    pub kind: EventKind,
    pub payload: EventPayload,           // typed inputs, outputs, mutation diffs, msg_id
    pub cost: OpCostDelta,               // bytes, field_ops, group_ops, ro_queries
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EventKind {
    SpanEnter { name: String, category: ComponentCategory },
    SpanExit { status: ExitStatus },     // Ok | Abort | Error
    StateMutation { slot: String, old_val: ValueRef, new_val: ValueRef },
    MsgSend { msg_id: u64, to: Recipient, size_bytes: usize },
    MsgRecv { msg_id: u64, from: SenderOrigin },
    MsgDrop { msg_id: u64, reason: String },
    OracleCall { oracle_id: OracleId, domain: String, programmed: bool },
    RandomDraw { tape_label: String, byte_len: usize },
    Verify { label: String, passed: bool },
    InvariantCheck { name: String, passed: bool, message: Option<String> },
    PartyCorrupted { party: PartyId, new_mode: String },
    ProtocolAbort { reason: AbortReason, culprit: Option<PartyId> },
}
```

### 3.3 Step-by-Step Time-Travel Debugger Protocol (`proofoven-dap`)

The debugger implements a JSON-RPC/DAP-compatible protocol over stdio or WebSocket, augmented with cryptographic time-travel and view-inspection verbs:

| Command | Arguments | Semantics |
| :--- | :--- | :--- |
| **`step_into`** | `seq?` | Advance to the very next event (`seq + 1`), descending into nested subcomponents. |
| **`step_over`** | `seq?` | Advance to the next event with `depth <= current.depth`, skipping inner subcomponent details. |
| **`step_out`** | `seq?` | Advance to the `SpanExit` of the enclosing span (`parent_seq`). |
| **`step_back`** | `mode: Into \| Over \| Out` | Reverse step using the checkpoint + inverse delta index; restores full party Views, oracle state, and in-flight queues at the target `seq_no`. |
| **`jump_to`** | `target_seq: u64` | Random-access time-travel seek in $O(K)$ worst-case replay (where $K$ is checkpoint interval). |
| **`set_breakpoint`** | `BreakpointSpec` | Supports source line, `(party, round)`, `component_name`, `oracle_domain`, `msg_pattern`, and **invariant breakpoints** (`on_violation: "no_nonce_reuse"`, or DSL boolean predicate over party Views, e.g. `Server.state.card != Client.state.expected`). |
| **`inspect_view`** | `party_id, at_seq` | Returns reconstructed `PartyView` exactly as of `at_seq`, plus diff since previous stop. |
| **`diff_views`** | `seq_a, seq_b, party_id` | Computes structured diff across internal state, messages, and oracle tables. |
| **`fork_from`** | `at_seq, mutation` | **What-if debugging:** forks a new execution branch from `at_seq` with an overridden message payload, coin draw, or corruption decision without altering the original trace. |

#### Checkpoint & Delta Storage Strategy
- **Keyframe Snapshots:** Every $K$ events (default $K = 1024$) and at every round boundary, the tracer writes a compact structural-sharing checkpoint (`im::HashMap` / persistent arena refs) of all party states, pending queues, RNG offsets, and oracle tables.
- **Reversible Deltas:** `StateMutation`, `OracleCall`, `RandomDraw`, and queue events record both forward and inverse deltas, enabling $O(1)$ adjacent `step_back` without replaying from a checkpoint.
- **Random Seek:** `jump_to(t)` loads the nearest keyframe at $k \le t$ and replays forward $t - k$ steps, guaranteeing sub-10ms interactive seeking even on traces with millions of events.

### 3.4 Compact Structured Trace Export Formats

| Format | Extension | Layout & Compression | Target Consumers |
| :--- | :--- | :--- | :--- |
| **JSON Lines** | `.oventrace.jsonl` | One UTF-8 JSON `TraceEvent` per line, header line with `schema_version`, `core_ir_hash`, `master_seed`, `run_metadata`. Optional Zstd streaming (`.jsonl.zst`). | CLI inspection (`oven trace`), `jq`, CI artifacts, small debugging traces. |
| **Apache Arrow IPC / Parquet** | `.oventrace.arrow` / `.oventrace.parquet` | Columnar schema with dictionary-encoded strings (`name`, `domain`, `slot`, `role`), `UInt64` indexes (`seq_no`, `parent_seq`, `lamport_ts`), nested `Struct`/`List` columns for `cost` and `args`, Zstd compression, row-group statistics on `(round, party_id, kind)` for predicate pushdown. | High-volume GUI timeline viewers, Python/DuckDB/Polars cryptanalysis notebooks, multi-run Monte Carlo analytics. |
| **Blob Sidecar / Dedup Store** | `.ovenblobs` (content-addressed) | Large byte payloads (e.g., FHE ciphertexts, polynomials, ZKP proofs > 256 B) stored once keyed by `BLAKE3` and referenced by 32-byte digest from trace rows. | Prevents trace bloat when identical ciphertexts traverse multiple hops. |

**Secret Redaction Mode:** Exporting with `--redact-secrets` replaces values marked `#[secret]` in Core IR with deterministic salted tags (`<redacted:sha256_prefix>`) so execution traces can be safely shared in bug reports or papers without leaking witness/key material while preserving equality relations (e.g., still detecting nonce reuse!).

---

## 4. Publication-Ready LaTeX Export Compiler

### 4.1 Architecture & Zero-Drift Synchronization

```text
ProofOven Core IR ─┐
Lean 4 Registry   ─┼──► Semantic DocIR ──► Layout & Macro Resolver ──► Target Backends
Optional Trace    ─┘         │                                          ├─ cryptocode (.tex)
                             ▼                                          ├─ algorithm2e / algpseudocode (.tex)
                  proofoven-style.sty                                   ├─ TikZ sequence / dataflow (.tex)
                  proofoven-lock.json                                   └─ Security bound tables (.tex)
```

#### Drift Prevention & Provenance Guarantees
1. **Embedded Provenance Header:** Every generated `.tex` fragment begins with deterministic machine-readable metadata:
   ```latex
   % GENERATED BY ProofOven v0.3 — DO NOT EDIT MANUALLY
   % ProofOven-Source: protocols/psi_ca.oven#Fig4
   % proofoven-ir-blake3: 9f4c8b1e...
   % ProofOven-Lean-Theorem: PSI_CA.malicious_uc_security (status=verified, hash=3a21d0c...)
   ```
2. **Lockfile & CI Gate:** `oven latex --check` regenerates all registered outputs in memory and fails with a unified diff if any committed `.tex` file diverges or if a referenced Lean 4 proof regressed.
3. **Proof-Status Guardrails:** Theorems in the Lean 4 registry carry a status (`Verified`, `AxiomParameterized { axioms }`, `Incomplete` / `sorry`, `EmpiricalOnly`). When compiling tables, incomplete proofs automatically wrap their badge in `\POUnverified{WIP}` (rendered in red warning text in draft builds and able to fail `--strict-camera-ready` builds).
4. **Author-Overridable Macro Registry (`proofoven-style.sty`):** ProofOven emits semantic macros (`\poEnc`, `\poHash`, `\poCard`, `\poSecParam`, `\poAdv`) instead of hardcoded font styles, letting authors restyle an entire paper in one `.sty` file without breaking synchronization.
5. **Safe Escaping:** All DSL identifiers and trace strings pass through a strict LaTeX sanitizer escaping `_`, `&`, `%`, `#`, `$`, `{`, `}`, `~`, `^`, and `\` outside explicitly validated math AST nodes.

### 4.2 Supported LaTeX Backends

#### 4.2.1 `cryptocode` Backend
Targets `\usepackage[advantage, operators, keys, sets, adversary, primitives, events, lambda]{cryptocode}`:
- **Procedures & Oracles:** `\procedure[linenumbering]{$\mathsf{Name}(args)$}{...}` and `\pseudocode[...]{...}`.
- **Side-by-Side / Stacked Security Games:** `\begin{pchstack}[center] ... \pchspace ... \end{pchstack}` and `\begin{pcvstack}`, automatically highlighting game-hop transitions with `\pcbox{...}` (computed directly from AST diff between `Game_i` and `Game_{i+1}`).
- **Boxed Protocols & Ideal Functionalities:** Custom blocks created via `\createprocedureblock` (e.g., `\protocolbox` and `\functionalitybox`) with consistent headers, parameter bars, and spacing.
- **2-Party & $N$-Party Message Arrows:** Column navigation via `\<` / `\>` paired with `\sendmessageright*{msg}`, `\sendmessageleft*{msg}`, `\sendmessageright{top=..., bottom=..., length=...}`, and `\sendmessagerightx[length]{span}{msg}` for multi-party protocols skipping intermediate lanes.
- **Structured Control Flow:** `\pcfor ... \pcdo ... \pcendfor`, `\pcif ... \pcthen ... \pcelse ... \pcendif`, `\pcabort`, `\pcreturn`, `\sample` ($\leftarrow\!\!\$$), and phase separators via `\pclb \pcintertext[dotted]{...}`.
- **Wide-Formula Handling:** Automatic column-width estimator inserts `\pclb` line wraps and warns on potential overfull `\hbox` when a message exceeds standard two-column IEEE/LNCS/IACR widths.

#### 4.2.2 `algorithm2e` & `algpseudocode` Backends
For venues that disallow or prefer not to use `cryptocode`:
- **`algorithm2e`:** Emits `\begin{algorithm}[t]`, `\DontPrintSemicolon`, `\KwIn` / `\KwOut`, `\For`, `\If`, `\Return`, `\tcp{...}` comments mapped from ProofOven docstrings, and `\label{alg:...}`.
- **`algpseudocode`:** Emits `\begin{algorithm}\begin{algorithmic}[1]` with `\Require`, `\Ensure`, `\State`, `\For`, `\If`, `\Return`, and custom `\Abort` command declared in `proofoven-style.sty`.

#### 4.2.3 TikZ Sequence & Subcomponent Dataflow Backends
- **Sequence / Message-Flow Diagrams (`tikz`):**
  - Vertical participant swimlanes (plus optional dashed lane for Ideal Functionality $\mathcal{F}$ / Random Oracle $\mathcal{O}$).
  - Horizontal round brackets ($\text{Round } 1 \dots \delta$), sync/async arrow styling, and inline byte-size annotations drawn directly from `ProtocolSpec` or measured `RunTranscript`.
  - **Execution Trace Overlay Mode:** Pass `--overlay-trace run_42.oventrace.jsonl` to render an actual simulated attack (e.g., red dashed arrows for replayed/injected messages, orange badges for covert cheating checks, cross mark `×` at abort point, callout box showing concrete redacted values).
- **Subcomponent Dataflow Diagrams (`tikz`):**
  - Compiles nested Core IR subcomponents (e.g., Feistel round, AES SPN pipeline, polynomial NTT multiplication tree, ZKP commit–challenge–response box) using layered DAG layout (deterministic Sugiyama ranking).
  - Optional trace-annotated mode prints live input/output bitstrings or field elements on edges at a selected `seq_no`.

#### 4.2.4 Automatic Security Theorem & Bound Tables
Queries the Lean 4 Theorem Registry and emits `booktabs` + `tabularx` tables:

```latex
% GENERATED BY ProofOven v0.3 — Theorem Registry Snapshot (hash=7c9e21a...)
\begin{table}[t]
\centering
\caption{Verified Security Bounds (synchronized with Lean 4 Theorem Registry).}
\label{tab:po-security-bounds}
\begin{tabularx}{\linewidth}{@{}l l l l X c@{}}
\toprule
\textbf{Protocol} & \textbf{Model} & \textbf{Corruption} & \textbf{Assumption} & \textbf{Concrete Advantage Bound} & \textbf{Status} \\
\midrule
$\mathsf{PSI\text{-}CA}$ & ROM & Malicious ($C$), SH ($S$) & DDH, OPRF & $\delta \cdot (\mathsf{Adv}^{\mathrm{DDH}}_{\mathcal{G}} + q_H / 2^{\lambda})$ & \POVerified \\
$\mathsf{PSI\text{-}CA}$ & ROM & Semi-Honest ($C, S$) & DDH & $\mathsf{Adv}^{\mathrm{DDH}}_{\mathcal{G}} + \mathrm{negl}(\lambda)$ & \POVerified \\
\bottomrule
\end{tabularx}
\end{table}
```

### 4.3 Concrete End-to-End Example: Reactive `PSI-CA` (Illustrative Fig. 4 Structure)

> **Note:** The snippet below is an illustrative $\delta$-round reactive **PSI-CA** protocol (private set intersection cardinality over $\delta$ update rounds using blinded PRF/DH evaluation and encrypted cardinality aggregation, extending directly to **PSI-SUM**) demonstrating ProofOven DSL → `cryptocode` LaTeX compilation.

#### Input: ProofOven DSL (`protocols/psi_ca.oven`)

```oven
#[latex(fig_label = "fig:psi-ca", style = "cryptocode", caption = "Reactive PSI-CA Protocol over $\\delta$ rounds.")]
protocol PSI_CA(delta: usize, kappa: SecParam) {
    parties {
        Client(set_X: Set<Elem>),
        Server(set_Y: Set<Elem>),
    }
    oracle RO: ProgrammableRom(domain = "psi-ca")
    group G: PrimeOrderGroup(order = p, gen = g)

    phase "Setup" {
        Client: {
            r <-$ Z_p^*
            k_c <-$ AHE.KeyGen(kappa)
        }
        Server: {
            k_s <-$ Z_p^*
            B <- { RO("H1", y)^{k_s} | y in set_Y }
            B_hat <- permute(B)
        }
        send Server -> Client: (B_hat)
    }

    for t in 1..=delta {
        phase "Round t" {
            Client: {
                A_t <- [ RO("H1", x_i)^r | x_i in set_X.round(t) ]
                pi_t <- ZKP.ProveExp(g, A_t, r)
            }
            send Client -> Server: (A_t, pi_t)

            Server: {
                verify ZKP.VerifyExp(g, A_t, pi_t) else abort("invalid proof")
                T_t <- [ a^{k_s} | a in A_t ]
                ct_t <- AHE.Enc(k_c, count_matches(T_t, B_hat))
            }
            send Server -> Client: (permute(T_t), ct_t)

            Client: {
                c_t <- AHE.Dec(k_c, ct_t)
                verify c_t <= |set_X.round(t)| else abort("cardinality overflow")
                card_t <- |{ u^{r^{-1}} | u in T_t } ∩ { RO("H1", y) | y in set_Y }|
            }
        }
    }

    output Client: sum_{t=1..=delta} c_t
}
```

#### Output: Compiled `cryptocode` LaTeX (`generated/fig_psi_ca.tex`)

```latex
% GENERATED BY ProofOven v0.3 — DO NOT EDIT MANUALLY
% ProofOven-Source: protocols/psi_ca.oven#PSI_CA
% proofoven-ir-blake3: e4f19a7c2b03d8e5...
% Required: \usepackage[advantage, operators, keys, sets, adversary, primitives, events, lambda]{cryptocode}

\begin{figure}[t]
\centering
\procedure[linenumbering, codesize=\small]{%
  Protocol $\mathsf{PSI\text{-}CA}$ ($\delta$ rounds, security parameter $\kappa$)%
}{%
  \textbf{Client}(X) \< \< \textbf{Server}(Y) \\
  \pclb
  \pcintertext[dotted]{Setup} \\
  r \sample \mathbb{Z}_p^*;\; k_c \sample \mathsf{AHE.KeyGen}(1^\kappa) \< \< k_s \sample \mathbb{Z}_p^* \\
  \< \< B \gets \{ \mathsf{RO}(\text{``H1''}, y)^{k_s} \mid y \in Y \} \\
  \< \< \hat{B} \gets \mathsf{permute}(B) \\
  \< \sendmessageleft*{\hat{B}} \< \\
  \pclb
  \pcintertext[dotted]{Iterative Rounds $t = 1, \dots, \delta$} \\
  \pcfor t = 1 \text{ \textbf{to} } \delta \pcdo \< \< \\
  \quad A_t \gets [\, \mathsf{RO}(\text{``H1''}, x_i)^{r} \mid x_i \in X_t \,] \< \< \\
  \quad \pi_t \gets \mathsf{ZKP.ProveExp}(g, A_t, r) \< \< \\
  \< \sendmessageright*{(A_t, \pi_t)} \< \\
  \< \< \pcif \neg \mathsf{ZKP.VerifyExp}(g, A_t, \pi_t) \pcthen \pcabort \pcendif \\
  \< \< T_t \gets [\, a^{k_s} \mid a \in A_t \,] \\
  \< \< \mathsf{ct}_t \gets \mathsf{AHE.Enc}(k_c, \mathsf{count}(T_t, \hat{B})) \\
  \< \sendmessageleft*{(\mathsf{permute}(T_t), \mathsf{ct}_t)} \< \\
  \quad c_t \gets \mathsf{AHE.Dec}(k_c, \mathsf{ct}_t) \< \< \\
  \quad \pcif c_t > |X_t| \pcthen \pcabort \pcendif \< \< \\
  \pcendfor \< \< \\
  \pcreturn \sum_{t=1}^{\delta} c_t \< \<
}
\caption{Reactive Protocol $\mathsf{PSI\text{-}CA}$ over $\delta$ rounds (auto-generated by ProofOven).}
\label{fig:psi-ca}
\end{figure}
```

> **Note on compiler passes:** Notice that the ProofOven IR-to-LaTeX lowering automatically:
> - Aligns columns with `\<` / `\>`, maps `send Server -> Client` to `\sendmessageleft*` and `Client -> Server` to `\sendmessageright*`.
> - Lowers `verify cond else abort(...)` directly into `\pcif \neg cond \pcthen \pcabort \pcendif` with matching line numbers for trace cross-referencing.
> - Formats phase boundaries with `\pclb \pcintertext[dotted]{...}` and preserves provenance hashes.

---

## 5. Performance, Correctness & Verification Strategy

### 5.1 Performance Targets

| Workload | Target | Mechanism |
| :--- | :--- | :--- |
| Deterministic 2-party protocol ($\delta=4$, small sets) | < 2 ms | Zero-thread sequential VM |
| Parallel Monte Carlo sweep (10,000 runs, `SummaryOnly`) | < 5 s on 8 cores | Rayon work-stealing + HKDF RNG tree + Welford online stats |
| Interactive debugger `step_back` (adjacent) | < 1 ms | Inverse delta log |
| Random-access `jump_to(seq)` on 1M-event trace | < 20 ms | Persistent keyframes every $K=1024$ events |
| Arrow/Parquet export compression ratio | ≥ 6× vs. JSONL | Dictionary encoding + Zstd + blob sidecar dedup |
| LaTeX generation (`cryptocode` + TikZ + table) | < 200 ms | Pure Rust AST lowering (no external runtime needed) |

### 5.2 Verification & Test Matrix

1. **Determinism & Replay Equivalence (Property Tests via `proptest`):**
   - Running with the same `(master_seed, run_id)` on 1 thread vs. 16 Rayon threads yields byte-identical `PartyView`s and `TraceEvent` hashes.
   - `jump_to(t)` followed by `inspect_view(p, t)` equals forward execution halted at `t` for arbitrary randomized $t$.
2. **Differential Testing Against Lean 4 Core:**
   - For small finite parameters (toy fields, small groups, $\delta \le 3$), compare final `PartyView` outputs and transcripts between the Rust `proofoven-eval` engine and the executable Lean 4 reference evaluator.
3. **Adversarial Scenario Regression Suite:**
   - Automated scenarios verifying that honest protocols *pass* clean runs, *abort* on replay/malformed/cross-session reflection attacks, *flag* injected nonce reuse, and empirically match covert deterrence $\varepsilon$ within a 99% Wilson CI.
4. **LaTeX Compilation & Zero-Drift CI Tests:**
   - Every golden `.tex` output (for `cryptocode`, `algorithm2e`, `algpseudocode`, TikZ, and `booktabs` tables) is compiled end-to-end with `tectonic` / `latexmk -pdf -halt-on-error` asserting zero LaTeX errors and zero severe overfull-`\hbox` warnings (> 5 pt).
   - Snapshot drift test ensures `oven latex --check` exits non-zero on any single-character manual edit or Lean proof status downgrade.

---

## 6. Phased Implementation Roadmap

| Milestone | Scope & Key Deliverables | Exit Criteria |
| :--- | :--- | :--- |
| **M3.1 — Core Execution Engine** | `proofoven-eval::exec`: `PartyId`/role VM, `CorruptionPolicy` (Honest/SemiHonest/Malicious/Covert/FailStop, Static/Adaptive), sync/async `ChannelModel`, `StandardRom` + `ProgrammableRom`, HKDF/ChaCha20 RNG tree. | Execute 2-party and $N$-party protocols deterministically; produce complete `PartyView` JSON. |
| **M3.2 — Sweeps & Adversary Library** | Rayon Monte Carlo runner (`SweepConfig`), Welford/Wilson stats, `proofoven-eval::adv` trait + `.oven` `scenario` parser + built-in attack combinators, `ObservableRom` + bounded `QuantumRom`, Real-vs-Ideal `Distinguisher` hook. | 10k-run parallel sweep + replay/malformed/nonce-reuse/covert-cheat test suite green. |
| **M3.3 — Hierarchical Tracing & Debugger** | `proofoven-eval::trace` & `dap`: nested `TraceEvent` tree, keyframe/delta store, `proofoven-dap` server (step-into/over/out/back, `jump_to`, `fork_from`, invariant breakpoints), JSONL + Arrow IPC + Parquet + blob dedup + secret redaction. | Sub-20 ms random seek on 1M-event trace; `proptest` seek/forward equivalence green. |
| **M3.4 — LaTeX Compiler (`cryptocode` & Tables)** | `proofoven-latex`: `DocIR`, `proofoven-style.sty`, `cryptocode` backend (procedures, games, `\pcbox` diffs, multi-party arrows), Lean 4 Theorem Registry table sync, provenance hashes & `oven latex --check` drift gate. | Reactive `PSI-CA` example compiles cleanly via `latexmk`/`tectonic`; drift gate verified in CI. |
| **M3.5 — Alternate LaTeX & TikZ Trace Overlays** | `algorithm2e` / `algpseudocode` backends, TikZ sequence diagram backend (with `--overlay-trace` attack highlighting), TikZ subcomponent dataflow DAG layout. | All diagrams compile cleanly and render both static specs and live attack trace overlays. |

---

## 7. Open Design Questions

1. **QROM Default Budget:** What exact memory/qubit cap should trigger automatic fallback or explicit error in bounded `QuantumRom` (e.g., 16 qubits dense statevector vs. sparse compressed-oracle default for $q \le 8$)?
2. **Core IR Secret Annotation Semantics:** Should `#[secret]` propagate via compiler taint tracking into `StateMutation` and `OracleCall` trace payloads automatically for `--redact-secrets`?
3. **N-Party `cryptocode` Layout Threshold:** For protocols with $N > 4$ parties, should the `cryptocode` backend auto-switch from multi-column message arrows (`\sendmessagerightx`) to single-column party procedures or TikZ sequence diagrams?
4. **Live Rust Plugin Boundary for Custom Adversaries:** Should custom user `AdversaryStrategy` implementations run as compiled Rust crates, sandboxed WASM modules, or both (WASM for GUI safety, native Rust for max Monte Carlo speed)?
5. **Arrow Schema Versioning:** Should `.oventrace.parquet` embed the Core IR AST snapshot inline as file-level key-value metadata to keep archived traces fully self-contained years later?
