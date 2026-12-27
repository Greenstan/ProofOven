import React, { useMemo, useState } from "react";

type RigorLevel = "L0" | "L1" | "L2" | "L3";
type OvenAction = "roast" | "bake" | "trace" | "estimate" | "cook_latex" | "doctor";
type InspectorTab = "proof_dag" | "bit_security" | "console";

interface LibraryEntry {
  id: string;
  group: "Protocols" | "Course Specs (Phase 4)" | "Primitives & Ciphers";
  name: string;
  path: string;
  description: string;
  source: string;
}

interface GameHop {
  from_game: string;
  to_game: string;
  strategy: string;
  loss_expr: string;
  status: string;
  detail?: string;
}

interface TheoremProof {
  theorem_name: string;
  regime: string;
  claimed_bound: string;
  summed_hop_bound: string;
  verdict: string;
  admit_count: number;
  hops: GameHop[];
}

interface SecurityComponent {
  assumption: string;
  estimator: string;
  direct_classical_bits: number;
  provable_classical_bits: number;
  direct_quantum_bits: number;
  provable_quantum_bits: number;
  tightness_loss_bits: number;
  meets_target: boolean;
}

interface LeanCertSummary {
  axiom_audit_clean?: boolean;
  axioms_used?: string[];
  elapsed_ms?: number;
  lean_source?: string;
}

interface OvenResponse {
  action: OvenAction;
  ok: boolean;
  mode: "tauri-ipc" | "browser-mock";
  elapsed_ms?: number;
  verdict?: string;
  blake3_digest?: string;
  proof_pure_digest?: string;
  level?: string;
  target_bits?: number;
  prints?: string[];
  trace_events?: number;
  primitive_trace_count?: number;
  primitive_trace?: unknown[];
  prover?: { theorems?: TheoremProof[] };
  complexity?: Array<{ bottleneck?: string; components?: SecurityComponent[] }>;
  estimates?: Array<{
    name?: string;
    bottleneck?: string;
    components?: SecurityComponent[];
  }>;
  lean_cert?: LeanCertSummary | null;
  latex_preview?: string;
  written?: string[];
  raw?: Record<string, unknown>;
  error?: string;
}

const LIBRARY_FILES: LibraryEntry[] = [
  {
    id: "psi-ca",
    group: "Protocols",
    name: "psi_ca.oven",
    path: "benchmarks/psi/psi_ca.oven",
    description: "DDH-based Private Set Intersection Cardinality (L3 Lean 4 certifiable)",
    source: `// DDH-based Private Set Intersection Cardinality (PSI-CA)
// Try: Bake (L3) to verify game hops + emit a live Lean 4 certificate.
protocol PSI_CA {
  parties: [Client, Server];
  assumptions: [DDH(P384), DLOG(P384), RO(SHA384)];
}

theorem ro_collision_bound : PerfectIT {
  bound: 1/2 * (delta + q_H)^2 / 2^lambda;
  hop Start -> Goal by stat_tvd loss 0;
}

theorem psi_ca_client_privacy : Computational {
  bound: Adv_DDH(P384) + (delta + q_H)^2 / 2^lambda;
  hop Real -> Hyb1 by ddh_replace(P384) loss Adv_DDH(P384);
  hop Hyb1 -> Ideal by ro_program(SHA384) loss (delta + q_H)^2 / 2^lambda;
}
`,
  },
  {
    id: "tls13",
    group: "Course Specs (Phase 4)",
    name: "tls_classic_vs_tls13.oven",
    path: "tests/phase04/tls_classic_vs_tls13.oven",
    description: "TLS 1.2 RSA Key Transport vs. TLS 1.3 Ephemeral ECDHE + HKDF",
    source: `// TLS 1.2 (static RSA) vs TLS 1.3 (ephemeral ECDHE + HKDF key schedule)
// Run Roast or Bake to compare forward-secrecy guarantees.
let psk = SHA256("tls13-early-secret");
let dhe = P256.dh_ephemeral();
let hs_secret = HKDF_Extract(psk, dhe);
print("TLS 1.3 Handshake Secret derived with Forward Secrecy:", hs_secret);
`,
  },
  {
    id: "ns-ds",
    group: "Course Specs (Phase 4)",
    name: "needham_schroeder_denning_sacco.oven",
    path: "tests/phase04/needham_schroeder_denning_sacco.oven",
    description: "Needham–Schroeder Lowe Fix & Denning–Sacco Replay Counterexample",
    source: `// Needham-Schroeder Public Key (Lowe's MitM Fix) & Denning-Sacco
// Inspect party views and message transcripts via Trace.
let na = rand_bytes(16);
let nb = rand_bytes(16);
let msg2 = enc_pk("Alice", concat(na, nb, "Bob"));
print("NSL Msg2 includes responder identity Bob:", msg2);
`,
  },
  {
    id: "pki",
    group: "Course Specs (Phase 4)",
    name: "pki_x509_and_openpgp.oven",
    path: "tests/phase04/pki_x509_and_openpgp.oven",
    description: "Hierarchical X.509 CA Chain vs. OpenPGP Web-of-Trust",
    source: `// Hierarchical X.509 Certificate Chain vs. OpenPGP Web-of-Trust
let root_sig = Ed25519.sign("root_sk", "intermediate_pk");
let leaf_sig = Ed25519.sign("inter_sk", "leaf_pk");
print("X.509 chain verified:", Ed25519.verify("root_pk", "intermediate_pk", root_sig));
`,
  },
  {
    id: "aes128",
    group: "Primitives & Ciphers",
    name: "w2_aes128_scratch.oven",
    path: "benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven",
    description: "Full FIPS 197 AES-128 from scratch — try Trace --into-primitives",
    source: `// FIPS 197 AES-128 Benchmark & Subcomponent Primitive Trace
let key = 0x2b7e151628aed2a6abf7158809cf4f3c;
let pt  = 0x3243f6a8885a308d313198a2e0370734;
let ct  = AES128.encrypt(key, pt);
print("AES-128 FIPS 197 test vector:", ct);
`,
  },
];

function isTauriRuntime(): boolean {
  return typeof window !== "undefined" && "__TAURI_INTERNALS__" in window;
}

async function invokeTauriCommand(
  action: OvenAction,
  payload: {
    filePath: string;
    source: string;
    level: RigorLevel;
    quantum: boolean;
  }
): Promise<OvenResponse> {
  if (isTauriRuntime()) {
    const { invoke } = await import("@tauri-apps/api/core");
    const raw = await invoke<Record<string, unknown>>("oven_run", {
      request: {
        action,
        file_path: payload.filePath,
        source: payload.source,
        level: payload.level,
        quantum: payload.quantum,
      },
    });
    return {
      ...(raw as unknown as OvenResponse),
      action,
      ok: Boolean(raw.ok ?? true),
      mode: "tauri-ipc",
      raw,
    };
  }

  // Browser-preview mock fallback so `npm run dev` works standalone without GTK/WebKit
  return buildBrowserMockResponse(action, payload);
}

function buildBrowserMockResponse(
  action: OvenAction,
  payload: { filePath: string; source: string; level: RigorLevel; quantum: boolean }
): OvenResponse {
  if (action === "bake") {
    return {
      action,
      ok: true,
      mode: "browser-mock",
      elapsed_ms: payload.level === "L3" ? 2180 : 6,
      verdict: "Baked",
      level: payload.level,
      target_bits: 128,
      blake3_digest: "955449b9af684de511715b30e57835f1",
      proof_pure_digest: "aa7f295c1154c9e3",
      prover: {
        theorems: [
          {
            theorem_name: "ro_collision_bound",
            regime: "PerfectIT",
            claimed_bound: "1/2 * (delta + q_H)^2 / 2^lambda",
            summed_hop_bound: "0",
            verdict: "Baked",
            admit_count: 0,
            hops: [
              {
                from_game: "Start",
                to_game: "Goal",
                strategy: "stat_tvd",
                loss_expr: "0",
                status: "Verified",
                detail: "statistical TVD hop verified",
              },
            ],
          },
          {
            theorem_name: "psi_ca_client_privacy",
            regime: "Computational",
            claimed_bound: "Adv_DDH(P384) + (delta + q_H)^2 / 2^lambda",
            summed_hop_bound: "Adv_DDH(P384) + (delta + q_H)^2 / 2^lambda",
            verdict: "Baked",
            admit_count: 0,
            hops: [
              {
                from_game: "Real",
                to_game: "Hyb1",
                strategy: "ddh_replace(P384)",
                loss_expr: "Adv_DDH(P384)",
                status: "Verified",
                detail: "DDH assumption reduction discharged",
              },
              {
                from_game: "Hyb1",
                to_game: "Ideal",
                strategy: "ro_program(SHA384)",
                loss_expr: "(delta + q_H)^2 / 2^lambda",
                status: "Verified",
                detail: "Lazy random oracle programming hop verified",
              },
            ],
          },
        ],
      },
      complexity: [
        {
          bottleneck: "Birthday/(delta + q_H)^2 / 2^lambda",
          components: [
            {
              assumption: "DDH(G)",
              estimator: "PollardRho(P-384)",
              direct_classical_bits: 192.0,
              provable_classical_bits: 182.0,
              direct_quantum_bits: 0.0,
              provable_quantum_bits: 0.0,
              tightness_loss_bits: 10.0,
              meets_target: !payload.quantum,
            },
            {
              assumption: "DLOG(G)",
              estimator: "PollardRho(P-384)",
              direct_classical_bits: 192.0,
              provable_classical_bits: 191.0,
              direct_quantum_bits: 0.0,
              provable_quantum_bits: 0.0,
              tightness_loss_bits: 1.0,
              meets_target: !payload.quantum,
            },
            {
              assumption: "(delta + q_H)^2 / 2^lambda",
              estimator: "BirthdayBound",
              direct_classical_bits: 176.0,
              provable_classical_bits: 176.0,
              direct_quantum_bits: 117.3,
              provable_quantum_bits: 117.3,
              tightness_loss_bits: 0.0,
              meets_target: !payload.quantum,
            },
          ],
        },
      ],
      lean_cert:
        payload.level === "L3"
          ? {
              axiom_audit_clean: true,
              axioms_used: ["propext"],
              elapsed_ms: 2180,
            }
          : null,
    };
  }

  if (action === "estimate") {
    return {
      action,
      ok: true,
      mode: "browser-mock",
      elapsed_ms: 4,
      verdict: payload.quantum ? "SubTargetQuantum" : "MeetsTarget",
      target_bits: 128,
      estimates: [
        {
          name: payload.filePath,
          bottleneck: payload.quantum ? "Shor(P-384)" : "BirthdayBound",
          components: [
            {
              assumption: "DDH(P-384)",
              estimator: "PollardRho(P-384)",
              direct_classical_bits: 192.0,
              provable_classical_bits: 182.0,
              direct_quantum_bits: 0.0,
              provable_quantum_bits: 0.0,
              tightness_loss_bits: 10.0,
              meets_target: !payload.quantum,
            },
            {
              assumption: "SHA-384 Collision",
              estimator: "BirthdayBound",
              direct_classical_bits: 192.0,
              provable_classical_bits: 176.0,
              direct_quantum_bits: 128.0,
              provable_quantum_bits: 117.3,
              tightness_loss_bits: 16.0,
              meets_target: !payload.quantum,
            },
          ],
        },
      ],
    };
  }

  if (action === "trace") {
    return {
      action,
      ok: true,
      mode: "browser-mock",
      elapsed_ms: 9,
      trace_events: 14,
      primitive_trace_count: 11,
      primitive_trace: [
        { primitive: "AES128", round: 0, op: "AddRoundKey", state: "193de3bea0f4e22b9ac68d2ae9f84808" },
        { primitive: "AES128", round: 1, op: "SubBytes -> ShiftRows -> MixColumns", state: "a49c7ff2689f352b6b5bea43026a5049" },
        { primitive: "AES128", round: 10, op: "FinalRound", state: "3925841d02dc09fbdc118597196a0b32" },
      ],
    };
  }

  if (action === "cook_latex") {
    return {
      action,
      ok: true,
      mode: "browser-mock",
      elapsed_ms: 5,
      written: ["out/protocol.tex", "out/oven_refs.bib"],
      latex_preview: `% Generated by ProofOven Studio (browser preview mock)
\\begin{pcvstack}[boxed]
  \\procedure{PSI\\_CA (Client, Server)}{
    k_c \\sample \\mathbb{Z}_q ;\\; \\text{send } H(x_i)^{k_c} \\\\
    k_s \\sample \\mathbb{Z}_q ;\\; \\text{return } \\pi(H(x_i)^{k_c k_s})
  }
\\end{pcvstack}`,
    };
  }

  if (action === "doctor") {
    return {
      action,
      ok: true,
      mode: "browser-mock",
      elapsed_ms: 3,
      raw: {
        ok: true,
        runtime: { os: "browser-preview", cpu_threads: navigator.hardwareConcurrency || 4 },
        solvers: { lean: "Lean 4.16.0 (connect via Tauri desktop app for live kernel)" },
      },
    };
  }

  return {
    action: "roast",
    ok: true,
    mode: "browser-mock",
    elapsed_ms: 7,
    prints: [
      `[browser-mock] Roasted ${payload.filePath}`,
      "PartyViews verified · 0 warnings · Run inside Tauri 2 desktop app for live `oven` execution.",
    ],
    trace_events: 6,
  };
}

export default function App() {
  const [selectedId, setSelectedId] = useState<string>(LIBRARY_FILES[0].id);
  const [buffers, setBuffers] = useState<Record<string, string>>(() =>
    Object.fromEntries(LIBRARY_FILES.map((f) => [f.id, f.source]))
  );
  const [level, setLevel] = useState<RigorLevel>("L3");
  const [quantum, setQuantum] = useState<boolean>(false);
  const [activeTab, setActiveTab] = useState<InspectorTab>("proof_dag");
  const [busyAction, setBusyAction] = useState<OvenAction | null>(null);
  const [lastResult, setLastResult] = useState<OvenResponse | null>(() =>
    buildBrowserMockResponse("bake", {
      filePath: LIBRARY_FILES[0].path,
      source: LIBRARY_FILES[0].source,
      level: "L3",
      quantum: false,
    })
  );

  const currentFile = useMemo(
    () => LIBRARY_FILES.find((f) => f.id === selectedId) ?? LIBRARY_FILES[0],
    [selectedId]
  );
  const currentSource = buffers[currentFile.id] ?? currentFile.source;
  const lineCount = useMemo(() => currentSource.split("\n").length, [currentSource]);
  const inTauri = isTauriRuntime();

  const handleAction = async (action: OvenAction) => {
    setBusyAction(action);
    try {
      const res = await invokeTauriCommand(action, {
        filePath: currentFile.path,
        source: currentSource,
        level,
        quantum,
      });
      setLastResult(res);
      if (action === "bake") setActiveTab("proof_dag");
      else if (action === "estimate") setActiveTab("bit_security");
      else setActiveTab("console");
    } catch (err) {
      setLastResult({
        action,
        ok: false,
        mode: inTauri ? "tauri-ipc" : "browser-mock",
        error: err instanceof Error ? err.message : String(err),
      });
      setActiveTab("console");
    } finally {
      setBusyAction(null);
    }
  };

  const theorems: TheoremProof[] = lastResult?.prover?.theorems ?? [];
  const securityComponents: SecurityComponent[] = useMemo(() => {
    const fromBake = lastResult?.complexity?.flatMap((c) => c.components ?? []) ?? [];
    if (fromBake.length > 0) return fromBake;
    return lastResult?.estimates?.flatMap((e) => e.components ?? []) ?? [];
  }, [lastResult]);

  const groups = ["Protocols", "Course Specs (Phase 4)", "Primitives & Ciphers"] as const;

  return (
    <div className="studio-shell">
      <header className="studio-topbar">
        <div className="studio-brand">
          <span>ProofOven Studio</span>
          <span className="brand-badge">Phase 4B</span>
          <span className={`runtime-pill ${inTauri ? "tauri" : ""}`}>
            {inTauri ? "Tauri 2 IPC Connected" : "Browser Preview (Mock Fallback)"}
          </span>
        </div>

        <div className="action-bar">
          <select
            className="control-select"
            value={level}
            onChange={(e) => setLevel(e.target.value as RigorLevel)}
            aria-label="Rigor Level"
          >
            <option value="L0">L0 Draft</option>
            <option value="L1">L1 Falsifier</option>
            <option value="L2">L2 Prover</option>
            <option value="L3">L3 Lean 4 Cert</option>
          </select>

          <label className="control-toggle">
            <input
              type="checkbox"
              checked={quantum}
              onChange={(e) => setQuantum(e.target.checked)}
            />
            Quantum
          </label>

          <button
            className="action-btn"
            disabled={busyAction !== null}
            onClick={() => handleAction("roast")}
          >
            {busyAction === "roast" ? "Roasting…" : "Roast"}
          </button>
          <button
            className="action-btn primary"
            disabled={busyAction !== null}
            onClick={() => handleAction("bake")}
          >
            {busyAction === "bake" ? "Baking…" : `Bake (${level})`}
          </button>
          <button
            className="action-btn"
            disabled={busyAction !== null}
            onClick={() => handleAction("trace")}
          >
            {busyAction === "trace" ? "Tracing…" : "Trace --into-primitives"}
          </button>
          <button
            className="action-btn"
            disabled={busyAction !== null}
            onClick={() => handleAction("estimate")}
          >
            {busyAction === "estimate" ? "Estimating…" : "Estimate"}
          </button>
          <button
            className="action-btn"
            disabled={busyAction !== null}
            onClick={() => handleAction("cook_latex")}
          >
            {busyAction === "cook_latex" ? "Cooking…" : "Cook LaTeX"}
          </button>
          <button
            className="action-btn"
            disabled={busyAction !== null}
            onClick={() => handleAction("doctor")}
          >
            Doctor
          </button>
        </div>
      </header>

      <div className="studio-body">
        {/* Left Sidebar: File & Library Browser */}
        <aside className="sidebar">
          <div className="panel-header">
            <span>Library &amp; Specs</span>
            <span>{LIBRARY_FILES.length} files</span>
          </div>
          <div className="file-list">
            {groups.map((group) => (
              <div key={group}>
                <div className="file-group-label">{group}</div>
                {LIBRARY_FILES.filter((f) => f.group === group).map((entry) => (
                  <button
                    key={entry.id}
                    className={`file-item ${entry.id === currentFile.id ? "active" : ""}`}
                    onClick={() => setSelectedId(entry.id)}
                  >
                    <span className="file-item-name">{entry.name}</span>
                    <span className="file-item-desc">{entry.description}</span>
                  </button>
                ))}
              </div>
            ))}
          </div>
        </aside>

        {/* Center Pane: .oven Code Editor */}
        <main className="editor-pane">
          <div className="editor-meta">
            <span>{currentFile.path}</span>
            <span>
              {lineCount} lines · UTF-8 · <code>.oven</code>
            </span>
          </div>
          <div className="editor-container">
            <div className="editor-gutter" aria-hidden="true">
              {Array.from({ length: lineCount }, (_, idx) => (
                <div key={idx}>{idx + 1}</div>
              ))}
            </div>
            <textarea
              className="editor-textarea"
              spellCheck={false}
              value={currentSource}
              onChange={(e) =>
                setBuffers((prev) => ({ ...prev, [currentFile.id]: e.target.value }))
              }
            />
          </div>
        </main>

        {/* Right Inspector: Proof DAG, Bit-Security, and Console */}
        <section className="inspector-pane">
          <div className="inspector-tabs">
            <button
              className={`tab-btn ${activeTab === "proof_dag" ? "active" : ""}`}
              onClick={() => setActiveTab("proof_dag")}
            >
              Proof DAG &amp; Hops
            </button>
            <button
              className={`tab-btn ${activeTab === "bit_security" ? "active" : ""}`}
              onClick={() => setActiveTab("bit_security")}
            >
              Bit-Security
            </button>
            <button
              className={`tab-btn ${activeTab === "console" ? "active" : ""}`}
              onClick={() => setActiveTab("console")}
            >
              Console / LaTeX
            </button>
          </div>

          <div className="inspector-content">
            {activeTab === "proof_dag" && (
              <>
                <div className="card">
                  <div className="card-title">
                    <span>Verification Receipt</span>
                    <span
                      className={`status-badge ${
                        lastResult?.ok ? "ok" : "err"
                      }`}
                    >
                      {lastResult?.verdict ?? (lastResult?.ok ? "OK" : "ERROR")}
                    </span>
                  </div>
                  <div className="kv-grid">
                    <span className="kv-k">Action</span>
                    <span className="kv-v">{lastResult?.action ?? "—"}</span>
                    <span className="kv-k">Level</span>
                    <span className="kv-v">{lastResult?.level ?? level}</span>
                    <span className="kv-k">Elapsed</span>
                    <span className="kv-v">
                      {lastResult?.elapsed_ms !== undefined
                        ? `${lastResult.elapsed_ms} ms`
                        : "—"}
                    </span>
                    <span className="kv-k">IR Digest</span>
                    <span className="kv-v">{lastResult?.blake3_digest ?? "—"}</span>
                  </div>
                </div>

                {lastResult?.lean_cert && (
                  <div className="card">
                    <div className="card-title">
                      <span>Lean 4 Kernel Certificate</span>
                      <span
                        className={`status-badge ${
                          lastResult.lean_cert.axiom_audit_clean ? "ok" : "warn"
                        }`}
                      >
                        {lastResult.lean_cert.axiom_audit_clean
                          ? "Axioms Clean"
                          : "Audit Required"}
                      </span>
                    </div>
                    <div className="kv-grid">
                      <span className="kv-k">Axioms Used</span>
                      <span className="kv-v">
                        {(lastResult.lean_cert.axioms_used ?? []).join(", ") || "none"}
                      </span>
                      <span className="kv-k">Kernel Time</span>
                      <span className="kv-v">
                        {lastResult.lean_cert.elapsed_ms ?? 0} ms
                      </span>
                    </div>
                  </div>
                )}

                {theorems.length === 0 ? (
                  <div className="card">
                    Run <strong>Bake</strong> to populate the Proof DAG &amp; Game-Hop
                    sequence for this specification.
                  </div>
                ) : (
                  theorems.map((thm) => (
                    <div className="card" key={thm.theorem_name}>
                      <div className="card-title">
                        <span>{thm.theorem_name}</span>
                        <span className="status-badge info">{thm.regime}</span>
                      </div>
                      <div className="hop-chain">
                        {thm.hops.map((hop, idx) => (
                          <React.Fragment key={`${hop.from_game}-${hop.to_game}-${idx}`}>
                            <div className="hop-node">
                              <div className="hop-edge">
                                <span>
                                  {hop.from_game} → {hop.to_game}
                                </span>
                                <span
                                  className={`status-badge ${
                                    hop.status === "Verified" ? "ok" : "warn"
                                  }`}
                                >
                                  {hop.status}
                                </span>
                              </div>
                              <div className="hop-meta">
                                <span>strategy: {hop.strategy}</span>
                                <span>loss: {hop.loss_expr}</span>
                              </div>
                            </div>
                            {idx < thm.hops.length - 1 && (
                              <div className="hop-arrow">↓</div>
                            )}
                          </React.Fragment>
                        ))}
                      </div>
                    </div>
                  ))
                )}
              </>
            )}

            {activeTab === "bit_security" && (
              <>
                <div className="card">
                  <div className="card-title">
                    <span>Concrete Bit-Security ({quantum ? "Quantum" : "Classical"})</span>
                    <span className="status-badge info">
                      Target: {lastResult?.target_bits ?? 128}b
                    </span>
                  </div>
                  {securityComponents.length === 0 ? (
                    <p style={{ color: "var(--text-muted)", margin: 0 }}>
                      Run <strong>Estimate</strong> or <strong>Bake</strong> to inspect
                      concrete classical/quantum bit-security and tightness loss.
                    </p>
                  ) : (
                    securityComponents.map((comp, idx) => {
                      const bits = quantum
                        ? comp.provable_quantum_bits
                        : comp.provable_classical_bits;
                      const direct = quantum
                        ? comp.direct_quantum_bits
                        : comp.direct_classical_bits;
                      const pct = Math.min(100, Math.max(0, (bits / 256) * 100));
                      const barClass =
                        bits >= (lastResult?.target_bits ?? 128)
                          ? ""
                          : bits >= 80
                            ? "warn"
                            : "err";
                      return (
                        <div className="sec-row" key={`${comp.assumption}-${idx}`}>
                          <div className="sec-row-head">
                            <span>{comp.assumption}</span>
                            <span>{bits.toFixed(1)} bits</span>
                          </div>
                          <div className="sec-bar-track">
                            <div
                              className={`sec-bar-fill ${barClass}`}
                              style={{ width: `${pct}%` }}
                            />
                          </div>
                          <div className="sec-sub">
                            <span>{comp.estimator}</span>
                            <span>
                              direct {direct.toFixed(1)}b · loss{" "}
                              {comp.tightness_loss_bits.toFixed(1)}b
                            </span>
                          </div>
                        </div>
                      );
                    })
                  )}
                </div>
              </>
            )}

            {activeTab === "console" && (
              <>
                {lastResult?.error && (
                  <div className="card">
                    <div className="card-title">
                      <span>Error</span>
                      <span className="status-badge err">Failed</span>
                    </div>
                    <pre className="code-block">{lastResult.error}</pre>
                  </div>
                )}

                {lastResult?.latex_preview && (
                  <div className="card">
                    <div className="card-title">
                      <span>LaTeX Output (cryptocode)</span>
                      <span className="status-badge ok">Cooked</span>
                    </div>
                    <pre className="code-block">{lastResult.latex_preview}</pre>
                  </div>
                )}

                {lastResult?.prints && lastResult.prints.length > 0 && (
                  <div className="card">
                    <div className="card-title">
                      <span>Roast Output</span>
                      <span className="status-badge ok">
                        {lastResult.prints.length} lines
                      </span>
                    </div>
                    <pre className="code-block">{lastResult.prints.join("\n")}</pre>
                  </div>
                )}

                {lastResult?.primitive_trace && lastResult.primitive_trace.length > 0 && (
                  <div className="card">
                    <div className="card-title">
                      <span>Primitive Subcomponent Trace</span>
                      <span className="status-badge info">
                        {lastResult.primitive_trace_count ??
                          lastResult.primitive_trace.length}{" "}
                        steps
                      </span>
                    </div>
                    <pre className="code-block">
                      {JSON.stringify(lastResult.primitive_trace, null, 2)}
                    </pre>
                  </div>
                )}

                <div className="card">
                  <div className="card-title">
                    <span>Structured JSON Payload ({lastResult?.mode ?? "idle"})</span>
                  </div>
                  <pre className="code-block">
                    {JSON.stringify(lastResult?.raw ?? lastResult, null, 2)}
                  </pre>
                </div>
              </>
            )}
          </div>
        </section>
      </div>

      <footer className="studio-statusbar">
        <span>
          Bridge: {inTauri ? "Tauri 2 IPC (oven_run)" : "Browser Preview Fallback"} ·
          Active file: {currentFile.path}
        </span>
        <span>ProofOven Studio v0.1.0 · Local `oven --format json`</span>
      </footer>
    </div>
  );
}
