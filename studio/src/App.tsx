import React, { useCallback, useEffect, useMemo, useRef, useState } from "react";
import ActiveSBoxHeatmap from "./components/ActiveSBoxHeatmap";
import ProtocolFlowDiagram from "./components/ProtocolFlowDiagram";
import ProtocolNodeComposer from "./components/ProtocolNodeComposer";
import StdlibPicker, {
  insertPrimitiveIntoSource,
  type StdlibPrimitive,
} from "./components/StdlibPicker";

type RigorLevel = "L0" | "L1" | "L2" | "L3";
type OvenAction = "roast" | "bake" | "trace" | "estimate" | "cook_latex" | "doctor";
type InspectorTab =
  | "protocol_diagram"
  | "node_composer"
  | "sbox_heatmap"
  | "proof_dag"
  | "bit_security"
  | "console";
type SidebarTab = "files" | "stdlib";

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
    description: "ElGamal + SigmaBullets PSI-CA Sketch (L2)",
    source: `// DDH-based Private Set Intersection Cardinality (PSI-CA)
level L2
import std.crypto.ElGamal
import std.zk.SigmaBullets
import std.hash.SHA256
import std.assump.{DDH, DLOG}

protocol PSI_CA(m_val: Int)
  assuming DDH(G), DLOG(G)
  threat malicious static (1-of-2, PPT)
:
  parties: [Client, Server]

  round 1:
    Client:
      (pk, sk) = ElGamal.keygen()
      ct = ElGamal.encrypt(pk, m_val)
      pi_c = SigmaBullets.prove("psi_ca/c", sk)
    Client -> Server: (pk, ct, pi_c)

  round 2:
    Server:
      verify SigmaBullets.verify("psi_ca/c", pi_c) else abort("bad_zkp_c")
      w = SHA256(ct)
      output w

test "psi_ca ElGamal sanity":
  (pk, sk) = ElGamal.keygen()
  ct = ElGamal.encrypt(pk, 7)
  assert(ElGamal.decrypt(sk, ct) == 7)
`,
  },
  {
    id: "schnorr-id",
    group: "Protocols",
    name: "schnorr_id.oven",
    path: "tests/phase03a/protocol_v2.oven",
    description: "3-Round Schnorr Identification Protocol over Ristretto255",
    source: `// 3-Round Schnorr Identification Protocol (Malicious-Secure under DLOG + ROM)
level L1
import std.ec.Ristretto255
import std.hash.SHA256

protocol SchnorrID(G: PrimeOrderGroup(lambda))
  assuming DDH, DLOG
  threat malicious
  oracles H: ROM("schnorr/v2")
:
  parties: [Prover, Verifier]

  round 1:
    Prover: r <-$ Z_q
            A = g^r
    Prover -> Verifier: A

  round 2:
    Verifier: c <-$ Z_q
    Verifier -> Prover: c

  round 3:
    Prover: z = r + c * sk
    Prover -> Verifier: z
    Verifier: verify g^z == A * pk^c else abort("bad_schnorr_response")
              output true
`,
  },
  {
    id: "tls13",
    group: "Course Specs (Phase 4)",
    name: "tls_classic_vs_tls13.oven",
    path: "tests/phase04/tls_classic_vs_tls13.oven",
    description: "TLS 1.3 Ephemeral ECDHE + Transcript-Bound Finished & AES-GCM",
    source: `// TLS 1.3 Ephemeral ECDHE Handshake with Transcript Authentication & AES-GCM
level L2
import std.ec.P256
import std.hash.SHA256
import std.crypto.AES_GCM

protocol TLS13_Handshake(msg: Bytes)
  assuming DDH(P256)
  threat active_mitm
:
  parties: [Client, Server]

  round 1:
    Client:
      x <-$ P256.Scalar
      share_c = P256.G * x
      nc <-$ Bits(128)
    Client -> Server: (nc, share_c)

  round 2:
    Server:
      y <-$ P256.Scalar
      share_s = P256.G * y
      ns <-$ Bits(128)
      ss = share_c * y
      th = SHA256(nc, ns, share_c, share_s)
      hs_key = SHA256(ss, th)[0:16]
      finished = HMAC_SHA256(hs_key, th)
      iv <-$ Bits(96)
      (ct, tag) = AES_GCM.encrypt(hs_key, iv, th, msg)
    Server -> Client: (ns, share_s, finished, iv, ct, tag)

  round 3:
    Client:
      ss_c = share_s * x
      th_c = SHA256(nc, ns, share_c, share_s)
      hs_key_c = SHA256(ss_c, th_c)[0:16]
      verify finished == HMAC_SHA256(hs_key_c, th_c) else abort("mitm_detected")
      pt = AES_GCM.decrypt(hs_key_c, iv, th_c, ct, tag)
      output pt
`,
  },
  {
    id: "ns-ds",
    group: "Course Specs (Phase 4)",
    name: "needham_schroeder_denning_sacco.oven",
    path: "tests/phase04/needham_schroeder_denning_sacco.oven",
    description: "Needham-Schroeder-Lowe (NSL) Mutual Auth Protocol",
    source: `// Needham-Schroeder Public Key with Lowe's Responder Identity Fix (NSL)
level L1
import std.hash.SHA256

protocol NeedhamSchroederLowe
  assuming IND_CCA2
  threat active_mitm
:
  parties: [Alice, Bob]

  round 1:
    Alice:
      na <-$ Bits(128)
    Alice -> Bob: (na, "Alice")

  round 2:
    Bob:
      nb <-$ Bits(128)
      peer_na = na
    Bob -> Alice: (peer_na, nb, "Bob")

  round 3:
    Alice:
      echo_nb = nb
    Alice -> Bob: echo_nb
    Bob:
      verify echo_nb == nb else abort("bad_nonce")
      output SHA256(peer_na, nb)
`,
  },
  {
    id: "zk-withdraw",
    group: "Primitives & Ciphers",
    name: "zk_withdraw.oven",
    path: "tests/phase03b/zk_underconstrained.oven",
    description: "Poseidon2 Private Withdraw zk_tx Circuit (Component Flow view)",
    source: `// Constrained Private Withdraw zk_tx Circuit (Poseidon2)
level L1
import std.hash.Poseidon2

zk_tx SafeWithdraw(commitment: Int, nullifier: Int, new_commit: Int, recipient: Int)
  private: (sk: Int, amount: Int, balance: Int)
  require:
    commitment == Poseidon2(sk, balance)
    nullifier == Poseidon2(sk, amount)
    new_commit == Poseidon2(balance - amount, recipient)
    amount >= 0 and amount <= balance

test "Poseidon2 nullifier is deterministic":
  n1 = Poseidon2(42, 100)
  n2 = Poseidon2(42, 100)
  assert(n1 == n2, "Poseidon2 determinism")
`,
  },
  {
    id: "aes128",
    group: "Primitives & Ciphers",
    name: "w2_aes128_scratch.oven",
    path: "benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven",
    description: "Full FIPS 197 AES-128 from scratch — try Trace --into-primitives",
    source: `// FIPS 197 AES-128 Benchmark & Subcomponent Primitive Trace
level L1
import std.crypto.AES128

fn encrypt_block(key: Bytes, pt: Bytes) -> Bytes:
  return AES128.encrypt(key = key, pt = pt)

key = hex"2b7e151628aed2a6abf7158809cf4f3c"
pt  = hex"3243f6a8885a308d313198a2e0370734"
ct  = encrypt_block(key, pt)
print("AES-128 FIPS 197 test vector:", ct)

test "FIPS 197 Appendix B test vector":
  expected = hex"3925841d02dc09fbdc118597196a0b32"
  assert(ct == expected, "AES-128 ciphertext mismatch")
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
  // R3-CLI-07: never fabricate `Baked`, `Lean 4 Axioms Clean`, or bit-security receipts
  // when running in browser preview without the real `oven` binary / Tauri 2 IPC.
  return {
    action,
    ok: false,
    mode: "browser-mock",
    elapsed_ms: 0,
    verdict: "Unchecked (Browser Preview)",
    level: payload.level,
    lean_cert: null,
    error: `Browser preview mode cannot run \`oven ${action}\` on ${payload.filePath}. Launch ProofOven Studio via the Tauri 2 desktop app for real verification and Lean 4 checking.`,
    prints: [
      `[browser-preview] Real \`oven ${action}\` execution is unavailable outside Tauri 2.`,
    ],
  };
}

export default function App() {
  const [selectedId, setSelectedId] = useState<string>(LIBRARY_FILES[0].id);
  const [buffers, setBuffers] = useState<Record<string, string>>(() =>
    Object.fromEntries(LIBRARY_FILES.map((f) => [f.id, f.source]))
  );
  const [sidebarTab, setSidebarTab] = useState<SidebarTab>("files");
  const [level, setLevel] = useState<RigorLevel>("L3");
  const [quantum, setQuantum] = useState<boolean>(false);
  const [activeTab, setActiveTab] = useState<InspectorTab>("protocol_diagram");
  const [activeLine, setActiveLine] = useState<number>(1);
  const [toastMessage, setToastMessage] = useState<string | null>(null);
  const [busyAction, setBusyAction] = useState<OvenAction | null>(null);
  const [lastResult, setLastResult] = useState<OvenResponse | null>(null);

  const textareaRef = useRef<HTMLTextAreaElement | null>(null);
  const gutterRef = useRef<HTMLDivElement | null>(null);
  const toastTimerRef = useRef<number | null>(null);

  useEffect(() => {
    return () => {
      if (toastTimerRef.current !== null) {
        window.clearTimeout(toastTimerRef.current);
      }
    };
  }, []);

  const showToast = useCallback((msg: string) => {
    setToastMessage(msg);
    if (toastTimerRef.current !== null) {
      window.clearTimeout(toastTimerRef.current);
    }
    toastTimerRef.current = window.setTimeout(() => {
      setToastMessage(null);
      toastTimerRef.current = null;
    }, 2200);
  }, []);

  const currentFile = useMemo(
    () => LIBRARY_FILES.find((f) => f.id === selectedId) ?? LIBRARY_FILES[0],
    [selectedId]
  );
  const currentSource = buffers[currentFile.id] ?? currentFile.source;
  const lineCount = useMemo(() => currentSource.split("\n").length, [currentSource]);
  const inTauri = isTauriRuntime();

  const updateActiveLineFromCursor = useCallback((el: HTMLTextAreaElement | null) => {
    if (!el) return;
    const pos = el.selectionStart ?? 0;
    const line = el.value.slice(0, pos).split("\n").length;
    setActiveLine(line);
  }, []);

  const handleSelectLine = useCallback(
    (lineNumber: number) => {
      const ta = textareaRef.current;
      if (!ta) return;
      const lines = currentSource.split("\n");
      const clamped = Math.max(1, Math.min(lines.length, lineNumber));
      let startOffset = 0;
      for (let i = 0; i < clamped - 1; i++) {
        startOffset += lines[i].length + 1;
      }
      const endOffset = startOffset + (lines[clamped - 1]?.length ?? 0);
      ta.focus();
      ta.setSelectionRange(startOffset, endOffset);
      const lineHeightPx = 19.375;
      const targetScrollTop = Math.max(
        0,
        (clamped - 1) * lineHeightPx - ta.clientHeight * 0.35
      );
      ta.scrollTop = targetScrollTop;
      if (gutterRef.current) {
        gutterRef.current.scrollTop = targetScrollTop;
      }
      setActiveLine(clamped);
    },
    [currentSource]
  );

  const handleInsertPrimitive = useCallback(
    (primitive: StdlibPrimitive, mode: "full" | "import_only") => {
      const ta = textareaRef.current;
      const isFocused = document.activeElement === ta;
      const cursorPos =
        ta && isFocused && typeof ta.selectionStart === "number"
          ? ta.selectionStart
          : undefined;

      const { nextSource, alreadyImported, cursorAfterInsert } =
        insertPrimitiveIntoSource(currentSource, primitive, mode, cursorPos);

      setBuffers((prev) => ({ ...prev, [currentFile.id]: nextSource }));

      if (mode === "full") {
        showToast(`Inserted ${primitive.name}`);
      } else if (alreadyImported) {
        showToast(`${primitive.name} already imported`);
      } else {
        showToast(`Imported ${primitive.name}`);
      }

      if (cursorAfterInsert !== null) {
        const finalCursor = cursorAfterInsert;
        window.requestAnimationFrame(() => {
          const el = textareaRef.current;
          if (!el) return;
          el.focus();
          el.setSelectionRange(finalCursor, finalCursor);
          updateActiveLineFromCursor(el);
        });
      }
    },
    [currentFile.id, currentSource, showToast, updateActiveLineFromCursor]
  );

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
        {/* Left Sidebar: Files | Stdlib Picker */}
        <aside className="sidebar">
          <div className="sidebar-tabs" role="tablist" aria-label="Sidebar view">
            <button
              type="button"
              role="tab"
              aria-selected={sidebarTab === "files"}
              className={`sidebar-tab-btn ${sidebarTab === "files" ? "active" : ""}`}
              onClick={() => setSidebarTab("files")}
            >
              Files ({LIBRARY_FILES.length})
            </button>
            <button
              type="button"
              role="tab"
              aria-selected={sidebarTab === "stdlib"}
              className={`sidebar-tab-btn ${sidebarTab === "stdlib" ? "active" : ""}`}
              onClick={() => setSidebarTab("stdlib")}
            >
              Stdlib
            </button>
          </div>

          {sidebarTab === "files" ? (
            <div className="file-list">
              {groups.map((group) => (
                <div key={group}>
                  <div className="file-group-label">{group}</div>
                  {LIBRARY_FILES.filter((f) => f.group === group).map((entry) => (
                    <button
                      key={entry.id}
                      className={`file-item ${entry.id === currentFile.id ? "active" : ""}`}
                      onClick={() => {
                        setSelectedId(entry.id);
                        setActiveLine(1);
                      }}
                    >
                      <span className="file-item-name">{entry.name}</span>
                      <span className="file-item-desc">{entry.description}</span>
                    </button>
                  ))}
                </div>
              ))}
            </div>
          ) : (
            <StdlibPicker
              source={currentSource}
              onInsertPrimitive={handleInsertPrimitive}
            />
          )}
        </aside>

        {/* Center Pane: .oven Code Editor */}
        <main className="editor-pane">
          <div className="editor-meta">
            <span>{currentFile.path}</span>
            <span className="editor-meta-right">
              {toastMessage && <span className="editor-toast">{toastMessage}</span>}
              <span>
                Ln {activeLine} · {lineCount} lines · <code>.oven</code>
              </span>
            </span>
          </div>
          <div className="editor-container">
            <div className="editor-gutter" ref={gutterRef} aria-hidden="true">
              {Array.from({ length: lineCount }, (_, idx) => {
                const ln = idx + 1;
                return (
                  <div
                    key={idx}
                    className={ln === activeLine ? "gutter-active" : undefined}
                  >
                    {ln}
                  </div>
                );
              })}
            </div>
            <textarea
              ref={textareaRef}
              className="editor-textarea"
              spellCheck={false}
              value={currentSource}
              onChange={(e) => {
                setBuffers((prev) => ({ ...prev, [currentFile.id]: e.target.value }));
                updateActiveLineFromCursor(e.target);
              }}
              onClick={(e) => updateActiveLineFromCursor(e.currentTarget)}
              onKeyUp={(e) => updateActiveLineFromCursor(e.currentTarget)}
              onScroll={(e) => {
                if (gutterRef.current) {
                  gutterRef.current.scrollTop = e.currentTarget.scrollTop;
                }
              }}
            />
          </div>
        </main>

        {/* Right Inspector: Protocol Diagram, Node Composer, S-Box Heatmap, Proof DAG, Bit-Security, and Console */}
        <section className="inspector-pane">
          <div className="inspector-tabs" style={{ flexWrap: "wrap" }}>
            <button
              className={`tab-btn ${activeTab === "protocol_diagram" ? "active" : ""}`}
              onClick={() => setActiveTab("protocol_diagram")}
            >
              Diagram
            </button>
            <button
              className={`tab-btn ${activeTab === "node_composer" ? "active" : ""}`}
              onClick={() => setActiveTab("node_composer")}
            >
              Composer
            </button>
            <button
              className={`tab-btn ${activeTab === "sbox_heatmap" ? "active" : ""}`}
              onClick={() => setActiveTab("sbox_heatmap")}
            >
              S-Box Heatmap
            </button>
            <button
              className={`tab-btn ${activeTab === "proof_dag" ? "active" : ""}`}
              onClick={() => setActiveTab("proof_dag")}
            >
              Proof DAG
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
              Console
            </button>
          </div>

          <div
            className={`inspector-content ${
              activeTab === "protocol_diagram" ? "diagram-mode" : ""
            }`}
          >
            {activeTab === "protocol_diagram" && (
              <ProtocolFlowDiagram
                source={currentSource}
                fileName={currentFile.name}
                activeLine={activeLine}
                onSelectLine={handleSelectLine}
              />
            )}
            {activeTab === "node_composer" && (
              <ProtocolNodeComposer
                source={currentSource}
                fileName={currentFile.name}
                onChangeSource={(nextSource) => {
                  setBuffers((prev) => ({ ...prev, [currentFile.id]: nextSource }));
                  showToast("Synced Node Composer → .oven");
                }}
                onSelectLine={handleSelectLine}
              />
            )}
            {activeTab === "sbox_heatmap" && (
              <ActiveSBoxHeatmap
                source={currentSource}
                fileName={currentFile.name}
              />
            )}
            {activeTab === "proof_dag" && (
              <>
                <div className="card">
                  <div className="card-title">
                    <span>Verification Receipt</span>
                    <span
                      className={`status-badge ${
                        lastResult === null ? "" : lastResult.ok ? "ok" : "err"
                      }`}
                    >
                      {lastResult === null
                        ? "READY"
                        : (lastResult.verdict ?? (lastResult.ok ? "OK" : "ERROR"))}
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
