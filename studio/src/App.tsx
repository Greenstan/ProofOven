import React, { useCallback, useEffect, useMemo, useRef, useState } from "react";
import ProtocolFlowDiagram from "./components/ProtocolFlowDiagram";
import StdlibPicker, { type StdlibPrimitive } from "./components/StdlibPicker";

type RigorLevel = "L0" | "L1" | "L2" | "L3";
type OvenAction = "roast" | "bake" | "trace" | "estimate" | "cook_latex" | "doctor";
type InspectorTab = "protocol_diagram" | "proof_dag" | "bit_security" | "console";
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
    description: "Multi-Round Reactive PSI-CA (L3 Lean 4 certifiable)",
    source: `// DDH-based Multi-Round Private Set Intersection Cardinality (PSI-CA)
// Click any diagram node on the right to jump directly to its line!
level L3
import std.pk.ElGamal, std.zk.SigmaBullets, std.oracle.ROM
import std.hash.SHA256
import std.assump.{DDH, DLOG}

protocol PSI_CA(ZKP: SigmaBullets)
  assuming DDH(G), DLOG(G)
  threat malicious static (1-of-2, PPT)
  oracles H: ROM("psi_ca/w")
:
  parties: [Client, Server]
  state: last_round = 0, acc = enc.zero()

  round r in 1..=delta:
    Client: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
            pi_C       <-$ ZKP.prove("psi_ca/c", (r, C_r), wit)
    Client -> Server: (r, C_r, pi_C)

    Server: verify r == last_round + 1                    else abort("replay")
            verify ZKP.verify("psi_ca/c", (r, C_r), pi_C) else abort("bad_zkp_c")
            w = H(r, C_r)
            acc = enc.hom_add(acc, enc.rerand_mul(pk, C_r, w))
            (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, acc)
    Server -> Client: (r, d_r, pi_S)

    Client: verify ZKP.verify("psi_ca/s", (r, d_r), pi_S) else abort("bad_zkp_s")
            output RoundCard(r, enc.combine_dlog_small(sk_c, d_r, m_max))

theorem psi_ca_client_privacy : Computational {
  bound: Adv_DDH(P384) + (delta + q_H)^2 / 2^lambda;
  hop Real -> Hyb1 by ddh_replace(P384) loss Adv_DDH(P384);
  hop Hyb1 -> Ideal by ro_program(SHA384) loss (delta + q_H)^2 / 2^lambda;
}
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
    description: "TLS 1.3 Ephemeral ECDHE + Transcript-Bound CertVerify & AES-GCM",
    source: `// TLS 1.3 Ephemeral ECDHE Handshake with Transcript Authentication & AES-GCM
level L2
import std.ec.P256
import std.hash.SHA256
import std.crypto.{AES_GCM, HMAC_SHA256}

protocol TLS13_Handshake
  assuming DDH(P256), PRF(HMAC_SHA256)
  threat active_mitm
:
  parties: [Client, Server]

  phase Handshake:
    Client: x <-$ Z_q
            share_c = P256.G * x
            nc <-$ rand_bytes(32)
    Client -> Server: (ClientHello, nc, share_c)

    Server: y <-$ Z_q
            share_s = P256.G * y
            ns <-$ rand_bytes(32)
            th = SHA256(ClientHello, ServerHello, share_c, share_s)
            cert_verify = Ed25519.sign(server_sk, th)
            finished = HMAC_SHA256(hs_key, th)
    Server -> Client: (ServerHello, ns, share_s, cert_verify, finished)

  phase ApplicationData:
    Client: verify Ed25519.verify(server_pk, th, cert_verify) else abort("bad_cert")
            verify finished == HMAC_SHA256(hs_key, th)        else abort("mitm_detected")
            ct = AES_GCM.encrypt(app_key, iv, th, "GET / HTTP/2")
    Client -> Server: AES_GCM(ct, tag)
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
import std.crypto.AES_GCM

protocol NeedhamSchroederLowe
  assuming IND_CCA2
  threat active_mitm
:
  parties: [Alice, Bob]

  round 1:
    Alice: na <-$ rand_bytes(16)
    Alice -> Bob: enc_pk(pk_B, (na, "Alice"))

  round 2:
    Bob: nb <-$ rand_bytes(16)
    Bob -> Alice: enc_pk(pk_A, (na, nb, "Bob"))

  round 3:
    Alice: verify recv_id == "Bob" else abort("lowe_mitm_detected")
    Alice -> Bob: enc_pk(pk_B, nb)
    Bob: verify recv_nb == nb else abort("bad_nonce")
         output session_key(na, nb)
`,
  },
  {
    id: "zk-withdraw",
    group: "Primitives & Ciphers",
    name: "zk_withdraw.oven",
    path: "tests/phase03b/zk_underconstrained.oven",
    description: "Poseidon2 Private Withdraw zk_tx Circuit (Component Flow view)",
    source: `// Properly Constrained Private Withdraw zk_tx Circuit (Component Flow Mode)
level L1
import std.hash.Poseidon2

zk_tx SafeWithdraw(root: Field, nullifier: Field, new_commit: Field, recipient: Field)
  private: (sk: Field, amount: Field, balance: Field, path: MerklePath)
  require:
    merkle_verify(root, commit(sk, balance), path)
    nullifier == Poseidon2(sk, amount)
    new_commit == commit(balance - amount, recipient)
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
  return AES128.encrypt(key, pt)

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
  const [sidebarTab, setSidebarTab] = useState<SidebarTab>("files");
  const [level, setLevel] = useState<RigorLevel>("L3");
  const [quantum, setQuantum] = useState<boolean>(false);
  const [activeTab, setActiveTab] = useState<InspectorTab>("protocol_diagram");
  const [activeLine, setActiveLine] = useState<number>(1);
  const [toastMessage, setToastMessage] = useState<string | null>(null);
  const [busyAction, setBusyAction] = useState<OvenAction | null>(null);
  const [lastResult, setLastResult] = useState<OvenResponse | null>(() =>
    buildBrowserMockResponse("bake", {
      filePath: LIBRARY_FILES[0].path,
      source: LIBRARY_FILES[0].source,
      level: "L3",
      quantum: false,
    })
  );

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
      const src = currentSource;
      const importLine = `import ${primitive.modulePath}`;
      const escapedMod = primitive.modulePath.replace(/\./g, "\\.");
      const parts = primitive.modulePath.split(".");
      const base = parts.slice(0, -1).join("\\.");
      const sym = parts[parts.length - 1];
      const alreadyImported =
        new RegExp(`^\\s*import\\b.*\\b${escapedMod}\\b`, "m").test(src) ||
        new RegExp(
          `^\\s*import\\b.*\\b${base}\\.\\{[^}]*\\b${sym}\\b[^}]*\\}`,
          "m"
        ).test(src);

      let nextSource = src;
      let importDelta = 0;

      if (!alreadyImported) {
        const lines = src.split("\n");
        let insertAfterIdx = -1;
        let lastImportIdx = -1;
        let levelIdx = -1;
        let leadingCommentEnd = -1;

        for (let i = 0; i < lines.length; i++) {
          const t = lines[i].trim();
          if (i === leadingCommentEnd + 1 && (t.startsWith("//") || t === "")) {
            leadingCommentEnd = i;
          }
          if (/^level\s+L[0-3]\b/.test(t) && levelIdx === -1) {
            levelIdx = i;
          }
          if (/^import\s+/.test(t)) {
            lastImportIdx = i;
          }
        }

        if (lastImportIdx >= 0) insertAfterIdx = lastImportIdx;
        else if (levelIdx >= 0) insertAfterIdx = levelIdx;
        else if (leadingCommentEnd >= 0) insertAfterIdx = leadingCommentEnd;

        lines.splice(insertAfterIdx + 1, 0, importLine);
        nextSource = lines.join("\n");
        importDelta = importLine.length + 1;
      }

      let cursorAfterInsert: number | null = null;
      if (mode === "full") {
        const ta = textareaRef.current;
        const isFocused = document.activeElement === ta;
        const rawPos =
          ta && isFocused && typeof ta.selectionStart === "number"
            ? ta.selectionStart + importDelta
            : nextSource.length;
        const insertPos = Math.max(0, Math.min(nextSource.length, rawPos));
        const before = nextSource.slice(0, insertPos);
        const after = nextSource.slice(insertPos);
        const prefix =
          before.length === 0
            ? ""
            : before.endsWith("\n\n")
              ? ""
              : before.endsWith("\n")
                ? "\n"
                : "\n\n";
        const suffix = after.startsWith("\n") || after.length === 0 ? "\n" : "\n\n";
        const block = `${prefix}${primitive.snippet}${suffix}`;
        nextSource = `${before}${block}${after}`;
        cursorAfterInsert = before.length + block.length;
      }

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
          const ta = textareaRef.current;
          if (!ta) return;
          ta.focus();
          ta.setSelectionRange(finalCursor, finalCursor);
          updateActiveLineFromCursor(ta);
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

        {/* Right Inspector: Protocol Diagram, Proof DAG, Bit-Security, and Console */}
        <section className="inspector-pane">
          <div className="inspector-tabs">
            <button
              className={`tab-btn ${activeTab === "protocol_diagram" ? "active" : ""}`}
              onClick={() => setActiveTab("protocol_diagram")}
            >
              Protocol Diagram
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
              Console / LaTeX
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
