import React, { useMemo, useRef, useState } from "react";

export interface ProtocolFlowDiagramProps {
  source: string;
  fileName: string;
  activeLine?: number;
  onSelectLine?: (lineNumber: number) => void;
}

type SecurityBadgeKind = "aead" | "zkp" | "sample" | "unauth";

interface SecurityBadge {
  kind: SecurityBadgeKind;
  label: string;
  tooltip: string;
}

export type SeqEvent =
  | {
      kind: "divider";
      dividerType: "round" | "phase" | "heal";
      label: string;
      line: number;
    }
  | {
      kind: "message";
      from: string;
      to: string;
      payload: string;
      line: number;
      badges: SecurityBadge[];
    }
  | {
      kind: "action";
      party: string;
      actionType: "sample" | "verify" | "output" | "compute";
      text: string;
      line: number;
      badges: SecurityBadge[];
    };

export interface SequenceModel {
  mode: "sequence";
  title: string;
  subtitle: string;
  parties: string[];
  events: SeqEvent[];
}

interface ComponentImportNode {
  name: string;
  modulePath: string;
  line: number;
}

interface ComponentUnitNode {
  kind: "fn" | "sbox" | "zk_tx";
  name: string;
  line: number;
  publicInputs: string[];
  privateInputs: string[];
  constraints: string[];
  signature?: string;
}

interface ComponentOutputNode {
  kind: "test" | "assert" | "print";
  label: string;
  line: number;
}

export interface ComponentModel {
  mode: "component";
  title: string;
  imports: ComponentImportNode[];
  units: ComponentUnitNode[];
  outputs: ComponentOutputNode[];
}

export type DiagramModel = SequenceModel | ComponentModel;

const PARTY_COLORS = [
  { stroke: "#b8845a", fill: "#231d18", text: "#e4c9b0" },
  { stroke: "#6f8ca8", fill: "#1a2026", text: "#c7d6e6" },
  { stroke: "#75947a", fill: "#1a221c", text: "#c7dac9" },
  { stroke: "#967aa1", fill: "#211c24", text: "#d9c8e0" },
  { stroke: "#a3957a", fill: "#22201b", text: "#e0d7c5" },
  { stroke: "#a8767c", fill: "#241b1d", text: "#e2c4c8" },
];

const NON_PARTY_KEYWORDS = new Set([
  "round",
  "phase",
  "on_heal",
  "state",
  "parties",
  "cohort",
  "assumptions",
  "assuming",
  "requires",
  "threat",
  "oracles",
  "realizes",
  "bound",
  "claim",
  "proof",
  "inputs",
  "expect",
  "leakage",
  "private",
  "require",
  "case",
  "game",
  "on",
  "for",
  "if",
  "else",
  "elif",
  "while",
  "return",
  "test",
  "fn",
  "sbox",
  "zk_tx",
  "protocol",
  "functionality",
  "scenario",
  "theorem",
  "lemma",
  "attack",
  "module",
  "stub",
  "hop",
  "type",
  "algebra",
  "level",
  "import",
  "bench",
  "when",
  "with",
]);

function detectBadges(text: string, contextText = ""): SecurityBadge[] {
  const combined = `${text} ${contextText}`;
  const badges: SecurityBadge[] = [];

  if (/\b(AES_GCM|ChaCha20_Poly1305|aead|seal|enc_aead)\b/i.test(combined)) {
    badges.push({
      kind: "aead",
      label: "AEAD",
      tooltip: "Authenticated encryption (confidentiality + integrity)",
    });
  }

  if (
    /\b(ZKP|SigmaBullets|verify|prove|pi_[A-Za-z0-9_]*|CertVerify|Ed25519|HMAC_SHA256|HMAC|AES_CMAC|sign)\b/.test(
      text
    )
  ) {
    badges.push({
      kind: "zkp",
      label: /\b(ZKP|SigmaBullets|pi_|prove)\b/.test(text) ? "ZKP" : "AUTH",
      tooltip: "Zero-knowledge proof or cryptographic authentication",
    });
  }

  if (/<-\$|\b(rand_bytes|uniform|dh_ephemeral|MLKEM|encaps|keygen)\b/.test(text)) {
    badges.push({
      kind: "sample",
      label: "RAND",
      tooltip: "Fresh randomness / ephemeral key sampling",
    });
  }

  const hasUnauthCipher =
    /\b(AES_CBC|AES_CTR|AES_ECB|AES_CFB|AES_OFB|RC4|DES)\b/.test(combined) ||
    (/\bChaCha20\b/.test(combined) && !/\bChaCha20_Poly1305\b/.test(combined));
  const hasMacOrAead =
    /\b(HMAC|CMAC|Poly1305|GCM|mac|tag|sig|ZKP|verify)\b/i.test(combined);
  if (hasUnauthCipher && !hasMacOrAead) {
    badges.push({
      kind: "unauth",
      label: "NO MAC",
      tooltip: "Caution: unauthenticated cipher mode sent without a MAC/AEAD tag",
    });
  }

  return badges;
}

function truncate(s: string, max: number): string {
  if (s.length <= max) return s;
  return `${s.slice(0, max - 1)}…`;
}

function stripLineComment(line: string): string {
  let inStr = false;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === '"' && line[i - 1] !== "\\") {
      inStr = !inStr;
    } else if (!inStr && line[i] === "/" && line[i + 1] === "/") {
      return line.slice(0, i);
    }
  }
  return line;
}

export function parseDiagram(source: string, fileName: string): DiagramModel {
  const rawLines = source.split("\n");
  const lines = rawLines.map((l) => stripLineComment(l));

  // Quick scan for protocol blocks or message arrows `PartyA -> PartyB:`
  let protocolName = "";
  let assumptionsSummary = "";
  let hasProtocolKeyword = false;
  let hasMessageArrows = false;

  for (const raw of lines) {
    const trimmed = raw.trim();
    const protoMatch = trimmed.match(/^protocol\s+([A-Za-z_][A-Za-z0-9_]*)/);
    if (protoMatch) {
      hasProtocolKeyword = true;
      if (!protocolName) protocolName = protoMatch[1];
    }
    const assumpMatch = trimmed.match(/^(?:assumptions\s*:\s*\[([^\]]+)\]|assuming\s+(.+))/);
    if (assumpMatch && !assumptionsSummary) {
      assumptionsSummary = (assumpMatch[1] ?? assumpMatch[2] ?? "").trim().replace(/;$/, "");
    }
    if (
      !/^(?:hop|stub|fn)\b/.test(trimmed) &&
      /^[A-Za-z_][A-Za-z0-9_]*\s*->\s*[A-Za-z_][A-Za-z0-9_]*\s*:/.test(trimmed)
    ) {
      hasMessageArrows = true;
    }
  }

  if (hasProtocolKeyword || hasMessageArrows) {
    return parseSequenceModel(lines, fileName, protocolName, assumptionsSummary);
  }

  return parseComponentModel(lines, fileName);
}

function parseSequenceModel(
  lines: string[],
  fileName: string,
  protocolName: string,
  assumptionsSummary: string
): SequenceModel {
  const partyList: string[] = [];
  const partySet = new Set<string>();
  const addParty = (name: string) => {
    const clean = name.trim();
    if (!clean || NON_PARTY_KEYWORDS.has(clean) || !/^[A-Za-z_][A-Za-z0-9_]*$/.test(clean)) {
      return;
    }
    if (!partySet.has(clean)) {
      partySet.add(clean);
      partyList.push(clean);
    }
  };

  const events: SeqEvent[] = [];
  let inProtocolScope = !lines.some((l) => /^\s*protocol\b/.test(l));
  let protocolIndent = -1;
  let activeParty: string | null = null;
  let activePartyIndent = -1;
  const recentPartyContext: Record<string, string> = {};

  for (let i = 0; i < lines.length; i++) {
    const lineNum = i + 1;
    const raw = lines[i];
    const trimmed = raw.trim();
    if (!trimmed) continue;

    const indent = raw.search(/\S/);

    // Detect protocol start/end
    if (/^protocol\s+[A-Za-z_]/.test(trimmed)) {
      inProtocolScope = true;
      protocolIndent = indent;
      activeParty = null;
      continue;
    }
    if (
      inProtocolScope &&
      protocolIndent >= 0 &&
      indent <= protocolIndent &&
      /^(?:theorem|lemma|scenario|functionality|fn|test|zk_tx|sbox|attack|bench)\b/.test(
        trimmed
      )
    ) {
      inProtocolScope = false;
      activeParty = null;
      continue;
    }

    // Extract declared parties: `parties: [Client, Server];` or `parties: S, L` or `cohort: [A, B]`
    const partiesMatch = trimmed.match(/^(?:parties|cohort)\s*:\s*\[?([^;\]]+)\]?/);
    if (partiesMatch) {
      const items = partiesMatch[1].split(",");
      for (const item of items) {
        const token = item.trim().split(/\s+/)[0];
        if (token) addParty(token);
      }
      continue;
    }

    if (!inProtocolScope) continue;

    // Skip proof/theorem hop lines if any appear
    if (/^(?:hop|stub|fn)\b/.test(trimmed)) continue;

    // 1. Round / Phase / on_heal divider banners
    const roundMatch = trimmed.match(/^round\s+(.+?)\s*:\s*$/);
    if (roundMatch) {
      activeParty = null;
      events.push({
        kind: "divider",
        dividerType: "round",
        label: `Round ${roundMatch[1].trim()}`,
        line: lineNum,
      });
      continue;
    }

    const phaseMatch = trimmed.match(/^phase\s+(.+?)\s*:\s*$/);
    if (phaseMatch) {
      activeParty = null;
      events.push({
        kind: "divider",
        dividerType: "phase",
        label: `Phase: ${phaseMatch[1].trim()}`,
        line: lineNum,
      });
      continue;
    }

    const healMatch = trimmed.match(/^on_heal\s*\(([^)]*)\)\s*:\s*$/);
    if (healMatch) {
      activeParty = null;
      events.push({
        kind: "divider",
        dividerType: "heal",
        label: `on_heal(${healMatch[1].trim()})`,
        line: lineNum,
      });
      continue;
    }

    // 2. Message arrow: `PartyA -> PartyB: payload`
    const arrowMatch = trimmed.match(
      /^([A-Za-z_][A-Za-z0-9_]*)\s*->\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$/
    );
    if (arrowMatch) {
      const from = arrowMatch[1];
      const to = arrowMatch[2];
      const payload = arrowMatch[3].trim().replace(/;$/, "");
      addParty(from);
      addParty(to);
      activeParty = null;
      const ctx = recentPartyContext[from] ?? "";
      events.push({
        kind: "message",
        from,
        to,
        payload,
        line: lineNum,
        badges: detectBadges(payload, ctx),
      });
      recentPartyContext[from] = "";
      continue;
    }

    // 3. Party-prefixed local action: `L: (C_r, wit) <-$ enc.encrypt_batch(...)`
    const partyActionMatch = trimmed.match(/^([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.*)$/);
    if (partyActionMatch && !NON_PARTY_KEYWORDS.has(partyActionMatch[1])) {
      const party = partyActionMatch[1];
      const rest = partyActionMatch[2].trim();
      addParty(party);
      activeParty = party;
      activePartyIndent = indent;
      if (rest) {
        recentPartyContext[party] = `${recentPartyContext[party] ?? ""} ${rest}`;
        const action = classifyLocalAction(party, rest, lineNum);
        if (action) events.push(action);
      }
      continue;
    }

    // 4. Indented continuation line belonging to activeParty
    if (activeParty && indent > activePartyIndent && !trimmed.startsWith("}")) {
      recentPartyContext[activeParty] = `${recentPartyContext[activeParty] ?? ""} ${trimmed}`;
      const action = classifyLocalAction(activeParty, trimmed, lineNum);
      if (action) events.push(action);
    } else if (indent <= activePartyIndent) {
      activeParty = null;
    }
  }

  // Fallback if protocol header declared parties but no arrows/actions yet
  if (partyList.length === 0) {
    partyList.push("Client", "Server");
  }

  return {
    mode: "sequence",
    title: protocolName || fileName.replace(/\.oven$/, ""),
    subtitle: assumptionsSummary || `${partyList.length} parties`,
    parties: partyList,
    events,
  };
}

function classifyLocalAction(
  party: string,
  text: string,
  line: number
): SeqEvent | null {
  const clean = text.replace(/;$/, "").trim();
  if (!clean || /^log\s*\(/.test(clean)) return null;

  let actionType: "sample" | "verify" | "output" | "compute" = "compute";
  if (/^verify\b/.test(clean)) {
    actionType = "verify";
  } else if (/^output\b/.test(clean)) {
    actionType = "output";
  } else if (/<-\$/.test(clean)) {
    actionType = "sample";
  }

  return {
    kind: "action",
    party,
    actionType,
    text: clean,
    line,
    badges: detectBadges(clean),
  };
}

function parseComponentModel(lines: string[], fileName: string): ComponentModel {
  const imports: ComponentImportNode[] = [];
  const importSeen = new Set<string>();
  const units: ComponentUnitNode[] = [];
  const outputs: ComponentOutputNode[] = [];

  for (let i = 0; i < lines.length; i++) {
    const lineNum = i + 1;
    const trimmed = lines[i].trim();
    if (!trimmed) continue;

    // 1. Imports: `import std.crypto.{AES128, SHA256}` or `import std.hash.SHA256`
    if (/^import\s+/.test(trimmed)) {
      const rest = trimmed.replace(/^import\s+/, "").replace(/;$/, "");
      // Handle comma-separated imports while keeping brace groups together
      const segments = rest.match(/std\.[A-Za-z0-9_.]+\.(?:\{[^}]+\}|[A-Za-z0-9_]+)/g) ?? [];
      for (const seg of segments) {
        const braceMatch = seg.match(/^(std\.[A-Za-z0-9_.]+)\.\{([^}]+)\}$/);
        if (braceMatch) {
          const base = braceMatch[1];
          for (const item of braceMatch[2].split(",")) {
            const name = item.trim();
            if (name && !importSeen.has(name)) {
              importSeen.add(name);
              imports.push({ name, modulePath: `${base}.${name}`, line: lineNum });
            }
          }
        } else {
          const parts = seg.split(".");
          const name = parts[parts.length - 1];
          if (name && !importSeen.has(name)) {
            importSeen.add(name);
            imports.push({ name, modulePath: seg, line: lineNum });
          }
        }
      }
      continue;
    }

    // 2. zk_tx circuits
    const zkMatch = trimmed.match(/^zk_tx\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)/);
    if (zkMatch) {
      const name = zkMatch[1];
      const publicInputs = zkMatch[2]
        .split(",")
        .map((s) => s.trim().split(":")[0].trim())
        .filter(Boolean);
      const privateInputs: string[] = [];
      const constraints: string[] = [];

      let j = i + 1;
      let inRequire = false;
      while (j < lines.length) {
        const sub = lines[j].trim();
        if (!sub) {
          j++;
          continue;
        }
        const subIndent = lines[j].search(/\S/);
        if (subIndent === 0 && !/^private\s*:|^require\s*:/.test(sub)) {
          break;
        }
        const privMatch = sub.match(/^private\s*:\s*\(([^)]*)\)/);
        if (privMatch) {
          inRequire = false;
          for (const p of privMatch[1].split(",")) {
            const pname = p.trim().split(":")[0].trim();
            if (pname) privateInputs.push(pname);
          }
        } else if (/^require\s*:/.test(sub)) {
          inRequire = true;
        } else if (inRequire) {
          constraints.push(sub);
        }
        j++;
      }

      units.push({
        kind: "zk_tx",
        name,
        line: lineNum,
        publicInputs,
        privateInputs,
        constraints,
      });
      continue;
    }

    // 3. Functions
    const fnMatch = trimmed.match(/^fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)(?:\s*->\s*([^:]+))?/);
    if (fnMatch) {
      const params = fnMatch[2]
        .split(",")
        .map((s) => s.trim().split(":")[0].trim())
        .filter(Boolean);
      const ret = fnMatch[3]?.trim() ?? "";
      units.push({
        kind: "fn",
        name: fnMatch[1],
        line: lineNum,
        publicInputs: params,
        privateInputs: [],
        constraints: [],
        signature: ret ? `-> ${ret}` : undefined,
      });
      continue;
    }

    // 4. S-Boxes
    const sboxMatch = trimmed.match(/^sbox\s+([A-Za-z_][A-Za-z0-9_]*)/);
    if (sboxMatch) {
      units.push({
        kind: "sbox",
        name: sboxMatch[1],
        line: lineNum,
        publicInputs: [],
        privateInputs: [],
        constraints: [],
      });
      continue;
    }

    // 5. Tests / Prints / Top-level Asserts
    const testMatch = trimmed.match(/^test\s+"([^"]+)"/);
    if (testMatch) {
      outputs.push({ kind: "test", label: testMatch[1], line: lineNum });
      continue;
    }
    const printMatch = trimmed.match(/^print\s*\((.+)\)\s*;?$/);
    if (printMatch) {
      outputs.push({ kind: "print", label: printMatch[1].trim(), line: lineNum });
      continue;
    }
    const assertMatch = trimmed.match(/^assert\s*\((.+)\)\s*;?$/);
    if (assertMatch && lines[i].search(/\S/) === 0) {
      outputs.push({ kind: "assert", label: assertMatch[1].trim(), line: lineNum });
    }
  }

  // If no explicit `import std.*`, detect known primitives referenced in code
  if (imports.length === 0) {
    const known = [
      "AES_GCM",
      "ChaCha20_Poly1305",
      "AES128",
      "ChaCha20",
      "SHA256",
      "SHA3_256",
      "BLAKE3",
      "HMAC_SHA256",
      "Poseidon2",
      "P256",
      "Ristretto255",
      "BLS12_381",
      "ElGamal",
      "MLKEM",
      "Ed25519",
      "HKDF_Extract",
      "SigmaBullets",
      "Shamir",
    ];
    for (let i = 0; i < lines.length; i++) {
      for (const k of known) {
        if (!importSeen.has(k) && new RegExp(`\\b${k}\\b`).test(lines[i])) {
          importSeen.add(k);
          imports.push({ name: k, modulePath: `builtin.${k}`, line: i + 1 });
        }
      }
    }
  }

  return {
    mode: "component",
    title: fileName.replace(/\.oven$/, ""),
    imports,
    units,
    outputs,
  };
}

function badgeColor(kind: SecurityBadgeKind): { bg: string; stroke: string; text: string } {
  switch (kind) {
    case "aead":
      return { bg: "#1b261e", stroke: "#6f9275", text: "#b8d4bc" };
    case "zkp":
      return { bg: "#231d29", stroke: "#8f759c", text: "#d2c0dc" };
    case "sample":
      return { bg: "#1b232a", stroke: "#6b8aa3", text: "#bcd1e2" };
    case "unauth":
      return { bg: "#292117", stroke: "#b8845a", text: "#e2be9e" };
  }
}

export default function ProtocolFlowDiagram({
  source,
  fileName,
  activeLine,
  onSelectLine,
}: ProtocolFlowDiagramProps) {
  const [zoom, setZoom] = useState<number>(1);
  const [selectedLine, setSelectedLine] = useState<number | null>(null);
  const svgRef = useRef<SVGSVGElement>(null);

  const model = useMemo(() => parseDiagram(source, fileName), [source, fileName]);
  const highlightedLine = selectedLine ?? activeLine ?? null;

  const handleNodeClick = (line: number) => {
    setSelectedLine(line);
    onSelectLine?.(line);
  };

  const handleExportSvg = () => {
    const svgEl = svgRef.current;
    if (!svgEl) return;
    const clone = svgEl.cloneNode(true) as SVGSVGElement;
    clone.setAttribute("xmlns", "http://www.w3.org/2000/svg");
    const serializer = new XMLSerializer();
    const svgText = `<?xml version="1.0" encoding="UTF-8"?>\n${serializer.serializeToString(clone)}`;
    const blob = new Blob([svgText], { type: "image/svg+xml;charset=utf-8" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    const base = fileName.replace(/\.[^.]+$/, "");
    a.href = url;
    a.download = `${base}_diagram.svg`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  };

  const summaryText = useMemo(() => {
    if (model.mode === "sequence") {
      const msgCount = model.events.filter((e) => e.kind === "message").length;
      return `${model.parties.length} parties · ${msgCount} msgs`;
    }
    return `${model.imports.length} primitives · ${model.units.length} units`;
  }, [model]);

  return (
    <div className="diagram-shell">
      <div className="diagram-toolbar">
        <div className="diagram-toolbar-left">
          <span className={`diagram-mode-badge ${model.mode}`}>
            {model.mode === "sequence" ? "Sequence Diagram" : "Component Flow"}
          </span>
          <span className="diagram-summary">{summaryText}</span>
        </div>
        <div className="diagram-toolbar-right">
          <div className="zoom-group" role="group" aria-label="Zoom controls">
            <button
              type="button"
              className="diagram-btn"
              title="Zoom out"
              onClick={() => setZoom((z) => Math.max(0.5, Math.round((z - 0.15) * 100) / 100))}
            >
              −
            </button>
            <button
              type="button"
              className="diagram-btn zoom-readout"
              title="Reset zoom to 100%"
              onClick={() => setZoom(1)}
            >
              {Math.round(zoom * 100)}%
            </button>
            <button
              type="button"
              className="diagram-btn"
              title="Zoom in"
              onClick={() => setZoom((z) => Math.min(1.8, Math.round((z + 0.15) * 100) / 100))}
            >
              +
            </button>
          </div>
          <button
            type="button"
            className="diagram-btn export-btn"
            title="Download diagram as SVG"
            onClick={handleExportSvg}
          >
            Export SVG
          </button>
        </div>
      </div>

      <div className="diagram-canvas">
        <div
          className="diagram-zoom-stage"
          style={{
            transform: `scale(${zoom})`,
            transformOrigin: "top left",
          }}
        >
          {model.mode === "sequence" ? (
            <SequenceSvg
              model={model}
              svgRef={svgRef}
              highlightedLine={highlightedLine}
              onSelectLine={handleNodeClick}
            />
          ) : (
            <ComponentSvg
              model={model}
              svgRef={svgRef}
              highlightedLine={highlightedLine}
              onSelectLine={handleNodeClick}
            />
          )}
        </div>
      </div>

      <div className="diagram-legend">
        {model.mode === "sequence" ? (
          <>
            <span className="legend-item">
              <span className="legend-dot aead" /> AEAD
            </span>
            <span className="legend-item">
              <span className="legend-dot zkp" /> ZKP / Verify
            </span>
            <span className="legend-item">
              <span className="legend-dot sample" /> Sample (&lt;-$)
            </span>
            <span className="legend-item">
              <span className="legend-dot unauth" /> Unauth Caution
            </span>
            <span className="legend-hint">Click any node to jump to line</span>
          </>
        ) : (
          <>
            <span className="legend-item">
              <span className="legend-dot sample" /> Stdlib Primitives
            </span>
            <span className="legend-item">
              <span className="legend-dot zkp" /> fn / sbox / zk_tx
            </span>
            <span className="legend-item">
              <span className="legend-dot aead" /> Tests &amp; Outputs
            </span>
            <span className="legend-hint">Click any block to jump to line</span>
          </>
        )}
      </div>
    </div>
  );
}

function SequenceSvg({
  model,
  svgRef,
  highlightedLine,
  onSelectLine,
}: {
  model: SequenceModel;
  svgRef: React.RefObject<SVGSVGElement>;
  highlightedLine: number | null;
  onSelectLine: (line: number) => void;
}) {
  const colSpacing = model.parties.length <= 2 ? 230 : model.parties.length === 3 ? 210 : 205;
  const sideMargin = 115;
  const width = Math.max(
    420,
    sideMargin * 2 + Math.max(1, model.parties.length - 1) * colSpacing
  );

  const partyX = (party: string): number => {
    const idx = model.parties.indexOf(party);
    if (idx < 0) return sideMargin;
    if (model.parties.length === 1) return width / 2;
    return sideMargin + idx * colSpacing;
  };

  // Compute Y positions for each event
  let yCursor = 94;
  const laidOut = model.events.map((ev) => {
    const y = yCursor;
    if (ev.kind === "divider") {
      yCursor += 38;
    } else if (ev.kind === "message") {
      yCursor += ev.badges.length > 0 ? 58 : 48;
    } else {
      yCursor += 40;
    }
    return { ev, y };
  });

  const height = Math.max(240, yCursor + 36);

  return (
    <svg
      ref={svgRef}
      width={width}
      height={height}
      viewBox={`0 0 ${width} ${height}`}
      className="diagram-svg"
      role="img"
      aria-label={`Protocol sequence diagram for ${model.title}`}
    >
      <defs>
        <marker
          id="oven-arrow-right"
          viewBox="0 0 10 10"
          refX="9"
          refY="5"
          markerWidth="7"
          markerHeight="7"
          orient="auto"
        >
          <path d="M 0 1 L 10 5 L 0 9 z" fill="#f59e0b" />
        </marker>
        <marker
          id="oven-arrow-selected"
          viewBox="0 0 10 10"
          refX="9"
          refY="5"
          markerWidth="7"
          markerHeight="7"
          orient="auto"
        >
          <path d="M 0 1 L 10 5 L 0 9 z" fill="#38bdf8" />
        </marker>
      </defs>

      {/* Canvas background */}
      <rect x="0" y="0" width={width} height={height} rx="8" fill="#161514" />

      {/* Title Header */}
      <text
        x="16"
        y="22"
        fill="#ebe7e0"
        fontSize="12"
        fontWeight="700"
        fontFamily="Inter, sans-serif"
      >
        {truncate(model.title, 34)}
      </text>
      <text
        x={width - 16}
        y="22"
        textAnchor="end"
        fill="#8a857e"
        fontSize="10"
        fontFamily="JetBrains Mono, monospace"
      >
        {truncate(model.subtitle, Math.max(40, Math.floor((width - 260) / 6.2)))}
      </text>

      {/* Party Swimlanes & Lifelines */}
      {model.parties.map((party, idx) => {
        const cx = partyX(party);
        const palette = PARTY_COLORS[idx % PARTY_COLORS.length];
        const boxW = Math.max(82, Math.min(130, party.length * 9 + 28));
        return (
          <g key={party}>
            <line
              x1={cx}
              y1={72}
              x2={cx}
              y2={height - 18}
              stroke={palette.stroke}
              strokeOpacity="0.35"
              strokeWidth="1.5"
              strokeDasharray="4 4"
            />
            <rect
              x={cx - boxW / 2}
              y={38}
              width={boxW}
              height={32}
              rx="7"
              fill={palette.fill}
              stroke={palette.stroke}
              strokeWidth="1.4"
            />
            <text
              x={cx}
              y={58}
              textAnchor="middle"
              fill={palette.text}
              fontSize="12"
              fontWeight="700"
              fontFamily="JetBrains Mono, monospace"
            >
              {party}
            </text>
          </g>
        );
      })}

      {/* Empty protocol hint */}
      {laidOut.length === 0 && (
        <text
          x={width / 2}
          y={145}
          textAnchor="middle"
          fill="#6c768d"
          fontSize="11.5"
          fontFamily="Inter, sans-serif"
        >
          Add `round 1:` and `PartyA -&gt; PartyB: msg` lines to visualize message flows
        </text>
      )}

      {/* Events */}
      {laidOut.map(({ ev, y }, idx) => {
        const isSelected = highlightedLine === ev.line;

        if (ev.kind === "divider") {
          const stroke =
            ev.dividerType === "round"
              ? "#9c7c5c"
              : ev.dividerType === "phase"
                ? "#6f8ca8"
                : "#75947a";
          const fill =
            ev.dividerType === "round"
              ? "#221e1a"
              : ev.dividerType === "phase"
                ? "#1b2026"
                : "#1b221d";
          return (
            <g
              key={`div-${ev.line}-${idx}`}
              className="diagram-clickable"
              onClick={() => onSelectLine(ev.line)}
            >
              <line
                x1={16}
                y1={y + 12}
                x2={width - 16}
                y2={y + 12}
                stroke={stroke}
                strokeOpacity="0.4"
                strokeWidth="1"
              />
              <rect
                x={width / 2 - 96}
                y={y}
                width={192}
                height={24}
                rx="12"
                fill={isSelected ? "#2a2622" : fill}
                stroke={isSelected ? "#d4a373" : stroke}
                strokeWidth={isSelected ? "1.6" : "1"}
              />
              <text
                x={width / 2}
                y={y + 15.5}
                textAnchor="middle"
                fill="#e8e4dc"
                fontSize="10.5"
                fontWeight="600"
                fontFamily="JetBrains Mono, monospace"
              >
                {truncate(ev.label, 28)}
              </text>
            </g>
          );
        }

        if (ev.kind === "message") {
          const x1 = partyX(ev.from);
          const x2 = partyX(ev.to);
          const dir = x2 >= x1 ? 1 : -1;
          const headLen = 9;
          const shaftEndX = x2 - dir * headLen;
          const midX = (x1 + x2) / 2;
          const labelText = truncate(ev.payload, 38);
          const pillW = Math.min(Math.abs(x2 - x1) + 40, Math.max(88, labelText.length * 6.5 + 22));
          const arrowY = y + 26;
          const arrowColor = isSelected ? "#d4a373" : "#b8b2a6";
          const shownBadges = ev.badges.slice(0, 3);
          const totalBadgesW =
            shownBadges.length > 0 ? shownBadges.length * 50 + (shownBadges.length - 1) * 6 : 0;

          return (
            <g
              key={`msg-${ev.line}-${idx}`}
              className="diagram-clickable"
              onClick={() => onSelectLine(ev.line)}
            >
              <title>{`Line ${ev.line}: ${ev.from} -> ${ev.to}: ${ev.payload}`}</title>
              {/* Invisible hit target for easy clicking */}
              <rect
                x={Math.min(x1, x2) - 10}
                y={y - 2}
                width={Math.abs(x2 - x1) + 20}
                height={42}
                fill="none" pointerEvents="all"
              />
              {/* Payload pill */}
              <rect
                x={midX - pillW / 2}
                y={y + 1}
                width={pillW}
                height={20}
                rx="5"
                fill={isSelected ? "#2a2520" : "#1f1e1c"}
                stroke={isSelected ? "#d4a373" : "#3a3733"}
                strokeWidth={isSelected ? "1.5" : "1"}
              />
              <text
                x={midX}
                y={y + 14.5}
                textAnchor="middle"
                fill="#e8e4dc"
                fontSize="10.5"
                fontFamily="JetBrains Mono, monospace"
              >
                {labelText}
              </text>

              {/* Origin anchor dot flush on sender lifeline */}
              <circle cx={x1} cy={arrowY} r={3} fill={arrowColor} />

              {/* Exact directional shaft + polygon arrowhead touching receiver lifeline */}
              <line
                x1={x1}
                y1={arrowY}
                x2={shaftEndX}
                y2={arrowY}
                stroke={arrowColor}
                strokeWidth={isSelected ? "2.2" : "1.6"}
              />
              <polygon
                points={`${x2},${arrowY} ${x2 - dir * headLen},${arrowY - 4.5} ${x2 - dir * headLen},${arrowY + 4.5}`}
                fill={arrowColor}
              />

              {/* Security Badges centered below arrow */}
              {shownBadges.length > 0 && (
                <g transform={`translate(${midX - totalBadgesW / 2}, ${arrowY + 6})`}>
                  {shownBadges.map((b, bIdx) => {
                    const colors = badgeColor(b.kind);
                    return (
                      <g key={`${b.kind}-${bIdx}`} transform={`translate(${bIdx * 56}, 0)`}>
                        <title>{b.tooltip}</title>
                        <rect
                          x={0}
                          y={0}
                          width={50}
                          height={15}
                          rx="7.5"
                          fill={colors.bg}
                          stroke={colors.stroke}
                          strokeWidth="0.9"
                        />
                        <text
                          x={25}
                          y={10.5}
                          textAnchor="middle"
                          fill={colors.text}
                          fontSize="8.5"
                          fontWeight="700"
                          fontFamily="Inter, sans-serif"
                        >
                          {b.label}
                        </text>
                      </g>
                    );
                  })}
                </g>
              )}
            </g>
          );
        }

        // Local party action box
        const cx = partyX(ev.party);
        const display = truncate(ev.text, 24);
        const boxW = Math.min(184, Math.max(96, display.length * 6.2 + 34));
        const actionStroke =
          ev.actionType === "verify"
            ? "#6f9275"
            : ev.actionType === "sample"
              ? "#6b8aa3"
              : ev.actionType === "output"
                ? "#8f759c"
                : "#4a4742";
        const actionBg =
          ev.actionType === "verify"
            ? "#1a231c"
            : ev.actionType === "sample"
              ? "#1a2026"
              : ev.actionType === "output"
                ? "#211c24"
                : "#1e1d1b";
        const tag =
          ev.actionType === "verify"
            ? "CHK"
            : ev.actionType === "sample"
              ? "RNG"
              : ev.actionType === "output"
                ? "OUT"
                : "OP";

        return (
          <g
            key={`act-${ev.line}-${idx}`}
            className="diagram-clickable"
            onClick={() => onSelectLine(ev.line)}
          >
            <title>{`Line ${ev.line} (${ev.party}): ${ev.text}`}</title>
            <rect
              x={cx - boxW / 2}
              y={y}
              width={boxW}
              height={28}
              rx="6"
              fill={isSelected ? "#1d2b44" : actionBg}
              stroke={isSelected ? "#38bdf8" : actionStroke}
              strokeWidth={isSelected ? "1.6" : "1.1"}
            />
            <rect
              x={cx - boxW / 2 + 4}
              y={y + 6}
              width={26}
              height={16}
              rx="4"
              fill={actionStroke}
              fillOpacity="0.22"
            />
            <text
              x={cx - boxW / 2 + 17}
              y={y + 17}
              textAnchor="middle"
              fill="#e6eaf2"
              fontSize="8"
              fontWeight="700"
              fontFamily="Inter, sans-serif"
            >
              {tag}
            </text>
            <text
              x={cx - boxW / 2 + 35}
              y={y + 17.5}
              fill="#dbe2f0"
              fontSize="9.8"
              fontFamily="JetBrains Mono, monospace"
            >
              {display}
            </text>
          </g>
        );
      })}
    </svg>
  );
}

function ComponentSvg({
  model,
  svgRef,
  highlightedLine,
  onSelectLine,
}: {
  model: ComponentModel;
  svgRef: React.RefObject<SVGSVGElement>;
  highlightedLine: number | null;
  onSelectLine: (line: number) => void;
}) {
  const width = 448;
  const padX = 18;
  const innerW = width - padX * 2;

  let y = 44;

  // Layer 1: Primitives
  const primStartY = y;
  const primCols = 3;
  const primCellW = (innerW - (primCols - 1) * 8) / primCols;
  const primRows = Math.max(1, Math.ceil(model.imports.length / primCols));
  const primBoxH = primRows * 36 + 26;
  y += primBoxH + 28;

  // Layer 2: Units (fn / sbox / zk_tx)
  const unitStartY = y;
  const unitHeights = model.units.map((u) => {
    if (u.kind === "zk_tx") {
      return 64 + Math.min(3, u.constraints.length) * 14;
    }
    return 44;
  });
  const totalUnitsH =
    model.units.length === 0
      ? 54
      : unitHeights.reduce((acc, h) => acc + h + 8, 22);
  y += totalUnitsH + 28;

  // Layer 3: Outputs / Tests
  const outStartY = y;
  const shownOutputs = model.outputs.slice(0, 6);
  const outBoxH =
    shownOutputs.length === 0 ? 50 : shownOutputs.length * 28 + 26;
  const height = Math.max(280, outStartY + outBoxH + 22);

  let unitCursorY = unitStartY + 22;

  return (
    <svg
      ref={svgRef}
      width={width}
      height={height}
      viewBox={`0 0 ${width} ${height}`}
      className="diagram-svg"
      role="img"
      aria-label={`Component dataflow diagram for ${model.title}`}
    >
      <defs>
        <marker
          id="comp-arrow"
          viewBox="0 0 10 10"
          refX="8"
          refY="5"
          markerWidth="6"
          markerHeight="6"
          orient="auto"
        >
          <path d="M 0 1 L 10 5 L 0 9 z" fill="#64748b" />
        </marker>
      </defs>

      <rect x="0" y="0" width={width} height={height} rx="8" fill="#0f1117" />

      <text
        x="18"
        y="24"
        fill="#e6eaf2"
        fontSize="12"
        fontWeight="700"
        fontFamily="Inter, sans-serif"
      >
        {truncate(model.title, 36)}
      </text>
      <text
        x={width - 18}
        y="24"
        textAnchor="end"
        fill="#6c768d"
        fontSize="10"
        fontFamily="JetBrains Mono, monospace"
      >
        Dataflow Architecture
      </text>

      {/* Layer 1 Container: Imported Stdlib Primitives */}
      <rect
        x={padX}
        y={primStartY}
        width={innerW}
        height={primBoxH}
        rx="8"
        fill="#151924"
        stroke="#273046"
        strokeWidth="1"
      />
      <text
        x={padX + 10}
        y={primStartY + 15}
        fill="#67e8f9"
        fontSize="9.5"
        fontWeight="700"
        fontFamily="Inter, sans-serif"
      >
        1. IMPORTED STDLIB PRIMITIVES
      </text>
      {model.imports.length === 0 ? (
        <text
          x={padX + 12}
          y={primStartY + 40}
          fill="#6c768d"
          fontSize="10.5"
          fontFamily="Inter, sans-serif"
        >
          No stdlib primitives imported yet — pick one from the Stdlib sidebar!
        </text>
      ) : (
        model.imports.map((imp, idx) => {
          const col = idx % primCols;
          const row = Math.floor(idx / primCols);
          const x = padX + 8 + col * (primCellW + 6);
          const cy = primStartY + 24 + row * 34;
          const isSelected = highlightedLine === imp.line;
          return (
            <g
              key={`${imp.name}-${idx}`}
              className="diagram-clickable"
              onClick={() => onSelectLine(imp.line)}
            >
              <title>{`Line ${imp.line}: ${imp.modulePath}`}</title>
              <rect
                x={x}
                y={cy}
                width={primCellW - 6}
                height={28}
                rx="6"
                fill={isSelected ? "#1d2b44" : "#10242e"}
                stroke={isSelected ? "#38bdf8" : "#0891b2"}
                strokeWidth={isSelected ? "1.5" : "1"}
              />
              <text
                x={x + (primCellW - 6) / 2}
                y={cy + 17.5}
                textAnchor="middle"
                fill="#e6eaf2"
                fontSize="10.5"
                fontWeight="600"
                fontFamily="JetBrains Mono, monospace"
              >
                {truncate(imp.name, 16)}
              </text>
            </g>
          );
        })
      )}

      {/* Connector 1 -> 2 */}
      <line
        x1={width / 2}
        y1={primStartY + primBoxH}
        x2={width / 2}
        y2={unitStartY - 2}
        stroke="#64748b"
        strokeWidth="1.6"
        markerEnd="url(#comp-arrow)"
      />

      {/* Layer 2 Container: Functions / S-Boxes / zk_tx Circuits */}
      <rect
        x={padX}
        y={unitStartY}
        width={innerW}
        height={totalUnitsH}
        rx="8"
        fill="#151924"
        stroke="#273046"
        strokeWidth="1"
      />
      <text
        x={padX + 10}
        y={unitStartY + 15}
        fill="#c084fc"
        fontSize="9.5"
        fontWeight="700"
        fontFamily="Inter, sans-serif"
      >
        2. FUNCTIONS / S-BOXES / ZK_TX CIRCUITS
      </text>

      {model.units.length === 0 ? (
        <text
          x={padX + 12}
          y={unitStartY + 38}
          fill="#6c768d"
          fontSize="10.5"
          fontFamily="Inter, sans-serif"
        >
          Top-level script (no fn / sbox / zk_tx declarations)
        </text>
      ) : (
        model.units.map((u, idx) => {
          const h = unitHeights[idx];
          const cy = unitCursorY;
          unitCursorY += h + 8;
          const isSelected = highlightedLine === u.line;
          const stroke =
            u.kind === "zk_tx" ? "#a855f7" : u.kind === "sbox" ? "#f59e0b" : "#3b82f6";

          return (
            <g
              key={`${u.name}-${u.line}-${idx}`}
              className="diagram-clickable"
              onClick={() => onSelectLine(u.line)}
            >
              <title>{`Line ${u.line}: ${u.kind} ${u.name}`}</title>
              <rect
                x={padX + 8}
                y={cy}
                width={innerW - 16}
                height={h}
                rx="6"
                fill={isSelected ? "#1d2b44" : "#1a2030"}
                stroke={isSelected ? "#38bdf8" : stroke}
                strokeWidth={isSelected ? "1.6" : "1.1"}
              />
              <text
                x={padX + 18}
                y={cy + 17}
                fill="#e6eaf2"
                fontSize="11"
                fontWeight="700"
                fontFamily="JetBrains Mono, monospace"
              >
                {u.kind} {u.name} {u.signature ?? ""}
              </text>

              {u.kind === "zk_tx" ? (
                <>
                  <text
                    x={padX + 18}
                    y={cy + 33}
                    fill="#60a5fa"
                    fontSize="9.5"
                    fontFamily="JetBrains Mono, monospace"
                  >
                    pub: ({truncate(u.publicInputs.join(", "), 44)})
                  </text>
                  <text
                    x={padX + 18}
                    y={cy + 47}
                    fill="#f59e0b"
                    fontSize="9.5"
                    fontFamily="JetBrains Mono, monospace"
                  >
                    priv: ({truncate(u.privateInputs.join(", "), 42)})
                  </text>
                  {u.constraints.slice(0, 3).map((c, cIdx) => (
                    <text
                      key={cIdx}
                      x={padX + 24}
                      y={cy + 62 + cIdx * 14}
                      fill="#98a2b8"
                      fontSize="9"
                      fontFamily="JetBrains Mono, monospace"
                    >
                      req: {truncate(c, 48)}
                    </text>
                  ))}
                </>
              ) : (
                <text
                  x={padX + 18}
                  y={cy + 33}
                  fill="#98a2b8"
                  fontSize="9.5"
                  fontFamily="JetBrains Mono, monospace"
                >
                  inputs: ({truncate(u.publicInputs.join(", ") || "none", 46)})
                </text>
              )}
            </g>
          );
        })
      )}

      {/* Connector 2 -> 3 */}
      <line
        x1={width / 2}
        y1={unitStartY + totalUnitsH}
        x2={width / 2}
        y2={outStartY - 2}
        stroke="#64748b"
        strokeWidth="1.6"
        markerEnd="url(#comp-arrow)"
      />

      {/* Layer 3 Container: Tests / Outputs */}
      <rect
        x={padX}
        y={outStartY}
        width={innerW}
        height={outBoxH}
        rx="8"
        fill="#151924"
        stroke="#273046"
        strokeWidth="1"
      />
      <text
        x={padX + 10}
        y={outStartY + 15}
        fill="#4ade80"
        fontSize="9.5"
        fontWeight="700"
        fontFamily="Inter, sans-serif"
      >
        3. TESTS / ASSERTIONS / OUTPUTS
      </text>

      {shownOutputs.length === 0 ? (
        <text
          x={padX + 12}
          y={outStartY + 36}
          fill="#6c768d"
          fontSize="10.5"
          fontFamily="Inter, sans-serif"
        >
          No tests or outputs declared yet
        </text>
      ) : (
        shownOutputs.map((o, idx) => {
          const cy = outStartY + 24 + idx * 28;
          const isSelected = highlightedLine === o.line;
          return (
            <g
              key={`${o.kind}-${o.line}-${idx}`}
              className="diagram-clickable"
              onClick={() => onSelectLine(o.line)}
            >
              <title>{`Line ${o.line}: ${o.kind} ${o.label}`}</title>
              <rect
                x={padX + 8}
                y={cy}
                width={innerW - 16}
                height={22}
                rx="5"
                fill={isSelected ? "#1d2b44" : "#12261c"}
                stroke={isSelected ? "#38bdf8" : "#22c55e"}
                strokeOpacity="0.65"
                strokeWidth={isSelected ? "1.5" : "1"}
              />
              <text
                x={padX + 16}
                y={cy + 14.5}
                fill="#4ade80"
                fontSize="9.5"
                fontWeight="700"
                fontFamily="JetBrains Mono, monospace"
              >
                {o.kind.toUpperCase()}
              </text>
              <text
                x={padX + 68}
                y={cy + 14.5}
                fill="#dbe2f0"
                fontSize="9.8"
                fontFamily="JetBrains Mono, monospace"
              >
                {truncate(o.label, 42)}
              </text>
            </g>
          );
        })
      )}
    </svg>
  );
}
