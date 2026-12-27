import { useMemo, useState } from "react";

export interface ComposerMessage {
  id: string;
  from: string;
  to: string;
  payload: string;
  /** 1-indexed line number in `.oven` source */
  line: number;
  indent: string;
  trailingComment: string;
}

export interface ComposerRound {
  id: string;
  keyword: "round" | "phase";
  label: string;
  /** 1-indexed line number of the `round ...:` or `phase ...:` header (0 if synthetic implicit round) */
  headerLine: number;
  /** 0-indexed exclusive end line of this round block */
  endLineExclusive: number;
  headerIndent: string;
  bodyIndent: string;
  messages: ComposerMessage[];
}

export interface ComposerModel {
  hasProtocol: boolean;
  protocolName: string;
  /** 0-indexed line of `protocol ...` declaration (-1 if none) */
  protocolStartLine: number;
  /** 0-indexed line of the `:` closing the protocol header */
  protocolHeaderEndLine: number;
  /** 0-indexed exclusive end line of the protocol body (before trailing theorem/test/fn blocks) */
  protocolEndLine: number;
  protocolIndent: string;
  /** 0-indexed line of `parties: [...]` (-1 if absent) */
  partiesLine: number;
  partiesIndent: string;
  parties: string[];
  rounds: ComposerRound[];
}

export interface ProtocolNodeComposerProps {
  source: string;
  fileName: string;
  onChangeSource: (nextSource: string) => void;
  onSelectLine?: (lineNumber: number) => void;
}

const NON_PARTY_WORDS = new Set([
  "round",
  "phase",
  "on_heal",
  "state",
  "parties",
  "cohort",
  "assuming",
  "assumptions",
  "requires",
  "threat",
  "oracles",
  "realizes",
  "bound",
  "claim",
  "proof",
  "theorem",
  "lemma",
  "scenario",
  "functionality",
  "fn",
  "test",
  "zk_tx",
  "sbox",
  "attack",
  "bench",
  "hop",
  "stub",
  "level",
  "import",
]);

const EDITORIAL_PARTY_PALETTE = [
  { bg: "#221d18", border: "#9e734e", text: "#dfc4a8" },
  { bg: "#192028", border: "#66829d", text: "#c4d4e3" },
  { bg: "#1a221c", border: "#6b8b70", text: "#c3d8c6" },
  { bg: "#201c25", border: "#8c7297", text: "#d4c3dc" },
  { bg: "#22201a", border: "#9a8c6c", text: "#dcd2be" },
  { bg: "#241b1d", border: "#9e6f74", text: "#dec1c4" },
];

function splitComment(line: string): { code: string; comment: string } {
  let inStr = false;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === '"' && line[i - 1] !== "\\") {
      inStr = !inStr;
    } else if (!inStr && line[i] === "/" && line[i + 1] === "/") {
      return { code: line.slice(0, i), comment: line.slice(i) };
    }
  }
  return { code: line, comment: "" };
}

function leadingWhitespace(line: string): string {
  const m = line.match(/^(\s*)/);
  return m ? m[1] : "";
}

function sanitizeIdent(raw: string): string {
  const cleaned = raw.trim().replace(/[^A-Za-z0-9_]/g, "");
  if (!cleaned) return "";
  return /^[0-9]/.test(cleaned) ? `P_${cleaned}` : cleaned;
}

/**
 * Parse the `.oven` source into an exact span-aware ComposerModel so edits can
 * splice targeted lines while preserving comments, `level`, `import`s, local
 * party computations, and trailing `theorem`/`test` blocks byte-for-byte.
 */
export function parseComposerModel(source: string): ComposerModel {
  const lines = source.split("\n");
  let protocolStartLine = -1;
  let protocolHeaderEndLine = -1;
  let protocolEndLine = lines.length;
  let protocolName = "";
  let protocolIndent = "";
  let protocolIndentLen = -1;

  for (let i = 0; i < lines.length; i++) {
    const { code } = splitComment(lines[i]);
    const trimmed = code.trim();
    if (!trimmed) continue;
    const indentStr = leadingWhitespace(lines[i]);
    const indentLen = indentStr.length;

    if (protocolStartLine < 0) {
      const pm = trimmed.match(/^protocol\s+([A-Za-z_][A-Za-z0-9_]*)/);
      if (pm) {
        protocolStartLine = i;
        protocolName = pm[1];
        protocolIndent = indentStr;
        protocolIndentLen = indentLen;
        if (trimmed.endsWith(":")) {
          protocolHeaderEndLine = i;
        }
      }
    } else {
      if (protocolHeaderEndLine < 0 && trimmed.endsWith(":")) {
        protocolHeaderEndLine = i;
        continue;
      }
      if (
        indentLen <= protocolIndentLen &&
        /^(?:theorem|lemma|scenario|functionality|fn|test|zk_tx|sbox|attack|bench|protocol|property|refine|check_bound)\b/.test(
          trimmed
        )
      ) {
        protocolEndLine = i;
        break;
      }
    }
  }

  // Trim trailing blank lines from protocolEndLine so inserted rounds land neatly before trailing sections
  if (protocolStartLine >= 0) {
    while (
      protocolEndLine > protocolStartLine + 1 &&
      lines[protocolEndLine - 1].trim() === ""
    ) {
      protocolEndLine--;
    }
    if (protocolHeaderEndLine < 0) {
      protocolHeaderEndLine = protocolStartLine;
    }
  }

  const parties: string[] = [];
  const partySet = new Set<string>();
  const addParty = (name: string) => {
    const clean = name.trim();
    if (
      !clean ||
      NON_PARTY_WORDS.has(clean) ||
      !/^[A-Za-z_][A-Za-z0-9_]*$/.test(clean)
    ) {
      return;
    }
    if (!partySet.has(clean)) {
      partySet.add(clean);
      parties.push(clean);
    }
  };

  let partiesLine = -1;
  let partiesIndent = `${protocolIndent}  `;
  const rounds: ComposerRound[] = [];
  let currentRound: ComposerRound | null = null;

  const scanStart = protocolStartLine >= 0 ? protocolStartLine : 0;
  const scanEnd = protocolStartLine >= 0 ? protocolEndLine : lines.length;

  for (let i = scanStart; i < scanEnd; i++) {
    const { code, comment } = splitComment(lines[i]);
    const trimmed = code.trim();
    if (!trimmed) continue;
    const indentStr = leadingWhitespace(lines[i]);

    const pMatch = trimmed.match(/^(?:parties|cohort)\s*:\s*\[?([^;\]]+)\]?/);
    if (pMatch) {
      partiesLine = i;
      partiesIndent = indentStr;
      for (const item of pMatch[1].split(",")) {
        const tok = item.trim().split(/\s+/)[0];
        if (tok) addParty(tok);
      }
      continue;
    }

    const rMatch = trimmed.match(/^(round|phase)\s+(.+?)\s*:\s*$/);
    if (rMatch) {
      if (currentRound) {
        currentRound.endLineExclusive = i;
        while (
          currentRound.endLineExclusive > currentRound.headerLine &&
          lines[currentRound.endLineExclusive - 1].trim() === ""
        ) {
          currentRound.endLineExclusive--;
        }
      }
      currentRound = {
        id: `r-${i + 1}`,
        keyword: rMatch[1] as "round" | "phase",
        label: rMatch[2].trim(),
        headerLine: i + 1,
        endLineExclusive: scanEnd,
        headerIndent: indentStr,
        bodyIndent: `${indentStr}  `,
        messages: [],
      };
      rounds.push(currentRound);
      continue;
    }

    if (/^(?:hop|stub|fn)\b/.test(trimmed)) continue;

    const arrowMatch = trimmed.match(
      /^([A-Za-z_][A-Za-z0-9_]*)\s*->\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$/
    );
    if (arrowMatch) {
      const from = arrowMatch[1];
      const to = arrowMatch[2];
      const payload = arrowMatch[3].trim().replace(/;$/, "");
      addParty(from);
      addParty(to);
      if (!currentRound) {
        currentRound = {
          id: "r-implicit",
          keyword: "round",
          label: "1",
          headerLine: 0,
          endLineExclusive: scanEnd,
          headerIndent: `${protocolIndent}  `,
          bodyIndent: indentStr || `${protocolIndent}    `,
          messages: [],
        };
        rounds.push(currentRound);
      } else if (currentRound.messages.length === 0) {
        currentRound.bodyIndent = indentStr;
      }
      currentRound.messages.push({
        id: `m-${i + 1}`,
        from,
        to,
        payload,
        line: i + 1,
        indent: indentStr,
        trailingComment: comment,
      });
    }
  }

  if (currentRound) {
    currentRound.endLineExclusive = scanEnd;
    while (
      currentRound.endLineExclusive > Math.max(1, currentRound.headerLine) &&
      lines[currentRound.endLineExclusive - 1].trim() === ""
    ) {
      currentRound.endLineExclusive--;
    }
  }

  return {
    hasProtocol: protocolStartLine >= 0,
    protocolName: protocolName || "Protocol",
    protocolStartLine,
    protocolHeaderEndLine,
    protocolEndLine,
    protocolIndent,
    partiesLine,
    partiesIndent,
    parties,
    rounds,
  };
}

/**
 * Add a party to the protocol's `parties: [...]` line via targeted span splicing,
 * preserving all comments, `level`, `import`s, and non-protocol code.
 */
export function addPartyToSource(source: string, rawPartyName: string): string {
  const party = sanitizeIdent(rawPartyName);
  if (!party) return source;

  const model = parseComposerModel(source);
  if (model.parties.includes(party)) return source;

  const lines = source.split("\n");
  if (!model.hasProtocol) {
    const suffix = source.endsWith("\n") ? "" : "\n";
    return `${source}${suffix}\nprotocol ComposedProtocol:\n  parties: [${party}]\n\n  round 1:\n`;
  }

  if (model.partiesLine >= 0) {
    const orig = lines[model.partiesLine];
    const { code, comment } = splitComment(orig);
    const nextParties = [...model.parties, party];
    const usesBrackets = code.includes("[");
    const hasSemi = code.trimEnd().endsWith(";");
    const keywordMatch = code.trim().match(/^(parties|cohort)/);
    const kw = keywordMatch ? keywordMatch[1] : "parties";
    const listStr = usesBrackets
      ? `[${nextParties.join(", ")}]`
      : nextParties.join(", ");
    const semiStr = hasSemi ? ";" : "";
    const commentPad = comment ? `  ${comment}` : "";
    lines[model.partiesLine] = `${model.partiesIndent}${kw}: ${listStr}${semiStr}${commentPad}`;
    return lines.join("\n");
  }

  const insertAt = model.protocolHeaderEndLine + 1;
  const nextParties = [...model.parties, party];
  lines.splice(insertAt, 0, `${model.protocolIndent}  parties: [${nextParties.join(", ")}]`);
  return lines.join("\n");
}

/**
 * Add a new `round <label>:` (or `phase <label>:`) block inside the protocol body
 * before any trailing `theorem`/`test` code, preserving all surrounding code byte-for-byte.
 */
export function addRoundToSource(
  source: string,
  rawLabel: string,
  keyword: "round" | "phase" = "round"
): string {
  const label = rawLabel.trim();
  if (!label) return source;

  const model = parseComposerModel(source);
  const lines = source.split("\n");

  if (!model.hasProtocol) {
    const suffix = source.endsWith("\n") ? "" : "\n";
    return `${source}${suffix}\nprotocol ComposedProtocol:\n  parties: [Client, Server]\n\n  ${keyword} ${label}:\n`;
  }

  const roundIndent =
    model.rounds.length > 0 && model.rounds[0].headerLine > 0
      ? model.rounds[0].headerIndent
      : `${model.protocolIndent}  `;
  const insertAt = model.protocolEndLine;
  const needsBlank =
    insertAt > 0 && lines[insertAt - 1].trim() !== "";
  const toInsert = needsBlank
    ? ["", `${roundIndent}${keyword} ${label}:`]
    : [`${roundIndent}${keyword} ${label}:`];
  lines.splice(insertAt, 0, ...toInsert);
  return lines.join("\n");
}

/**
 * Add a message arrow (`Sender -> Receiver: payload`) inside the given round index,
 * automatically adding missing parties and preserving all non-protocol code.
 */
export function addMessageToSource(
  source: string,
  roundIndex: number,
  rawFrom: string,
  rawTo: string,
  rawPayload: string
): string {
  const from = sanitizeIdent(rawFrom);
  const to = sanitizeIdent(rawTo);
  const payload = rawPayload.trim();
  if (!from || !to || !payload) return source;

  let next = source;
  next = addPartyToSource(next, from);
  next = addPartyToSource(next, to);

  let model = parseComposerModel(next);
  if (model.rounds.length === 0) {
    next = addRoundToSource(next, "1", "round");
    model = parseComposerModel(next);
  }

  const targetIdx = Math.max(0, Math.min(roundIndex, model.rounds.length - 1));
  const round = model.rounds[targetIdx];
  const lines = next.split("\n");
  const msgLine = `${round.bodyIndent}${from} -> ${to}: ${payload}`;
  lines.splice(round.endLineExclusive, 0, msgLine);
  return lines.join("\n");
}

/**
 * Targeted single-line span splice editing an existing `Sender -> Receiver: payload`
 * arrow while preserving leading indentation, trailing comments, and every other line.
 */
export function editMessageInSource(
  source: string,
  messageLine: number,
  rawFrom: string,
  rawTo: string,
  rawPayload: string
): string {
  const from = sanitizeIdent(rawFrom);
  const to = sanitizeIdent(rawTo);
  const payload = rawPayload.trim();
  if (!from || !to || !payload) return source;

  const lines = source.split("\n");
  const idx = messageLine - 1;
  if (idx < 0 || idx >= lines.length) return source;

  const orig = lines[idx];
  const indent = leadingWhitespace(orig);
  const { code, comment } = splitComment(orig);
  const hasSemi = code.trimEnd().endsWith(";");
  const semiStr = hasSemi ? ";" : "";
  const commentPad = comment ? `  ${comment}` : "";
  lines[idx] = `${indent}${from} -> ${to}: ${payload}${semiStr}${commentPad}`;

  let next = lines.join("\n");
  next = addPartyToSource(next, from);
  next = addPartyToSource(next, to);
  return next;
}

/**
 * Reorder two message arrows within the same round by targeted line swapping,
 * keeping comments, `level`, `import`s, and non-protocol code untouched.
 */
export function reorderMessageInSource(
  source: string,
  roundIndex: number,
  fromMsgIdx: number,
  toMsgIdx: number
): string {
  const model = parseComposerModel(source);
  const round = model.rounds[roundIndex];
  if (!round) return source;
  if (
    fromMsgIdx < 0 ||
    toMsgIdx < 0 ||
    fromMsgIdx >= round.messages.length ||
    toMsgIdx >= round.messages.length ||
    fromMsgIdx === toMsgIdx
  ) {
    return source;
  }

  const lines = source.split("\n");
  const lineA = round.messages[fromMsgIdx].line - 1;
  const lineB = round.messages[toMsgIdx].line - 1;
  if (lineA < 0 || lineB < 0 || lineA >= lines.length || lineB >= lines.length) {
    return source;
  }

  const tmp = lines[lineA];
  lines[lineA] = lines[lineB];
  lines[lineB] = tmp;
  return lines.join("\n");
}

/**
 * Remove a single message arrow line via targeted splice.
 */
export function deleteMessageFromSource(source: string, messageLine: number): string {
  const lines = source.split("\n");
  const idx = messageLine - 1;
  if (idx < 0 || idx >= lines.length) return source;
  lines.splice(idx, 1);
  return lines.join("\n");
}

export default function ProtocolNodeComposer({
  source,
  fileName,
  onChangeSource,
  onSelectLine,
}: ProtocolNodeComposerProps) {
  const model = useMemo(() => parseComposerModel(source), [source]);

  const [newParty, setNewParty] = useState("");
  const [newRoundLabel, setNewRoundLabel] = useState("");
  const [newRoundKind, setNewRoundKind] = useState<"round" | "phase">("round");
  const [selectedRoundIdx, setSelectedRoundIdx] = useState<number>(0);
  const [draftFrom, setDraftFrom] = useState<string>("");
  const [draftTo, setDraftTo] = useState<string>("");
  const [draftPayload, setDraftPayload] = useState<string>("");
  const [editingLine, setEditingLine] = useState<number | null>(null);
  const [editFrom, setEditFrom] = useState<string>("");
  const [editTo, setEditTo] = useState<string>("");
  const [editPayload, setEditPayload] = useState<string>("");

  const effectiveParties = model.parties.length > 0 ? model.parties : ["Client", "Server"];
  const activeFrom = draftFrom && effectiveParties.includes(draftFrom) ? draftFrom : effectiveParties[0];
  const activeTo =
    draftTo && effectiveParties.includes(draftTo)
      ? draftTo
      : effectiveParties[Math.min(1, effectiveParties.length - 1)];

  const totalMessages = useMemo(
    () => model.rounds.reduce((acc, r) => acc + r.messages.length, 0),
    [model.rounds]
  );

  const clampedRoundIdx =
    model.rounds.length > 0
      ? Math.max(0, Math.min(selectedRoundIdx, model.rounds.length - 1))
      : 0;

  const handleAddParty = () => {
    const clean = sanitizeIdent(newParty);
    if (!clean) return;
    const next = addPartyToSource(source, clean);
    if (next !== source) {
      onChangeSource(next);
    }
    setNewParty("");
  };

  const handleAddRound = () => {
    const label = newRoundLabel.trim() || String(model.rounds.length + 1);
    const next = addRoundToSource(source, label, newRoundKind);
    if (next !== source) {
      onChangeSource(next);
      setSelectedRoundIdx(model.rounds.length);
    }
    setNewRoundLabel("");
  };

  const handleAddMessage = () => {
    const payload = draftPayload.trim();
    if (!payload) return;
    const next = addMessageToSource(source, clampedRoundIdx, activeFrom, activeTo, payload);
    if (next !== source) {
      onChangeSource(next);
    }
    setDraftPayload("");
  };

  const beginEdit = (msg: ComposerMessage) => {
    setEditingLine(msg.line);
    setEditFrom(msg.from);
    setEditTo(msg.to);
    setEditPayload(msg.payload);
    onSelectLine?.(msg.line);
  };

  const commitEdit = () => {
    if (editingLine === null) return;
    const next = editMessageInSource(source, editingLine, editFrom, editTo, editPayload);
    if (next !== source) {
      onChangeSource(next);
    }
    setEditingLine(null);
  };

  // Compact node-and-edge topology preview SVG
  const colW = 112;
  const svgW = Math.max(300, effectiveParties.length * colW + 40);
  const allMsgs = model.rounds.flatMap((r, rIdx) =>
    r.messages.map((m) => ({ ...m, roundLabel: `${r.keyword} ${r.label}`, roundIdx: rIdx }))
  );
  const svgH = Math.max(120, 62 + allMsgs.length * 30);

  return (
    <div style={{ display: "flex", flexDirection: "column", gap: 10 }}>
      {/* Header Summary Card */}
      <div
        className="card"
        style={{ background: "#181c24", borderColor: "#2b3245" }}
      >
        <div className="card-title" style={{ marginBottom: 6 }}>
          <span style={{ color: "#e6eaf2" }}>
            {model.hasProtocol ? model.protocolName : fileName} · Node Composer
          </span>
          <span
            style={{
              fontSize: 10,
              fontWeight: 600,
              padding: "2px 7px",
              borderRadius: 999,
              background: "#1c261f",
              color: "#9bc4a2",
              border: "1px solid #496650",
            }}
          >
            2-Way CST Synced
          </span>
        </div>
        <div
          style={{
            display: "flex",
            justifyContent: "space-between",
            fontSize: 11,
            color: "#98a2b8",
            fontFamily: "var(--mono)",
          }}
        >
          <span>
            {model.parties.length} parties · {model.rounds.length} rounds · {totalMessages} arrows
          </span>
          <span>Preserves comments &amp; theorems</span>
        </div>
      </div>

      {/* Parties Bar */}
      <div className="card" style={{ background: "#181c24", borderColor: "#2b3245" }}>
        <div className="card-title" style={{ marginBottom: 6 }}>
          <span>Parties</span>
          <span style={{ fontSize: 10.5, color: "#6c768d", fontFamily: "var(--mono)" }}>
            parties: [{effectiveParties.join(", ")}]
          </span>
        </div>
        <div style={{ display: "flex", flexWrap: "wrap", gap: 6, marginBottom: 8 }}>
          {effectiveParties.map((p, idx) => {
            const pal = EDITORIAL_PARTY_PALETTE[idx % EDITORIAL_PARTY_PALETTE.length];
            return (
              <span
                key={p}
                style={{
                  fontFamily: "var(--mono)",
                  fontSize: 11,
                  padding: "3px 8px",
                  borderRadius: 5,
                  background: pal.bg,
                  border: `1px solid ${pal.border}`,
                  color: pal.text,
                }}
              >
                {p}
              </span>
            );
          })}
        </div>
        <div style={{ display: "flex", gap: 6 }}>
          <input
            type="text"
            aria-label="New party name"
            placeholder="Add party (e.g. Auditor)"
            value={newParty}
            onChange={(e) => setNewParty(e.target.value)}
            onKeyDown={(e) => {
              if (e.key === "Enter") handleAddParty();
            }}
            style={{
              flex: 1,
              padding: "5px 8px",
              borderRadius: 5,
              border: "1px solid #2b3245",
              background: "#0f1117",
              color: "#e6eaf2",
              fontFamily: "var(--mono)",
              fontSize: 11.5,
            }}
          />
          <button
            type="button"
            className="action-btn"
            onClick={handleAddParty}
            style={{ background: "#231e17", borderColor: "#8f6b43", color: "#dfc4a8" }}
          >
            + Party
          </button>
        </div>
      </div>

      {/* Interactive Node-and-Edge Canvas */}
      <div className="card" style={{ background: "#14171f", borderColor: "#2b3245", padding: 8 }}>
        <div
          style={{
            fontSize: 10.5,
            color: "#98a2b8",
            marginBottom: 6,
            display: "flex",
            justifyContent: "space-between",
          }}
        >
          <span>Protocol Message Graph (click edge to edit)</span>
          <span style={{ fontFamily: "var(--mono)" }}>CST span-spliced</span>
        </div>
        <div style={{ overflowX: "auto" }}>
          <svg
            width={svgW}
            height={svgH}
            viewBox={`0 0 ${svgW} ${svgH}`}
            role="img"
            aria-label="Protocol node-and-edge composer graph"
            style={{ display: "block", background: "#0f1117", borderRadius: 6, border: "1px solid #232836" }}
          >
            <defs>
              <marker
                id="po-composer-arrow"
                viewBox="0 0 10 10"
                refX="8"
                refY="5"
                markerWidth="6"
                markerHeight="6"
                orient="auto-start-reverse"
              >
                <path d="M 0 1 L 10 5 L 0 9 z" fill="#b8895a" />
              </marker>
            </defs>
            {effectiveParties.map((p, idx) => {
              const cx = 20 + idx * colW + colW / 2;
              const pal = EDITORIAL_PARTY_PALETTE[idx % EDITORIAL_PARTY_PALETTE.length];
              return (
                <g key={p}>
                  <line
                    x1={cx}
                    y1={36}
                    x2={cx}
                    y2={svgH - 10}
                    stroke="#282f3f"
                    strokeDasharray="3 3"
                  />
                  <rect
                    x={cx - 42}
                    y={10}
                    width={84}
                    height={24}
                    rx={5}
                    fill={pal.bg}
                    stroke={pal.border}
                  />
                  <text
                    x={cx}
                    y={26}
                    textAnchor="middle"
                    fill={pal.text}
                    fontSize={11}
                    fontFamily="ui-monospace, Menlo, monospace"
                    fontWeight={600}
                  >
                    {p.slice(0, 10)}
                  </text>
                </g>
              );
            })}
            {allMsgs.map((m, idx) => {
              const fi = Math.max(0, effectiveParties.indexOf(m.from));
              const ti = Math.max(0, effectiveParties.indexOf(m.to));
              const x1 = 20 + fi * colW + colW / 2;
              const x2 = 20 + ti * colW + colW / 2;
              const y = 56 + idx * 30;
              const midX = (x1 + x2) / 2;
              const selected = editingLine === m.line;
              return (
                <g
                  key={m.id}
                  style={{ cursor: "pointer" }}
                  onClick={() => beginEdit(m)}
                >
                  <line
                    x1={x1}
                    y1={y}
                    x2={x2 === x1 ? x1 + 36 : x2}
                    y2={y}
                    stroke={selected ? "#d9a966" : "#9c744c"}
                    strokeWidth={selected ? 2 : 1.4}
                    markerEnd="url(#po-composer-arrow)"
                  />
                  <text
                    x={midX}
                    y={y - 5}
                    textAnchor="middle"
                    fill={selected ? "#f0d7b5" : "#c7cedc"}
                    fontSize={10}
                    fontFamily="ui-monospace, Menlo, monospace"
                  >
                    {m.payload.length > 26 ? `${m.payload.slice(0, 25)}…` : m.payload}
                  </text>
                </g>
              );
            })}
          </svg>
        </div>
      </div>

      {/* Add Round + Add Message Controls */}
      <div className="card" style={{ background: "#181c24", borderColor: "#2b3245" }}>
        <div className="card-title" style={{ marginBottom: 6 }}>
          <span>Add Round / Message Arrow</span>
        </div>
        <div style={{ display: "flex", gap: 6, marginBottom: 8 }}>
          <select
            aria-label="Block kind"
            className="control-select"
            value={newRoundKind}
            onChange={(e) => setNewRoundKind(e.target.value as "round" | "phase")}
          >
            <option value="round">round</option>
            <option value="phase">phase</option>
          </select>
          <input
            type="text"
            aria-label="New round label"
            placeholder={`Label (e.g. ${model.rounds.length + 1})`}
            value={newRoundLabel}
            onChange={(e) => setNewRoundLabel(e.target.value)}
            style={{
              flex: 1,
              padding: "4px 8px",
              borderRadius: 5,
              border: "1px solid #2b3245",
              background: "#0f1117",
              color: "#e6eaf2",
              fontFamily: "var(--mono)",
              fontSize: 11.5,
            }}
          />
          <button type="button" className="action-btn" onClick={handleAddRound}>
            + Round
          </button>
        </div>

        <div
          style={{
            display: "grid",
            gridTemplateColumns: "1fr auto 1fr",
            gap: 6,
            alignItems: "center",
            marginBottom: 6,
          }}
        >
          <select
            aria-label="Message sender"
            className="control-select"
            value={activeFrom}
            onChange={(e) => setDraftFrom(e.target.value)}
          >
            {effectiveParties.map((p) => (
              <option key={p} value={p}>
                {p}
              </option>
            ))}
          </select>
          <span style={{ color: "#98a2b8", fontFamily: "var(--mono)" }}>→</span>
          <select
            aria-label="Message receiver"
            className="control-select"
            value={activeTo}
            onChange={(e) => setDraftTo(e.target.value)}
          >
            {effectiveParties.map((p) => (
              <option key={p} value={p}>
                {p}
              </option>
            ))}
          </select>
        </div>

        <div style={{ display: "flex", gap: 6 }}>
          {model.rounds.length > 0 && (
            <select
              aria-label="Target round"
              className="control-select"
              value={clampedRoundIdx}
              onChange={(e) => setSelectedRoundIdx(Number(e.target.value))}
            >
              {model.rounds.map((r, idx) => (
                <option key={r.id} value={idx}>
                  {r.keyword} {r.label}
                </option>
              ))}
            </select>
          )}
          <input
            type="text"
            aria-label="Message payload"
            placeholder="Payload (e.g. (ct, mac, pi))"
            value={draftPayload}
            onChange={(e) => setDraftPayload(e.target.value)}
            onKeyDown={(e) => {
              if (e.key === "Enter") handleAddMessage();
            }}
            style={{
              flex: 1,
              padding: "4px 8px",
              borderRadius: 5,
              border: "1px solid #2b3245",
              background: "#0f1117",
              color: "#e6eaf2",
              fontFamily: "var(--mono)",
              fontSize: 11.5,
            }}
          />
          <button
            type="button"
            className="action-btn"
            onClick={handleAddMessage}
            style={{ background: "#231e17", borderColor: "#8f6b43", color: "#dfc4a8" }}
          >
            + Send
          </button>
        </div>
      </div>

      {/* Round-by-Round Editable Message List */}
      {model.rounds.map((round, rIdx) => (
        <div
          key={round.id}
          className="card"
          style={{ background: "#181c24", borderColor: "#2b3245" }}
        >
          <div className="card-title" style={{ marginBottom: 6 }}>
            <span style={{ fontFamily: "var(--mono)", color: "#dfc4a8" }}>
              {round.keyword} {round.label}
            </span>
            <span style={{ fontSize: 10.5, color: "#6c768d", fontFamily: "var(--mono)" }}>
              {round.messages.length} msg(s)
              {round.headerLine > 0 ? ` · Ln ${round.headerLine}` : ""}
            </span>
          </div>
          {round.messages.length === 0 ? (
            <div style={{ fontSize: 11, color: "#6c768d" }}>
              No message arrows in this round yet.
            </div>
          ) : (
            <div style={{ display: "flex", flexDirection: "column", gap: 6 }}>
              {round.messages.map((msg, mIdx) => {
                const isEditing = editingLine === msg.line;
                return (
                  <div
                    key={msg.id}
                    style={{
                      background: "#0f1117",
                      border: `1px solid ${isEditing ? "#b8895a" : "#252b3b"}`,
                      borderRadius: 6,
                      padding: "6px 8px",
                    }}
                  >
                    {isEditing ? (
                      <div style={{ display: "flex", flexDirection: "column", gap: 6 }}>
                        <div style={{ display: "flex", gap: 5, alignItems: "center" }}>
                          <select
                            className="control-select"
                            value={editFrom}
                            onChange={(e) => setEditFrom(e.target.value)}
                          >
                            {effectiveParties.map((p) => (
                              <option key={p} value={p}>
                                {p}
                              </option>
                            ))}
                          </select>
                          <span style={{ color: "#98a2b8" }}>→</span>
                          <select
                            className="control-select"
                            value={editTo}
                            onChange={(e) => setEditTo(e.target.value)}
                          >
                            {effectiveParties.map((p) => (
                              <option key={p} value={p}>
                                {p}
                              </option>
                            ))}
                          </select>
                          <input
                            type="text"
                            value={editPayload}
                            onChange={(e) => setEditPayload(e.target.value)}
                            style={{
                              flex: 1,
                              padding: "3px 6px",
                              borderRadius: 4,
                              border: "1px solid #353f57",
                              background: "#161922",
                              color: "#e6eaf2",
                              fontFamily: "var(--mono)",
                              fontSize: 11,
                            }}
                          />
                        </div>
                        <div style={{ display: "flex", gap: 6, justifyContent: "flex-end" }}>
                          <button
                            type="button"
                            className="action-btn"
                            onClick={() => setEditingLine(null)}
                          >
                            Cancel
                          </button>
                          <button
                            type="button"
                            className="action-btn"
                            onClick={commitEdit}
                            style={{
                              background: "#231e17",
                              borderColor: "#8f6b43",
                              color: "#dfc4a8",
                            }}
                          >
                            Sync to .oven
                          </button>
                        </div>
                      </div>
                    ) : (
                      <div
                        style={{
                          display: "flex",
                          alignItems: "center",
                          justifyContent: "space-between",
                          gap: 6,
                        }}
                      >
                        <button
                          type="button"
                          onClick={() => beginEdit(msg)}
                          style={{
                            flex: 1,
                            textAlign: "left",
                            background: "transparent",
                            border: "none",
                            color: "#e6eaf2",
                            fontFamily: "var(--mono)",
                            fontSize: 11.5,
                            cursor: "pointer",
                            padding: 0,
                          }}
                          title="Click to edit message and jump to line"
                        >
                          <span style={{ color: "#dfc4a8" }}>{msg.from}</span>
                          <span style={{ color: "#6c768d" }}> → </span>
                          <span style={{ color: "#c4d4e3" }}>{msg.to}</span>
                          <span style={{ color: "#6c768d" }}>: </span>
                          <span>{msg.payload}</span>
                        </button>
                        <div style={{ display: "flex", gap: 3, alignItems: "center" }}>
                          <span
                            style={{
                              fontSize: 10,
                              color: "#6c768d",
                              fontFamily: "var(--mono)",
                              marginRight: 2,
                            }}
                          >
                            L{msg.line}
                          </span>
                          <button
                            type="button"
                            className="action-btn"
                            disabled={mIdx === 0}
                            title="Move message up"
                            onClick={() =>
                              onChangeSource(
                                reorderMessageInSource(source, rIdx, mIdx, mIdx - 1)
                              )
                            }
                            style={{ padding: "2px 5px", fontSize: 10 }}
                          >
                            ↑
                          </button>
                          <button
                            type="button"
                            className="action-btn"
                            disabled={mIdx === round.messages.length - 1}
                            title="Move message down"
                            onClick={() =>
                              onChangeSource(
                                reorderMessageInSource(source, rIdx, mIdx, mIdx + 1)
                              )
                            }
                            style={{ padding: "2px 5px", fontSize: 10 }}
                          >
                            ↓
                          </button>
                          <button
                            type="button"
                            className="action-btn"
                            title="Delete message"
                            onClick={() =>
                              onChangeSource(deleteMessageFromSource(source, msg.line))
                            }
                            style={{ padding: "2px 5px", fontSize: 10, color: "#c88a8a" }}
                          >
                            ×
                          </button>
                        </div>
                      </div>
                    )}
                  </div>
                );
              })}
            </div>
          )}
        </div>
      ))}
    </div>
  );
}
