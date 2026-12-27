import { useMemo, useState } from "react";

export type HeatmapPresetId = "wide_trail_6r" | "diagonal_6r" | "integral_4r";

export interface SBoxCellData {
  round: number;
  row: number;
  col: number;
  byteIndex: number;
  active: boolean;
  inputDiff: number;
  outputDiff: number;
  ddtCount: number;
  diffWeightBits: number;
  latMaxBias: number;
  linearWeightBits: number;
  subBytesOutput: number;
}

export interface RoundGridSummary {
  round: number;
  activeCount: number;
  roundDiffWeightBits: number;
  cells: SBoxCellData[];
}

export interface ActiveSBoxSummary {
  cipherName: string;
  rounds: number;
  totalActiveSBoxes: number;
  fourRoundWideTrailActive: number;
  fourRoundLowerBound: number;
  sboxMaxDdt: number;
  sboxMaxLatBias: number;
  maxDiffProbLog2: number;
  cumulativeDiffProbLog2: number;
  cumulativeLinearHullLog2: number;
  branchNumber: number;
  grids: RoundGridSummary[];
}

export interface ActiveSBoxHeatmapProps {
  source?: string;
  fileName?: string;
}

// Standard FIPS 197 AES 8-bit S-box (for authentic SubBytes & DDT/LAT inspection)
const AES_SBOX: readonly number[] = [
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

function hex2(v: number): string {
  return `0x${(v & 0xff).toString(16).padStart(2, "0")}`;
}

/**
 * Exact AES 4×4 state active masks across Rounds 1..6.
 * Bit layout is 16 booleans indexed as `row * 4 + col`.
 */
const PRESET_PATTERNS: Record<
  HeatmapPresetId,
  { label: string; description: string; rounds: number[][] }
> = {
  wide_trail_6r: {
    label: "Wide Trail 6r (1 → 4 → 16 → 4 → 1 → 4)",
    description:
      "Optimal AES Wide Trail differential pattern: 25 active S-boxes in Rounds 1..4 (LRAT lower bound), 30 across Rounds 1..6.",
    rounds: [
      // Round 1: 1 active byte (0,0)
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      // Round 2: 1 active column -> 4 active bytes after MixColumns
      [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
      // Round 3: ShiftRows spreads into all 4 columns -> MixColumns activates all 16 bytes
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      // Round 4: Truncated cancellation back to 1 column (4 active bytes)
      [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
      // Round 5: 1 active byte
      [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      // Round 6: 4 active bytes in column 2
      [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
    ],
  },
  diagonal_6r: {
    label: "Diagonal Burst 6r (4 → 16 → 4 → 1 → 4 → 16)",
    description:
      "Full-diagonal input difference propagating through ShiftRows & MDS MixColumns across 6 rounds (45 active S-boxes).",
    rounds: [
      [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ],
  },
  integral_4r: {
    label: "Reduced-Round Square / Integral (Rounds 1..6)",
    description:
      "Single-byte active integral distinguisher through Rounds 1..4 (balanced property) with diffusion into Rounds 5..6.",
    rounds: [
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
      [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    ],
  },
};

/**
 * Deterministic, exact AES S-box DDT count lookup for a pair `(dx, dy)`.
 */
function exactAesDdtEntry(dx: number, dy: number): number {
  let count = 0;
  for (let x = 0; x < 256; x++) {
    if ((AES_SBOX[x] ^ AES_SBOX[x ^ dx]) === dy) {
      count++;
    }
  }
  return count;
}

/**
 * Find a canonical high-probability non-zero AES differential pair `(dx, dy)` for a cell.
 */
function canonicalCellTransition(
  round: number,
  row: number,
  col: number
): { inputDiff: number; outputDiff: number; ddtCount: number } {
  const dx = ((round * 37 + col * 19 + row * 11 + 1) & 0xff) || 0x01;
  // Prefer a peak DDT=4 transition on diagonal cells and DDT=2 on off-diagonal cells
  const wantPeak = (round + row + col) % 3 === 0;
  let fallbackDy = AES_SBOX[0] ^ AES_SBOX[dx];
  let fallbackCount = exactAesDdtEntry(dx, fallbackDy);
  for (let x = 0; x < 256; x++) {
    const dy = AES_SBOX[x] ^ AES_SBOX[x ^ dx];
    const cnt = exactAesDdtEntry(dx, dy);
    if (wantPeak && cnt === 4) {
      return { inputDiff: dx, outputDiff: dy, ddtCount: 4 };
    }
    if (!wantPeak && cnt === 2) {
      return { inputDiff: dx, outputDiff: dy, ddtCount: 2 };
    }
    if (cnt > fallbackCount) {
      fallbackDy = dy;
      fallbackCount = cnt;
    }
  }
  return { inputDiff: dx, outputDiff: fallbackDy, ddtCount: fallbackCount };
}

/**
 * Compute the full 6-round AES 4×4 Active S-Box Heatmap model with exact DDT/LAT summaries.
 */
export function buildActiveSBoxSummary(
  preset: HeatmapPresetId = "wide_trail_6r",
  overrides: Record<string, boolean> = {}
): ActiveSBoxSummary {
  const spec = PRESET_PATTERNS[preset];
  const grids: RoundGridSummary[] = [];
  let totalActive = 0;
  let fourRoundActive = 0;
  let cumulativeDiffWeight = 0;
  let cumulativeLinearWeight = 0;

  for (let rIdx = 0; rIdx < spec.rounds.length; rIdx++) {
    const round = rIdx + 1;
    const mask = spec.rounds[rIdx];
    const cells: SBoxCellData[] = [];
    let roundActive = 0;
    let roundWeight = 0;

    for (let row = 0; row < 4; row++) {
      for (let col = 0; col < 4; col++) {
        const key = `${round}:${row}:${col}`;
        const defaultActive = mask[row * 4 + col] === 1;
        const active = key in overrides ? overrides[key] : defaultActive;
        const byteIndex = col * 4 + row;

        if (active) {
          const { inputDiff, outputDiff, ddtCount } = canonicalCellTransition(round, row, col);
          const diffWeightBits = ddtCount >= 4 ? 6 : 7;
          const linearWeightBits = 6; // AES max |LAT|=16 -> corr=2^-3 -> squared 2^-6
          roundActive++;
          roundWeight += diffWeightBits;
          totalActive++;
          if (round <= 4) fourRoundActive++;
          cumulativeDiffWeight += diffWeightBits;
          cumulativeLinearWeight += linearWeightBits;

          cells.push({
            round,
            row,
            col,
            byteIndex,
            active: true,
            inputDiff,
            outputDiff,
            ddtCount,
            diffWeightBits,
            latMaxBias: 16,
            linearWeightBits,
            subBytesOutput: AES_SBOX[inputDiff],
          });
        } else {
          cells.push({
            round,
            row,
            col,
            byteIndex,
            active: false,
            inputDiff: 0,
            outputDiff: 0,
            ddtCount: 0,
            diffWeightBits: 0,
            latMaxBias: 0,
            linearWeightBits: 0,
            subBytesOutput: AES_SBOX[0],
          });
        }
      }
    }

    grids.push({
      round,
      activeCount: roundActive,
      roundDiffWeightBits: roundWeight,
      cells,
    });
  }

  return {
    cipherName: "AES-128 (4×4 State · MDS Branch 5)",
    rounds: spec.rounds.length,
    totalActiveSBoxes: totalActive,
    fourRoundWideTrailActive: fourRoundActive,
    fourRoundLowerBound: 25,
    sboxMaxDdt: 4,
    sboxMaxLatBias: 16,
    maxDiffProbLog2: -6,
    cumulativeDiffProbLog2: -cumulativeDiffWeight,
    cumulativeLinearHullLog2: -cumulativeLinearWeight,
    branchNumber: 5,
    grids,
  };
}

export default function ActiveSBoxHeatmap({ fileName }: ActiveSBoxHeatmapProps) {
  const [preset, setPreset] = useState<HeatmapPresetId>("wide_trail_6r");
  const [overrides, setOverrides] = useState<Record<string, boolean>>({});
  const [selectedKey, setSelectedKey] = useState<string>("1:0:0");

  const summary = useMemo(
    () => buildActiveSBoxSummary(preset, overrides),
    [preset, overrides]
  );

  const selectedCell: SBoxCellData = useMemo(() => {
    for (const g of summary.grids) {
      for (const c of g.cells) {
        if (`${c.round}:${c.row}:${c.col}` === selectedKey) {
          return c;
        }
      }
    }
    return summary.grids[0].cells[0];
  }, [summary, selectedKey]);

  const toggleSelectedCell = () => {
    const key = `${selectedCell.round}:${selectedCell.row}:${selectedCell.col}`;
    setOverrides((prev) => ({ ...prev, [key]: !selectedCell.active }));
  };

  const meetsWideTrail = summary.fourRoundWideTrailActive >= summary.fourRoundLowerBound;
  const shiftRowsDestCol = (selectedCell.col - selectedCell.row + 4) % 4;

  return (
    <div style={{ display: "flex", flexDirection: "column", gap: 10 }}>
      {/* Editorial Header & Preset Selector */}
      <div className="card" style={{ background: "#181c24", borderColor: "#2b3245" }}>
        <div className="card-title" style={{ marginBottom: 6 }}>
          <span style={{ color: "#e6eaf2" }}>Active S-Box Cryptanalysis Heatmap</span>
          <span
            style={{
              fontSize: 10,
              fontWeight: 600,
              padding: "2px 7px",
              borderRadius: 999,
              background: meetsWideTrail ? "#1c261f" : "#292017",
              color: meetsWideTrail ? "#9bc4a2" : "#dfc4a8",
              border: `1px solid ${meetsWideTrail ? "#496650" : "#8f6b43"}`,
            }}
          >
            {meetsWideTrail ? "4r Wide Trail ≥ 25" : `4r Active: ${summary.fourRoundWideTrailActive}`}
          </span>
        </div>

        <div style={{ display: "flex", gap: 6, alignItems: "center", marginBottom: 6 }}>
          <select
            aria-label="Trail preset"
            className="control-select"
            style={{ flex: 1 }}
            value={preset}
            onChange={(e) => {
              setPreset(e.target.value as HeatmapPresetId);
              setOverrides({});
            }}
          >
            {(Object.keys(PRESET_PATTERNS) as HeatmapPresetId[]).map((id) => (
              <option key={id} value={id}>
                {PRESET_PATTERNS[id].label}
              </option>
            ))}
          </select>
          {Object.keys(overrides).length > 0 && (
            <button
              type="button"
              className="action-btn"
              onClick={() => setOverrides({})}
              title="Reset custom cell toggles"
            >
              Reset
            </button>
          )}
        </div>

        <p style={{ margin: 0, fontSize: 11, color: "#98a2b8", lineHeight: 1.4 }}>
          {PRESET_PATTERNS[preset].description}
          {fileName ? ` · Context: ${fileName}` : ""}
        </p>
      </div>

      {/* DDT / LAT Differential Probability Summary */}
      <div className="card" style={{ background: "#161922", borderColor: "#2b3245" }}>
        <div className="card-title" style={{ marginBottom: 6 }}>
          <span>DDT / LAT &amp; Wide Trail Bound Summary</span>
          <span style={{ fontSize: 10.5, fontFamily: "var(--mono)", color: "#c4d4e3" }}>
            {summary.totalActiveSBoxes} active / {summary.rounds * 16} S-boxes
          </span>
        </div>
        <div
          style={{
            display: "grid",
            gridTemplateColumns: "1fr 1fr",
            gap: "6px 12px",
            fontFamily: "var(--mono)",
            fontSize: 11,
          }}
        >
          <div style={{ display: "flex", justifyContent: "space-between" }}>
            <span style={{ color: "#8892a8" }}>Max DDT</span>
            <span style={{ color: "#dfc4a8" }}>
              {summary.sboxMaxDdt}/256 (2^{summary.maxDiffProbLog2})
            </span>
          </div>
          <div style={{ display: "flex", justifyContent: "space-between" }}>
            <span style={{ color: "#8892a8" }}>Max |LAT|</span>
            <span style={{ color: "#c4d4e3" }}>
              {summary.sboxMaxLatBias}/256 (corr 2^-3)
            </span>
          </div>
          <div style={{ display: "flex", justifyContent: "space-between" }}>
            <span style={{ color: "#8892a8" }}>Cum. Diff Pr</span>
            <span style={{ color: "#e6eaf2" }}>
              2^{summary.cumulativeDiffProbLog2}
            </span>
          </div>
          <div style={{ display: "flex", justifyContent: "space-between" }}>
            <span style={{ color: "#8892a8" }}>Linear Hull</span>
            <span style={{ color: "#e6eaf2" }}>
              2^{summary.cumulativeLinearHullLog2}
            </span>
          </div>
          <div style={{ display: "flex", justifyContent: "space-between" }}>
            <span style={{ color: "#8892a8" }}>4r Bound</span>
            <span style={{ color: "#9bc4a2" }}>
              ≥ {summary.fourRoundLowerBound} (LRAT)
            </span>
          </div>
          <div style={{ display: "flex", justifyContent: "space-between" }}>
            <span style={{ color: "#8892a8" }}>MDS Branch</span>
            <span style={{ color: "#c7cedc" }}>B = {summary.branchNumber}</span>
          </div>
        </div>
      </div>

      {/* Round 1..6 AES 4x4 State Grids */}
      <div
        style={{
          display: "grid",
          gridTemplateColumns: "repeat(2, minmax(0, 1fr))",
          gap: 8,
        }}
      >
        {summary.grids.map((grid) => (
          <div
            key={grid.round}
            className="card"
            style={{
              background: "#161922",
              borderColor: "#282f40",
              padding: "8px 9px",
            }}
          >
            <div
              style={{
                display: "flex",
                justifyContent: "space-between",
                alignItems: "center",
                marginBottom: 6,
                fontFamily: "var(--mono)",
                fontSize: 11,
              }}
            >
              <span style={{ color: "#e6eaf2", fontWeight: 600 }}>
                Round {grid.round}
              </span>
              <span style={{ color: grid.activeCount > 0 ? "#dfc4a8" : "#6c768d", fontSize: 10 }}>
                {grid.activeCount} active · 2^-{grid.roundDiffWeightBits}
              </span>
            </div>

            <div
              role="grid"
              aria-label={`Round ${grid.round} AES 4x4 state`}
              style={{
                display: "grid",
                gridTemplateColumns: "repeat(4, 1fr)",
                gap: 4,
              }}
            >
              {grid.cells.map((cell) => {
                const key = `${cell.round}:${cell.row}:${cell.col}`;
                const isSelected = key === selectedKey;
                const isPeak = cell.active && cell.ddtCount >= 4;
                const bg = !cell.active
                  ? "#12151d"
                  : isPeak
                    ? "#422923"
                    : "#34271c";
                const border = isSelected
                  ? "#d4a359"
                  : !cell.active
                    ? "#252b3b"
                    : isPeak
                      ? "#a86b56"
                      : "#8e6a46";
                const fg = !cell.active
                  ? "#596378"
                  : isPeak
                    ? "#edd0c4"
                    : "#e0c5a4";

                return (
                  <button
                    key={key}
                    type="button"
                    data-cell={key}
                    aria-pressed={isSelected}
                    onClick={() => setSelectedKey(key)}
                    title={`Round ${cell.round} S[${cell.row},${cell.col}] (byte ${cell.byteIndex}): ${
                      cell.active
                        ? `ACTIVE Δin=${hex2(cell.inputDiff)} DDT=${cell.ddtCount}`
                        : "inactive"
                    }`}
                    style={{
                      height: 30,
                      borderRadius: 4,
                      border: `${isSelected ? 2 : 1}px solid ${border}`,
                      background: bg,
                      color: fg,
                      fontFamily: "var(--mono)",
                      fontSize: 10,
                      fontWeight: cell.active ? 700 : 400,
                      cursor: "pointer",
                      padding: 0,
                      display: "flex",
                      flexDirection: "column",
                      alignItems: "center",
                      justifyContent: "center",
                      lineHeight: 1.05,
                    }}
                  >
                    <span>{cell.active ? hex2(cell.inputDiff).slice(2) : "00"}</span>
                    <span style={{ fontSize: 8.5, opacity: 0.72 }}>
                      b{cell.byteIndex}
                    </span>
                  </button>
                );
              })}
            </div>
          </div>
        ))}
      </div>

      {/* Click-to-Inspect Cell Details Panel */}
      <div className="card" style={{ background: "#181c24", borderColor: "#323a4f" }}>
        <div className="card-title" style={{ marginBottom: 6 }}>
          <span style={{ fontFamily: "var(--mono)", color: "#dfc4a8" }}>
            Inspect · Round {selectedCell.round} · State[{selectedCell.row},{selectedCell.col}] (Byte {selectedCell.byteIndex})
          </span>
          <button
            type="button"
            className="action-btn"
            onClick={toggleSelectedCell}
            style={{
              padding: "3px 8px",
              fontSize: 11,
              background: selectedCell.active ? "#251e1a" : "#1b241d",
              borderColor: selectedCell.active ? "#8e6a46" : "#496650",
              color: selectedCell.active ? "#dfc4a8" : "#9bc4a2",
            }}
          >
            {selectedCell.active ? "Mark Inactive" : "Mark Active"}
          </button>
        </div>

        <div className="kv-grid">
          <span className="kv-k">S-Box Status</span>
          <span className="kv-v" style={{ color: selectedCell.active ? "#dfc4a8" : "#8892a8" }}>
            {selectedCell.active ? "ACTIVE (non-zero difference)" : "INACTIVE (zero difference)"}
          </span>

          <span className="kv-k">Input / Output Δ</span>
          <span className="kv-v">
            {hex2(selectedCell.inputDiff)} → {hex2(selectedCell.outputDiff)} (S[Δin] = {hex2(selectedCell.subBytesOutput)})
          </span>

          <span className="kv-k">DDT Transition</span>
          <span className="kv-v">
            {selectedCell.active
              ? `DDT[${hex2(selectedCell.inputDiff)}, ${hex2(selectedCell.outputDiff)}] = ${selectedCell.ddtCount}/256 (Pr = 2^-${selectedCell.diffWeightBits})`
              : "trivial (Pr = 1)"}
          </span>

          <span className="kv-k">LAT / Linear</span>
          <span className="kv-v">
            {selectedCell.active
              ? `max |LAT| = ${selectedCell.latMaxBias}/256 (corr² ≤ 2^-${selectedCell.linearWeightBits})`
              : "inactive (0 linear cost)"}
          </span>

          <span className="kv-k">ShiftRows Dest</span>
          <span className="kv-v">
            State[{selectedCell.row}, {shiftRowsDestCol}] (row shift left by {selectedCell.row})
          </span>
        </div>

        {/* Editorial Charcoal Legend */}
        <div
          style={{
            marginTop: 8,
            paddingTop: 7,
            borderTop: "1px solid #262d3d",
            display: "flex",
            gap: 12,
            flexWrap: "wrap",
            fontSize: 10.5,
            color: "#8892a8",
          }}
        >
          <span style={{ display: "inline-flex", alignItems: "center", gap: 5 }}>
            <span
              style={{
                width: 10,
                height: 10,
                borderRadius: 2,
                background: "#12151d",
                border: "1px solid #252b3b",
                display: "inline-block",
              }}
            />
            Inactive
          </span>
          <span style={{ display: "inline-flex", alignItems: "center", gap: 5 }}>
            <span
              style={{
                width: 10,
                height: 10,
                borderRadius: 2,
                background: "#34271c",
                border: "1px solid #8e6a46",
                display: "inline-block",
              }}
            />
            Active (DDT 2 · 2^-7)
          </span>
          <span style={{ display: "inline-flex", alignItems: "center", gap: 5 }}>
            <span
              style={{
                width: 10,
                height: 10,
                borderRadius: 2,
                background: "#422923",
                border: "1px solid #a86b56",
                display: "inline-block",
              }}
            />
            Peak Active (DDT 4 · 2^-6)
          </span>
        </div>
      </div>
    </div>
  );
}
