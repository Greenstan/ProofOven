import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { resolve } from "node:path";
import React from "react";
import { renderToStaticMarkup } from "react-dom/server";
import App from "../src/App";
import ActiveSBoxHeatmap, {
  buildActiveSBoxSummary,
} from "../src/components/ActiveSBoxHeatmap";
import ProtocolFlowDiagram, {
  parseDiagram,
  type SequenceModel,
} from "../src/components/ProtocolFlowDiagram";
import ProtocolNodeComposer, {
  addMessageToSource,
  addPartyToSource,
  addRoundToSource,
  editMessageInSource,
  parseComposerModel,
  reorderMessageInSource,
} from "../src/components/ProtocolNodeComposer";
import StdlibPicker, {
  STDLIB_CATALOG,
  insertPrimitiveIntoSource,
  isAlreadyImported,
  type StdlibCategory,
} from "../src/components/StdlibPicker";

const STUDIO_DIR = resolve(import.meta.dir, "..");
const REPO_ROOT = resolve(STUDIO_DIR, "..");

let passed = 0;
let failed = 0;

function check(name: string, fn: () => void): void {
  try {
    fn();
    passed++;
    console.log(`  PASS  ${name}`);
  } catch (err) {
    failed++;
    const msg = err instanceof Error ? err.message : String(err);
    console.error(`  FAIL  ${name}: ${msg}`);
  }
}

function assert(cond: unknown, msg: string): asserts cond {
  if (!cond) throw new Error(msg);
}

function assertEq<T>(actual: T, expected: T, label: string): void {
  if (actual !== expected) {
    throw new Error(`${label}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
  }
}

console.log("=== ProofOven Studio Verification ===\n");

// 1. ProtocolFlowDiagram parser + SVG rendering tests
console.log("[1] ProtocolFlowDiagram parser & SVG output");

const hybridPath = resolve(REPO_ROOT, "tests/phase04/hybrid_threshold_settlement.oven");
const hybridSource = readFileSync(hybridPath, "utf8");

check("parseDiagram(hybrid_threshold_settlement.oven) extracts 4 parties, 4 rounds + 1 on_heal, 11 messages", () => {
  const model = parseDiagram(hybridSource, "hybrid_threshold_settlement.oven");
  assertEq(model.mode, "sequence", "mode");
  const seq = model as SequenceModel;
  assertEq(seq.title, "HybridThresholdSettlement", "title");
  assertEq(seq.parties.length, 4, "party count");
  for (const p of ["Committee", "Client", "Verifier", "Gateway"]) {
    assert(seq.parties.includes(p), `missing party ${p}`);
  }
  const rounds = seq.events.filter((e) => e.kind === "divider" && e.dividerType === "round");
  const heals = seq.events.filter((e) => e.kind === "divider" && e.dividerType === "heal");
  const msgs = seq.events.filter((e) => e.kind === "message");
  assertEq(rounds.length, 4, "round divider count");
  assertEq(heals.length, 1, "on_heal divider count");
  assertEq(msgs.length, 11, "message count");
});

check("ProtocolFlowDiagram SVG render for hybrid_threshold_settlement.oven", () => {
  const html = renderToStaticMarkup(
    React.createElement(ProtocolFlowDiagram, {
      source: hybridSource,
      fileName: "hybrid_threshold_settlement.oven",
    })
  );
  assert(html.includes("<svg") && html.includes("</svg>"), "valid SVG wrapper missing");
  assert(html.includes("HybridThresholdSettlement"), "protocol title missing from SVG");
  for (const p of ["Committee", "Client", "Verifier", "Gateway"]) {
    assert(html.includes(`>${p}<`), `party ${p} missing from SVG`);
  }
  assert(html.includes("Round 0") && html.includes("Round 3"), "round banners missing from SVG");
  assert(html.includes("on_heal(member)"), "on_heal banner missing from SVG");
  assert(html.includes("4 parties · 11 msgs"), "summary badge mismatch");
});

const psiCaPath = resolve(REPO_ROOT, "benchmarks/psi/psi_ca.oven");
const psiCaSource = readFileSync(psiCaPath, "utf8");

check("parseDiagram(psi_ca.oven) extracts 2 parties, 1 round, 2 messages", () => {
  const model = parseDiagram(psiCaSource, "psi_ca.oven");
  assertEq(model.mode, "sequence", "mode");
  const seq = model as SequenceModel;
  assertEq(seq.title, "PSI_CA", "title");
  assertEq(seq.parties.length, 2, "party count");
  assert(seq.parties.includes("S") && seq.parties.includes("L"), "parties S and L expected");
  const rounds = seq.events.filter((e) => e.kind === "divider" && e.dividerType === "round");
  const msgs = seq.events.filter((e) => e.kind === "message");
  assertEq(rounds.length, 1, "round divider count");
  assertEq(msgs.length, 2, "message count");
  assertEq(msgs[0].kind === "message" ? `${msgs[0].from}->${msgs[0].to}` : "", "L->S", "first message direction");
  assertEq(msgs[1].kind === "message" ? `${msgs[1].from}->${msgs[1].to}` : "", "S->L", "second message direction");
});

check("ProtocolFlowDiagram SVG render for psi_ca.oven", () => {
  const html = renderToStaticMarkup(
    React.createElement(ProtocolFlowDiagram, {
      source: psiCaSource,
      fileName: "psi_ca.oven",
    })
  );
  assert(html.includes("<svg") && html.includes("</svg>"), "valid SVG wrapper missing");
  assert(html.includes("PSI_CA"), "protocol title missing from SVG");
  assert(html.includes("Round r in 1..=delta"), "round banner missing from SVG");
  assert(html.includes("2 parties · 2 msgs"), "summary badge mismatch");
});

check("ProtocolFlowDiagram Component Flow SVG render for zk_tx spec", () => {
  const zkSource = `level L1
import std.hash.Poseidon2

zk_tx SafeWithdraw(root: Field, nullifier: Field)
  private: (sk: Field, amount: Field)
  require:
    nullifier == Poseidon2(sk, amount)

test "determinism":
  assert(Poseidon2(1, 2) == Poseidon2(1, 2))
`;
  const model = parseDiagram(zkSource, "zk_withdraw.oven");
  assertEq(model.mode, "component", "mode");
  const html = renderToStaticMarkup(
    React.createElement(ProtocolFlowDiagram, {
      source: zkSource,
      fileName: "zk_withdraw.oven",
    })
  );
  assert(html.includes("<svg") && html.includes("</svg>"), "valid SVG wrapper missing");
  assert(html.includes("Component Flow"), "Component Flow badge missing");
  assert(html.includes("SafeWithdraw"), "zk_tx unit missing from SVG");
});

// 2. StdlibPicker catalog & auto-import helper tests
console.log("\n[2] StdlibPicker catalog & auto-import helper");

const VALID_CATEGORIES = new Set<Exclude<StdlibCategory, "All">>([
  "AEAD & Sym",
  "Hash & Trace",
  "PK & Pairings",
  "PQC",
  "ZKP & MPC",
  "Math",
  "Classical & Legacy",
]);
const VALID_STATUSES = new Set(["SECURE", "PQC", "LEGACY", "BROKEN", "TOY"]);

check(`STDLIB_CATALOG has >= 41 valid primitives (found ${STDLIB_CATALOG.length})`, () => {
  assert(STDLIB_CATALOG.length >= 41, `expected >= 41 primitives, got ${STDLIB_CATALOG.length}`);
  const seenNames = new Set<string>();
  for (const p of STDLIB_CATALOG) {
    assert(p.name.trim().length > 0, "empty primitive name");
    assert(!seenNames.has(p.name), `duplicate primitive name: ${p.name}`);
    seenNames.add(p.name);
    assert(VALID_CATEGORIES.has(p.category), `invalid category for ${p.name}: ${p.category}`);
    assert(VALID_STATUSES.has(p.status), `invalid status for ${p.name}: ${p.status}`);
    assert(/^std\.[a-z_]+\.[A-Za-z0-9_]+$/.test(p.modulePath), `invalid modulePath for ${p.name}: ${p.modulePath}`);
    assert(p.description.trim().length > 10, `short/empty description for ${p.name}`);
    assert(p.snippet.trim().length > 10, `short/empty snippet for ${p.name}`);
    assert(p.classicalBits.trim().length > 0 && p.quantumBits.trim().length > 0, `missing bit security for ${p.name}`);
  }
});

check("isAlreadyImported detects direct and braced imports", () => {
  const aesGcm = STDLIB_CATALOG.find((p) => p.name === "AES_GCM")!;
  const mlkem = STDLIB_CATALOG.find((p) => p.name === "MLKEM")!;
  const sha256 = STDLIB_CATALOG.find((p) => p.name === "SHA256")!;

  assert(isAlreadyImported("import std.crypto.AES_GCM\n", aesGcm), "direct import not detected");
  assert(
    isAlreadyImported("import std.crypto.{AES_GCM, MLKEM, SHA256}\n", mlkem),
    "braced import not detected"
  );
  assert(!isAlreadyImported("import std.crypto.AES_GCM\n", sha256), "false positive import");
});

check("insertPrimitiveIntoSource inserts import cleanly at top after level/imports and avoids duplicates", () => {
  const mlkem = STDLIB_CATALOG.find((p) => p.name === "MLKEM")!;
  const baseSrc = `// Demo spec
level L1
import std.hash.SHA256

print("hello")`;

  const first = insertPrimitiveIntoSource(baseSrc, mlkem, "import_only");
  assertEq(first.alreadyImported, false, "first alreadyImported");
  const lines = first.nextSource.split("\n");
  assertEq(lines[0], "// Demo spec", "comment preserved");
  assertEq(lines[1], "level L1", "level preserved");
  assertEq(lines[2], "import std.hash.SHA256", "existing import preserved");
  assertEq(lines[3], "import std.crypto.MLKEM", "new import inserted cleanly after existing imports");

  // Second insertion must NOT duplicate the import
  const second = insertPrimitiveIntoSource(first.nextSource, mlkem, "import_only");
  assertEq(second.alreadyImported, true, "second alreadyImported");
  assertEq(second.nextSource, first.nextSource, "duplicate import avoided");

  // Full mode inserts snippet while avoiding duplicate import
  const full = insertPrimitiveIntoSource(first.nextSource, mlkem, "full");
  assertEq(full.alreadyImported, true, "full alreadyImported");
  const importMatches = full.nextSource.match(/import std\.crypto\.MLKEM/g) ?? [];
  assertEq(importMatches.length, 1, "import count in full mode");
  assert(full.nextSource.includes("MLKEM.keygen(768)"), "snippet inserted in full mode");
  assert(full.cursorAfterInsert !== null && full.cursorAfterInsert > 0, "cursor position returned");
});

check("insertPrimitiveIntoSource respects braced imports without duplicating", () => {
  const aesGcm = STDLIB_CATALOG.find((p) => p.name === "AES_GCM")!;
  const bracedSrc = `import std.crypto.{AES_GCM, SHA256}\n\nprint("ok")\n`;
  const res = insertPrimitiveIntoSource(bracedSrc, aesGcm, "full");
  assertEq(res.alreadyImported, true, "braced import recognized");
  assert(!res.nextSource.includes("import std.crypto.AES_GCM"), "should not add duplicate import");
  assert(res.nextSource.includes("AES_GCM.encrypt"), "snippet appended");
});

// 3. Built dist/ assets verification
console.log("\n[3] Built studio/dist/ bundle verification");

check("studio/dist/index.html and JS/CSS assets exist and are non-empty", () => {
  const distDir = resolve(STUDIO_DIR, "dist");
  const indexHtmlPath = resolve(distDir, "index.html");
  assert(existsSync(indexHtmlPath), "dist/index.html missing");
  const indexHtml = readFileSync(indexHtmlPath, "utf8");
  assert(indexHtml.length > 0, "dist/index.html is empty");
  assert(indexHtml.includes("<div id=\"root\">"), "root mount div missing in index.html");

  const assetsDir = resolve(distDir, "assets");
  assert(existsSync(assetsDir), "dist/assets directory missing");
  const files = readdirSync(assetsDir);
  const jsFiles = files.filter((f) => f.endsWith(".js"));
  const cssFiles = files.filter((f) => f.endsWith(".css"));
  assert(jsFiles.length >= 1, "expected at least 1 JS bundle in dist/assets");
  assert(cssFiles.length >= 1, "expected at least 1 CSS bundle in dist/assets");

  for (const f of [...jsFiles, ...cssFiles]) {
    const size = statSync(resolve(assetsDir, f)).size;
    assert(size > 0, `asset ${f} is empty`);
  }
});

// 4. React SSR smoke render tests
console.log("\n[4] React SSR smoke checks (renderToStaticMarkup)");

check("App renders cleanly via renderToStaticMarkup", () => {
  const html = renderToStaticMarkup(React.createElement(App));
  assert(html.includes("ProofOven Studio"), "brand title missing in App SSR");
  assert(html.includes("<svg"), "default ProtocolFlowDiagram SVG missing in App SSR");
  assert(html.includes("psi_ca.oven"), "default library file missing in App SSR");
  assert(html.includes("Bake (L3)"), "Bake button missing in App SSR");
  assert(html.includes("Composer"), "Composer tab missing in App SSR");
  assert(html.includes("S-Box Heatmap"), "S-Box Heatmap tab missing in App SSR");
});

check("StdlibPicker renders all primitives cleanly via renderToStaticMarkup", () => {
  const html = renderToStaticMarkup(
    React.createElement(StdlibPicker, {
      source: "import std.crypto.AES_GCM\n",
      onInsertPrimitive: () => {},
    })
  );
  assert(html.includes(`${STDLIB_CATALOG.length} primitives`), "primitive count label missing");
  assert(html.includes("AES_GCM") && html.includes("MLKEM") && html.includes("SigmaBullets"), "key primitives missing");
  assert(html.includes("Imported"), "already-imported state missing for AES_GCM");
});

// 5. ProtocolNodeComposer 2-Way CST-Synced round-trip tests
console.log("\n[5] ProtocolNodeComposer 2-way CST source sync & SSR");

const COMPOSER_FIXTURE = `// Preserve top comment!
level L3
import std.hash.SHA256

protocol DemoExchange
  assuming DDH(G)
  threat active_mitm
:
  parties: [Alice, Bob]  // keep party comment

  round 1:
    Alice: x <-$ Z_q
    Alice -> Bob: g^x  // first arrow

  round 2:
    Bob: y <-$ Z_q
    Bob -> Alice: g^y

theorem demo_sec : Computational {
  bound: Adv_DDH(G);
}
`;

check("ProtocolNodeComposer 2-way addParty/addRound/addMessage/edit/reorder preserves comments, level, imports, and theorem", () => {
  const initial = parseComposerModel(COMPOSER_FIXTURE);
  assertEq(initial.hasProtocol, true, "hasProtocol");
  assertEq(initial.protocolName, "DemoExchange", "protocolName");
  assertEq(initial.parties.join(","), "Alice,Bob", "initial parties");
  assertEq(initial.rounds.length, 2, "initial round count");

  // 1. Add party
  let src = addPartyToSource(COMPOSER_FIXTURE, "Auditor");
  assert(src.includes("parties: [Alice, Bob, Auditor]  // keep party comment"), "party spliced with trailing comment preserved");

  // 2. Add round 3 before trailing theorem
  src = addRoundToSource(src, "3", "round");
  const idxRound3 = src.indexOf("round 3:");
  const idxTheorem = src.indexOf("theorem demo_sec");
  assert(idxRound3 > 0 && idxTheorem > idxRound3, "round 3 must be inserted inside protocol before trailing theorem");

  // 3. Add two messages in round 3
  src = addMessageToSource(src, 2, "Alice", "Auditor", "commit_tx");
  src = addMessageToSource(src, 2, "Auditor", "Bob", "receipt_sig");

  const afterAdd = parseComposerModel(src);
  assertEq(afterAdd.rounds.length, 3, "round count after addRound");
  assertEq(afterAdd.rounds[2].messages.length, 2, "messages in round 3");
  assertEq(afterAdd.rounds[2].messages[0].payload, "commit_tx", "first msg in round 3");
  assertEq(afterAdd.rounds[2].messages[1].payload, "receipt_sig", "second msg in round 3");

  // 4. Edit first message in round 1 (preserving its trailing comment)
  const r1MsgLine = afterAdd.rounds[0].messages[0].line;
  src = editMessageInSource(src, r1MsgLine, "Alice", "Bob", "(g^x, nonce_a)");
  assert(src.includes("Alice -> Bob: (g^x, nonce_a)  // first arrow"), "edited arrow preserves trailing comment");

  // 5. Reorder the two messages in round 3
  src = reorderMessageInSource(src, 2, 0, 1);
  const afterReorder = parseComposerModel(src);
  assertEq(afterReorder.rounds[2].messages[0].payload, "receipt_sig", "reordered first msg");
  assertEq(afterReorder.rounds[2].messages[1].payload, "commit_tx", "reordered second msg");

  // Verify non-protocol lines are preserved byte-for-byte
  assert(src.includes("// Preserve top comment!"), "top comment preserved");
  assert(src.includes("level L3"), "level preserved");
  assert(src.includes("import std.hash.SHA256"), "import preserved");
  assert(src.includes("Alice: x <-$ Z_q"), "local party statement preserved");
  assert(src.includes("theorem demo_sec : Computational {\n  bound: Adv_DDH(G);\n}"), "trailing theorem preserved");
});

check("ProtocolNodeComposer renders cleanly via renderToStaticMarkup", () => {
  const html = renderToStaticMarkup(
    React.createElement(ProtocolNodeComposer, {
      source: COMPOSER_FIXTURE,
      fileName: "demo_exchange.oven",
      onChangeSource: () => {},
    })
  );
  assert(html.includes("DemoExchange"), "protocol name missing in composer SSR");
  assert(html.includes("2-Way CST Synced"), "sync pill missing in composer SSR");
  assert(html.includes("<svg"), "node-edge graph SVG missing in composer SSR");
  assert(html.includes("Alice") && html.includes("Bob"), "party chips missing in composer SSR");
});

// 6. ActiveSBoxHeatmap model & SSR tests
console.log("\n[6] ActiveSBoxHeatmap AES 4x4 grid, DDT/LAT summary & SSR");

check("buildActiveSBoxSummary wide_trail_6r yields 6 rounds, 25 4-round active S-boxes, 30 total, max DDT=4, max |LAT|=16", () => {
  const summary = buildActiveSBoxSummary("wide_trail_6r");
  assertEq(summary.rounds, 6, "round count");
  assertEq(summary.grids.length, 6, "grid count");
  for (const g of summary.grids) {
    assertEq(g.cells.length, 16, `round ${g.round} cell count (4x4)`);
  }
  assertEq(summary.fourRoundWideTrailActive, 25, "4-round Wide Trail active S-boxes");
  assertEq(summary.totalActiveSBoxes, 30, "6-round total active S-boxes");
  assertEq(summary.sboxMaxDdt, 4, "AES max DDT");
  assertEq(summary.sboxMaxLatBias, 16, "AES max |LAT|");
  assert(summary.cumulativeDiffProbLog2 <= -180, "6-round cumulative diff prob <= 2^-180");

  // Cell toggle override updates active count dynamically
  const toggled = buildActiveSBoxSummary("wide_trail_6r", { "1:0:1": true });
  assertEq(toggled.totalActiveSBoxes, 31, "toggled active count");
});

check("ActiveSBoxHeatmap renders rounds 1..6 and DDT/LAT details cleanly via renderToStaticMarkup", () => {
  const html = renderToStaticMarkup(
    React.createElement(ActiveSBoxHeatmap, {
      fileName: "w2_aes128_scratch.oven",
    })
  );
  assert(html.includes("Active S-Box Cryptanalysis Heatmap"), "heatmap header missing");
  assert(html.includes("Round 1") && html.includes("Round 6"), "rounds 1..6 missing");
  assert(html.includes("4/256"), "max DDT summary missing");
  assert(html.includes("16/256"), "max LAT summary missing");
  assert(html.includes("Inspect"), "cell inspector panel missing");
  assert(html.includes("4r Wide Trail"), "Wide Trail badge missing");
});

console.log(`\nSummary: ${passed} passed, ${failed} failed (total ${passed + failed})`);
if (failed > 0) {
  process.exit(1);
}
