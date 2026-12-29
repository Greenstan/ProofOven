# Editors, Syntax Highlighting & LSP (`oven lsp`)

ProofOven ships first-class editor and diff tooling in [`editors/`](https://github.com/Greenstan/ProofOven/blob/main/editors/README.md) alongside a built-in, dependency-free Language Server (`oven lsp`) that speaks JSON-RPC 2.0 / LSP framing over stdio with an in-memory per-document cache keyed by BLAKE3 digest.

---

## 1. Visual Studio Code (`editors/vscode/`)

Provides TextMate syntax highlighting for `.oven`, `.scenario.oven`, `.pohint`, and `.kitchen` (`ProofOven.kitchen`), bracket/indent/comment rules, and custom file icons reusing `assets/icon.svg`.

### Local Installation

```bash
ln -s "$(pwd)/editors/vscode" ~/.vscode/extensions/greenstan.proofoven-0.1.0
```

Reload VS Code, then optionally select **File Icon Theme -> ProofOven File Icons**.

---

## 2. Neovim (`editors/neovim/`)

Provides filetype detection (`*.oven`, `*.scenario.oven`, `*.pohint`, `*.kitchen`), Vim/Neovim syntax highlighting, buffer-local indent/comment settings, `nvim-web-devicons` icon registration, `oven lsp --stdio` auto-start (with LSP inlay hints when enabled), and `:OvenBake` / `:OvenRoast` commands.

### Installation with `lazy.nvim`

```lua
{
  dir = "/path/to/ProofOven/editors/neovim",
  ft = { "oven", "toml" },
  config = function()
    require("proofoven").setup({ bin = "oven", inlay_hints = true })
  end,
}
```

---

## 3. Git, GitHub & Terminal Diff Viewers (`editors/git/`)

- **GitHub Linguist (`.gitattributes`):** Configures syntax display for `.oven`, `.scenario.oven`, `.pohint`, and `.kitchen`, and marks generated trace and lock files (`*.oventrace.jsonl`, `proofoven.lock`) as `linguist-generated=true` for clean PR diffs.
- **`bat` and `git-delta`:** Uses the included Sublime Syntax v2 grammar (`editors/git/ProofOven.sublime-syntax`) for rich terminal syntax highlighting.

```bash
mkdir -p "$(bat --config-dir)/syntaxes"
cp editors/git/ProofOven.sublime-syntax "$(bat --config-dir)/syntaxes/"
bat cache --build
```

Use `--map-syntax "*.kitchen:TOML"` in your `bat` / `git-delta` config to highlight `ProofOven.kitchen` manifests cleanly.

---

## 4. ProofOven Language Server (`oven lsp`)

Start the LSP server over standard I/O:

```bash
oven lsp --stdio
```

The `--stdio` flag is accepted and defaults to `true`; the server always communicates over stdio. It is a small hand-rolled JSON-RPC 2.0 loop with no external LSP/salsa dependencies. Content is cached per document by BLAKE3 digest (identical `didChange` text is a cache hit), and every changed document is re-parsed and fully re-checked rather than incrementally recomputed.

### Features Provided by `oven lsp`

The server advertises `textDocumentSync: 1` (full document sync), `hoverProvider`, `documentSymbolProvider`, `inlayHintProvider`, `codeLensProvider`, and `codeActionProvider` with the `refactor.rewrite` and `quickfix` kinds.

| Feature | Description |
| :--- | :--- |
| **Full-Document Diagnostics** | `didOpen` / `didChange` / `didClose` publish diagnostics from syntax parsing, static checks, and adequacy gates (`lower_and_check`). Re-analysis is full-document after content changes; unchanged BLAKE3 digests reuse cached results |
| **Document Symbols (`textDocument/documentSymbol`)** | Hierarchical symbols for modules, schemes (with nested methods/aliases), algebras, assumptions, `impl` blocks, and top-level declarations (`protocol`, `functionality`, `theorem`, `lemma`, `struct`, `enum`, `const`, `stub`, `oracle`, `scenario`, `test`, `property`, `bench`, `zk_tx`, etc.) |
| **Hover Documentation & Types** | Shows IR summaries for functions/protocols/zk_tx/theorems (including Big-O and declaration status), scheme summaries and qualified scheme-member signatures/aliases, and stdlib primitive security metadata. It does not extract `///` doc comments |
| **Inlay Hints (`textDocument/inlayHint`)** | Text-pattern hints outside strings/comments for a fixed set: `==>` -> `⇒`, `<-$` -> `←$`, `->` -> `→`, `<=` -> `≤`, `>=` -> `≥`, `xor` -> `⊕`, `delta` -> `δ`, and `lambda` -> `λ`. The `proofoven.lsp.inlayMath` editor setting is not currently read by the server |
| **CodeLens** | Offers `▶ Bake Theorem (<name>)` (`proofoven.bakeTheorem` command) above `theorem` and `lemma` declarations only; scenario/test/protocol lenses are not emitted |
| **Code Actions (`textDocument/codeAction`)** | `refactor.rewrite`: ``Group into `scheme <Name>` `` for top-level complementary role-suffixed functions (e.g. `*_encrypt`/`*_decrypt`, `*_keygen`, `*_encapsulate`/`*_decapsulate`, `*_sign`/`*_verify`, `*_encode`/`*_decode`). `quickfix`: ``Convert `impl` block to `scheme` `` (attaching matching `W_IMPL_IGNORED` diagnostics when present). No generic XOR/domain-tag/primitive-migration quick-fixes are implemented |
| **No DAP Server** | The LSP does not implement Debug Adapter Protocol remote debugging and there is no `oven trace --dap-stdio` flag; use `oven trace --tui` for the local time-travel trace viewer |

---

## 5. ProofOven Studio (`studio/`, Tauri 2 Desktop Workbench)

ProofOven Studio ([`studio/`](https://github.com/Greenstan/ProofOven/blob/main/studio/README.md)) is a standalone **Tauri 2 + React + TypeScript + Vite** desktop workbench wired to the local `oven` CLI (`--format json`), with an automatic browser preview fallback when run via Vite dev server.

```bash
oven studio --check              # Verify Studio workspace, oven binary, bun/npm, and Lean 4 readiness
oven studio protocol.oven        # Launch Studio with a spec open
```

### Key Studio Capabilities

- **2-Way CST-Synced `ProtocolNodeComposer`:** Interactive visual protocol builder ([`ProtocolNodeComposer.tsx`](https://github.com/Greenstan/ProofOven/blob/main/studio/src/components/ProtocolNodeComposer.tsx)) for adding, editing, and reordering protocol `parties`, `round`/`phase` blocks, and directed message arrows with lossless bidirectional synchronization directly to the `.oven` source buffer (preserving indentation, comments, and trailing theorems) plus click-to-jump line navigation.
- **Interactive Visual Protocol Flow Diagram:** Live diagram canvas supporting both **Sequence Diagram** (message-exchange swimlanes across parties) and **Component Flow / Dataflow** (primitives and processing units) modes, with **click-to-jump** directly to the corresponding `.oven` source line and one-click **Export SVG**.
- **Clickable AES 4×4 `ActiveSBoxHeatmap`:** Interactive symmetric-cryptanalysis visualizer ([`ActiveSBoxHeatmap.tsx`](https://github.com/Greenstan/ProofOven/blob/main/studio/src/components/ActiveSBoxHeatmap.tsx)) rendering per-round 4×4 AES state matrices (with built-in **Wide Trail 6r**, **Diagonal 6r**, and **Integral 4r** presets alongside live spec inspection). Clicking any state byte cell displays its FIPS 197 `SubBytes` output, input/output differentials, DDT count, differential weight bits, LAT maximum bias, and cumulative 4-round wide-trail active S-box lower bounds.
- **41-Primitive Searchable Stdlib Picker:** Filterable palette covering stdlib primitives with one-click full snippet or import-only insertion and automatic duplicate-import detection.
- **One-Click Workbench Actions:** Run **Roast**, **Bake (L0–L3)**, **Trace `--into-primitives`**, **Estimate** (classical & quantum), **Cook LaTeX**, and **Doctor**, with integrated Proof DAG / Game-Hop Inspector and Bit-Security panels.

See also [CLI Commands Reference](commands.md) and [Diagnostics Reference](../reference/diagnostics.md).

## Further Reading

- [Language Server Protocol (LSP) Specification](https://microsoft.github.io/language-server-protocol/)
