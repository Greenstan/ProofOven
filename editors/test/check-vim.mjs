#!/usr/bin/env node
// Check editors/neovim/syntax/oven.vim against the shared scope assertions in highlight.test.oven
// (the same fixture used for the VS Code grammar and the website tokenizer).
//
//   node editors/test/check-vim.mjs                 # fixture assertions
//   node editors/test/check-vim.mjs --dump a.oven   # print "<line>:<col> <group>" for a file
//
// Requires `nvim` on PATH.
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import path from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = path.dirname(fileURLToPath(import.meta.url))
const SYNTAX = path.join(here, '../neovim/syntax/oven.vim')
const FIXTURE = path.join(here, 'highlight.test.oven')

/** Vim syntax group -> shared token kind (same kinds as website/src/lib/oven-highlight.ts). */
export const GROUP_KIND = {
  ovenDecl: 'decl',
  ovenKeyword: 'keyword',
  ovenThreatIn: 'keyword',
  ovenClaimRealizes: 'keyword',
  ovenOperatorWord: 'keyword',
  ovenRefineUnit: 'unit',
  ovenBool: 'boolean',
  ovenType: 'type',
  ovenModel: 'model',
  ovenBuiltin: 'builtin',
  ovenClaimPr: 'builtin',
  ovenClaimAdv: 'builtin',
  ovenAttr: 'attribute',
  ovenSample: 'operator',
  ovenArrow: 'operator',
  ovenOp: 'operator',
  ovenPipe: 'operator',
  ovenCompoundAssign: 'operator',
  ovenRefineAssign: 'operator',
  ovenNumber: 'number',
  ovenHexDigits: 'number',
  ovenThreatThreshold: 'number',
  ovenFunc: 'fn',
  ovenReduction: 'fn',
  ovenReductionName: 'fn',
  ovenTheoremName: 'fn',
  ovenRefineTheorem: 'fn',
  ovenImportFn: 'fn',
  ovenHexString: 'string',
  ovenString: 'string',
  ovenComment: 'comment',
  ovenStrategy: 'strategy',
  ovenAssumption: 'assumption',
  ovenAssumptionName: 'assumption',
  ovenAssumptionName2: 'assumption',
  ovenEstimatorAssump: 'assumption',
  ovenGame: 'game',
  ovenClaimGame: 'game',
  ovenTypeDeclName: 'entity',
  ovenFunctionality: 'entity',
  ovenNamespace: 'namespace',
  ovenImportNs: 'namespace',
  ovenMember: 'constant',
  ovenThreatClass: 'constant',
  ovenRefineMetric: 'constant',
  ovenEstimatorName: 'estimator',
  ovenModifier: 'modifier',
  ovenThreatMode: 'modifier',
  ovenRefineModifier: 'modifier',
  ovenThreat: 'threat-text',
  ovenRefineField: 'field',
  ovenParam: 'param',
  ovenRefineParam: 'param',
}

const SCOPE_KIND = [
  ['support.function.strategy', 'strategy'],
  ['support.function.builtin', 'builtin'],
  ['support.class.assumption', 'assumption'],
  ['support.type.model', 'model'],
  ['support.type', 'type'],
  ['support.constant.estimator', 'estimator'],
  ['entity.name.type.game', 'game'],
  ['entity.name.type', 'entity'],
  ['entity.name.function', 'fn'],
  ['entity.name.namespace', 'namespace'],
  ['keyword.other.refine-field', 'field'],
  ['keyword.other.unit', 'unit'],
  ['keyword.declaration', 'decl'],
  ['keyword.control', 'keyword'],
  ['keyword.operator', 'operator'],
  ['storage.modifier', 'modifier'],
  ['string.unquoted.threat', 'threat-text'],
  ['constant.numeric', 'number'],
  ['constant.language', 'constant'],
  ['constant.other', 'constant'],
  ['variable.parameter', 'param'],
]
const kindForScope = (s) => {
  const hit = SCOPE_KIND.find(([p]) => s === p || s.startsWith(p + '.'))
  if (!hit) throw new Error(`unmapped scope ${s}`)
  return hit[1]
}

/** Return per-line arrays of Vim syntax group names (one entry per byte column). */
export function vimGroups(file) {
  const out = path.join(mkdtempSync(path.join(tmpdir(), 'oven-vim-')), 'groups.json')
  const lua = `
    local lines = vim.api.nvim_buf_get_lines(0, 0, -1, false)
    local res = {}
    for l = 1, #lines do
      local row = {}
      for c = 1, #lines[l] do
        row[c] = vim.fn.synIDattr(vim.fn.synID(l, c, 1), 'name')
      end
      res[l] = row
    end
    local f = io.open(${JSON.stringify(out)}, 'w')
    f:write(vim.json.encode(res))
    f:close()`
  execFileSync(
    'nvim',
    ['--headless', '--clean', '-n', file, '-c', 'syntax on', '-c', 'syntax clear | unlet! b:current_syntax', '-c', `source ${SYNTAX}`, '-c', `lua ${lua.replace(/\n/g, ' ')}`, '-c', 'qa!'],
    { stdio: ['ignore', 'ignore', 'inherit'] },
  )
  const rows = JSON.parse(readFileSync(out, 'utf8'))
  return rows.map((r) => (Array.isArray(r) ? r : Object.values(r ?? {})))
}

export const kindOfGroup = (g) => GROUP_KIND[g] ?? 'plain'

function parseFixture(text) {
  const src = []
  const assertions = []
  text.split('\n').forEach((line, i) => {
    // `//   ^^^ scope` marks columns of the previous source line; `// <--- scope` marks from column 0
    const m = i > 0 ? /^\/\/(\s*)(\^+)\s+(-\s+)?(\S+)\s*$/.exec(line) : null
    const z = i > 0 ? /^\/\/\s*<(-+)\s+(-\s+)?(\S+)\s*$/.exec(line) : null
    if (!m && !z) return void src.push(line)
    if (m) assertions.push({ line: src.length - 1, col: 2 + m[1].length, len: m[2].length, scope: m[4], negate: Boolean(m[3]) })
    else assertions.push({ line: src.length - 1, col: 0, len: z[1].length, scope: z[3], negate: Boolean(z[2]) })
  })
  return { source: src.join('\n'), assertions }
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) main()

function main() {
  const args = process.argv.slice(2)
  if (args[0] === '--dump') {
    const g = vimGroups(path.resolve(args[1]))
    g.forEach((row, l) => row.forEach((name, c) => console.log(`${l + 1}:${c} ${name || '-'}`)))
    process.exit(0)
  }

  const { source, assertions } = parseFixture(readFileSync(FIXTURE, 'utf8'))
  const tmp = path.join(mkdtempSync(path.join(tmpdir(), 'oven-vim-')), 'fixture.oven')
  writeFileSync(tmp, source)
  const groups = vimGroups(tmp)
  const srcLines = source.split('\n')
  let failed = 0
  for (const a of assertions) {
    const want = kindForScope(a.scope)
    for (let c = a.col; c < a.col + a.len; c++) {
      const g = groups[a.line]?.[c] ?? ''
      const got = kindOfGroup(g)
      if (a.negate ? got === want : got !== want) {
        failed++
        console.log(
          `✗ line ${a.line + 1} col ${c} "${srcLines[a.line].slice(a.col, a.col + a.len)}": ${a.negate ? 'not ' : ''}${want}, got ${got} (${g || 'none'})`,
        )
        break
      }
    }
  }
  console.log(failed ? `\n${failed} of ${assertions.length} assertions failed` : `✓ ${assertions.length} assertions passed (Vim)`)
  process.exit(failed ? 1 : 0)
}
