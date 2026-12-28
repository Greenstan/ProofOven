// Parity test: the website tokenizer must agree with the VS Code TextMate grammar.
// Both are checked against the same scope assertions in editors/test/highlight.test.oven
// (the VS Code side runs via `vscode-tmgrammar-test`, see editors/README.md).
//
// Run with: bun run test   (from website/)
import { describe, expect, test } from 'bun:test'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { type OvenTokenKind, tokenizeOven } from '../src/lib/oven-highlight'

const FIXTURE = fileURLToPath(new URL('../../editors/test/highlight.test.oven', import.meta.url))

/** TextMate scope (most specific prefix first) -> website token kind. */
const SCOPE_TO_KIND: Array<[string, OvenTokenKind]> = [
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

function kindForScope(scope: string): OvenTokenKind {
  const hit = SCOPE_TO_KIND.find(([prefix]) => scope === prefix || scope.startsWith(prefix + '.'))
  if (!hit) throw new Error(`no website kind mapped for scope ${scope}`)
  return hit[1]
}

interface Assertion {
  line: number // index into source lines
  col: number
  len: number
  scope: string
  negate: boolean
  raw: string
}

function parseFixture(text: string): { source: string; assertions: Assertion[] } {
  const src: string[] = []
  const assertions: Assertion[] = []
  const lines = text.split('\n')
  lines.forEach((line, i) => {
    // `//   ^^^ scope` marks columns of the previous source line; `// <--- scope` marks from column 0
    const m = i > 0 ? /^\/\/(\s*)(\^+)\s+(-\s+)?(\S+)\s*$/.exec(line) : null
    const z = i > 0 ? /^\/\/\s*<(-+)\s+(-\s+)?(\S+)\s*$/.exec(line) : null
    if (!m && !z) {
      src.push(line)
      return
    }
    assertions.push({
      line: src.length - 1,
      col: m ? 2 + m[1].length : 0,
      len: m ? m[2].length : z![1].length,
      scope: m ? m[4] : z![3],
      negate: Boolean(m ? m[3] : z![2]),
      raw: line,
    })
  })
  return { source: src.join('\n'), assertions }
}

function kindsPerLine(source: string): OvenTokenKind[][] {
  const lines: OvenTokenKind[][] = [[]]
  for (const tok of tokenizeOven(source)) {
    for (const ch of tok.text) {
      if (ch === '\n') lines.push([])
      else lines[lines.length - 1].push(tok.kind)
    }
  }
  return lines
}

describe('oven-highlight parity with oven.tmLanguage.json', () => {
  const { source, assertions } = parseFixture(readFileSync(FIXTURE, 'utf8'))
  const kinds = kindsPerLine(source)
  const srcLines = source.split('\n')

  test('fixture has assertions', () => {
    expect(assertions.length).toBeGreaterThan(50)
  })

  test('tokens reproduce the source exactly (textarea overlay alignment)', () => {
    expect(tokenizeOven(source).map((t) => t.text).join('')).toBe(source)
  })

  for (const a of assertions) {
    const target = srcLines[a.line].slice(a.col, a.col + a.len)
    test(`${a.negate ? 'not ' : ''}${a.scope} :: "${target}" (line ${a.line + 1})`, () => {
      const want = kindForScope(a.scope)
      for (let c = a.col; c < a.col + a.len; c++) {
        const got = kinds[a.line][c]
        if (a.negate) expect(`${got}@${c}`).not.toBe(`${want}@${c}`)
        else expect(`${got}@${c}`).toBe(`${want}@${c}`)
      }
    })
  }
})
