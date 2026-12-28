// Parity test: the website tokenizer must agree with the VS Code TextMate grammar.
// Both are checked against the same scope assertions in editors/test/highlight.test.oven
// (the VS Code side runs via `vscode-tmgrammar-test`, see editors/README.md).
//
// Run with: bun run test   (from website/)
import { describe, expect, test } from 'bun:test'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { CONTEXTUAL_KEYWORDS, HARD_KEYWORDS, KEYWORD_REFERENCE } from '../src/lib/keyword-reference'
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

describe('typed indistinguishability operators & reduction syntax', () => {
  test('ASCII and Unicode indistinguishability operators tokenize as single operator tokens', () => {
    const ops = ['~=_c', '~=_s', '===', '≈_c', '≈_s', '≡', '~=', '≈', '==']
    for (const op of ops) {
      const toks = tokenizeOven(`claim: A ${op} B`).filter((t) => t.text.trim() !== '')
      expect(toks.some((t) => t.kind === 'operator' && t.text === op)).toBe(true)
    }
  })

  test('~=_c and ~=_s do not over-match identifier suffixes', () => {
    const toks = tokenizeOven('A ~=_cat B').filter((t) => t.text.trim() !== '')
    expect(toks.some((t) => t.kind === 'operator' && t.text === '~=')).toBe(true)
    expect(toks.some((t) => t.text === '_cat')).toBe(true)
  })

  test('reduction is contextual and keeps HARD_KEYWORDS unchanged', () => {
    const declToks = tokenizeOven('reduction Red_PRF(f) for PRF:').filter((t) => t.text.trim() !== '')
    expect(declToks[0]).toEqual({ kind: 'decl', text: 'reduction' })
    expect(declToks[1]).toEqual({ kind: 'fn', text: 'Red_PRF' })
    expect(declToks.find((t) => t.text === 'for')).toEqual({ kind: 'keyword', text: 'for' })
    expect(declToks.find((t) => t.text === 'PRF')).toEqual({ kind: 'assumption', text: 'PRF' })

    const varToks = tokenizeOven('reduction = 2').filter((t) => t.text.trim() !== '')
    expect(varToks[0]).toEqual({ kind: 'plain', text: 'reduction' })

    expect(HARD_KEYWORDS.length).toBe(26)
    expect(HARD_KEYWORDS).not.toContain('reduction')
    expect(CONTEXTUAL_KEYWORDS).toContain('reduction')
    expect(KEYWORD_REFERENCE.reduction?.kind).toBe('contextual')
  })
})

describe('J.7-6 canonical keywords, TOOL-20, and contextual `is` (Spec 13 + Spec 15 D12)', () => {
  test('phantom oracle_model is removed and proof is a clause keyword, not a top-level decl', () => {
    const omToks = tokenizeOven('oracle_model Foo:').filter((t) => t.text.trim() !== '')
    expect(omToks[0]).toEqual({ kind: 'plain', text: 'oracle_model' })
    expect(KEYWORD_REFERENCE.oracle_model).toBeUndefined()

    const proofToks = tokenizeOven('proof:').filter((t) => t.text.trim() !== '')
    expect(proofToks[0]).toEqual({ kind: 'keyword', text: 'proof' })
    expect(KEYWORD_REFERENCE.proof?.kind).toBe('contextual')
  })

  test('`is` highlights only in scheme heads and theorem claims, never as a variable', () => {
    const schemeToks = tokenizeOven('scheme Shift(n: Nat = 26) is SymEnc + MAC:').filter((t) => t.text.trim() !== '')
    expect(schemeToks[0]).toEqual({ kind: 'decl', text: 'scheme' })
    expect(schemeToks[1]).toEqual({ kind: 'entity', text: 'Shift' })
    expect(schemeToks.find((t) => t.text === 'is')).toEqual({ kind: 'keyword', text: 'is' })
    expect(schemeToks.find((t) => t.text === 'SymEnc')).toEqual({ kind: 'type', text: 'SymEnc' })
    expect(schemeToks.find((t) => t.text === 'MAC')).toEqual({ kind: 'type', text: 'MAC' })

    const claimToks = tokenizeOven('claim: ElGamal(G) is std.notions.IND_CPA').filter((t) => t.text.trim() !== '')
    expect(claimToks[0]).toEqual({ kind: 'keyword', text: 'claim' })
    expect(claimToks.find((t) => t.text === 'ElGamal')).toEqual({ kind: 'game', text: 'ElGamal' })
    expect(claimToks.find((t) => t.text === 'is')).toEqual({ kind: 'keyword', text: 'is' })
    expect(claimToks.find((t) => t.text === 'IND_CPA')).toEqual({ kind: 'assumption', text: 'IND_CPA' })

    const varToks = tokenizeOven('is = 1').filter((t) => t.text.trim() !== '')
    expect(varToks[0]).toEqual({ kind: 'plain', text: 'is' })

    const paramToks = tokenizeOven('scheme Foo(is: Int):').filter((t) => t.text.trim() !== '')
    expect(paramToks.find((t) => t.text === 'is')).toEqual({ kind: 'plain', text: 'is' })

    const claimArgToks = tokenizeOven('claim: f(is) ~= Ideal').filter((t) => t.text.trim() !== '')
    expect(claimArgToks.find((t) => t.text === 'is')).toEqual({ kind: 'plain', text: 'is' })

    const kindVarToks = tokenizeOven('SymEnc = 1').filter((t) => t.text.trim() !== '')
    expect(kindVarToks[0]).toEqual({ kind: 'plain', text: 'SymEnc' })

    expect(KEYWORD_REFERENCE.is?.kind).toBe('contextual')
  })

  test('all TOOL-20 contextual keywords and scheme kinds are present', () => {
    const tool20 = [
      'cohort',
      'on_heal',
      'law',
      'properties',
      'view',
      'forbid',
      'min_bits',
      'synthesize',
      'realizing',
      'network',
      'forward',
      'inject',
      'when',
      'vary',
      'size',
      'into',
      'as',
      'max',
      'threshold',
      'proof',
    ]
    for (const kw of tool20) {
      const toks = tokenizeOven(`${kw} x`).filter((t) => t.text.trim() !== '')
      expect(toks[0]).toEqual({ kind: 'keyword', text: kw })
      expect(KEYWORD_REFERENCE[kw]?.kind).toBe('contextual')
    }

    for (const kind of ['SymEnc', 'PKE', 'KEM', 'Sig', 'MAC', 'Hash', 'Codec', 'BlockCipher']) {
      const toks = tokenizeOven(`scheme S is ${kind}:`).filter((t) => t.text.trim() !== '')
      expect(toks.find((t) => t.text === kind)).toEqual({ kind: 'type', text: kind })
      expect(KEYWORD_REFERENCE[kind]?.kind).toBe('contextual')
    }
  })

  test('shorthand scheme method heads, alias inverses, and control-flow exclusions (Spec 13 Step 1)', () => {
    const src = [
      'scheme MyShift(n: Nat = 26) is SymEnc:',
      '  keygen() -> Z_26:',
      '    k <-$ Z_26',
      '    return k',
      '  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:',
      '    if (n > 0):',
      '      return pt',
      '  encaps(pk: Bits(256)) -> (Bits(256), Bits(256)) {',
      '    return (pk, pk)',
      '  }',
      '  flatten(x: Bits(8)) -> Bits(8):',
      '    return x',
      '  decrypt = encrypt^-1',
    ].join('\n')

    const toks = tokenizeOven(src).filter((t) => t.text.trim() !== '')
    expect(toks.find((t) => t.text === 'keygen')).toEqual({ kind: 'fn', text: 'keygen' })
    expect(toks.find((t) => t.text === 'encrypt')).toEqual({ kind: 'fn', text: 'encrypt' })
    expect(toks.find((t) => t.text === 'encaps')).toEqual({ kind: 'fn', text: 'encaps' })
    expect(toks.find((t) => t.text === 'flatten')).toEqual({ kind: 'fn', text: 'flatten' })
    expect(toks.find((t) => t.text === 'if')).toEqual({ kind: 'keyword', text: 'if' })

    const aliasToks = tokenizeOven('  decrypt = encrypt^-1').filter((t) => t.text.trim() !== '')
    expect(aliasToks.find((t) => t.text === 'decrypt')).toEqual({ kind: 'plain', text: 'decrypt' })
    expect(aliasToks.find((t) => t.text === 'encrypt')).toEqual({ kind: 'plain', text: 'encrypt' })
    expect(aliasToks.find((t) => t.text === '^')).toEqual({ kind: 'operator', text: '^' })
    expect(aliasToks.find((t) => t.text === '1')).toEqual({ kind: 'number', text: '1' })

    for (const kw of ['if', 'while', 'for', 'match', 'return', 'verify', 'assert', 'on_heal']) {
      const kwToks = tokenizeOven(`  ${kw}(x):`).filter((t) => t.text.trim() !== '')
      expect(kwToks[0]).toEqual({ kind: 'keyword', text: kw })
    }
  })
})
