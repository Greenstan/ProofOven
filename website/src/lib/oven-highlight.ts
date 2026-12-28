// Lightweight, exact .oven syntax tokenizer mirroring editors/vscode/syntaxes/oven.tmLanguage.json.
// Used for live zero-latency syntax highlighting in the browser Playground editor.

export type OvenTokenKind =
  | 'comment'
  | 'string'
  | 'attribute'
  | 'decl'
  | 'keyword'
  | 'boolean'
  | 'operator'
  | 'number'
  | 'type'
  | 'builtin'
  | 'fn'
  | 'plain'

export interface OvenToken {
  kind: OvenTokenKind
  text: string
}

const DECL_WORDS = new Set([
  'level',
  'module',
  'secparam',
  'const',
  'type',
  'field',
  'struct',
  'enum',
  'algebra',
  'sbox',
  'scheme',
  'impl',
  'stub',
  'oracle',
  'oracle_model',
  'assumption',
  'functionality',
  'protocol',
  'zk_tx',
  'contract',
  'game',
  'simulator',
  'scenario',
  'detector',
  'attack_model',
  'test',
  'property',
  'bench',
  'lemma',
  'theorem',
  'proof',
  'refine',
  'sketch',
])

const KEYWORD_WORDS = new Set([
  'import',
  'fn',
  'let',
  'mut',
  'if',
  'then',
  'else',
  'match',
  'for',
  'while',
  'loop',
  'break',
  'continue',
  'in',
  'return',
  'verify',
  'abort',
  'send',
  'recv',
  'round',
  'phase',
  'party',
  'parties',
  'on',
  'case',
  'using',
  'with',
  'replace',
  'step',
  'state',
  'leakage',
  'input',
  'inputs',
  'output',
  'leak',
  'deliver',
  'require',
  'requires',
  'assuming',
  'realizes',
  'threat',
  'oracles',
  'channels',
  'public',
  'private',
  'claim',
  'bound',
  'check_bound',
  'by',
  'loss',
  'admit',
  'declassify',
  'erase',
  'discard',
  'apply',
  'ctrl',
  'adjoint',
  'measure',
  'measure_proj',
  'where',
  'decreases',
  'expected_iters',
  'expect',
  'attack',
  'print',
  'log',
  'assert',
  'yield',
  'time',
  'bigo',
  'plot',
  // word operators
  'and',
  'or',
  'not',
  'xor',
  'inter',
  'union',
  'tensor',
  'after',
  'clmul',
  'forall',
  'exists',
])

const BOOL_WORDS = new Set(['true', 'false', 'empty_set'])

const TYPE_WORDS = new Set([
  'Bits',
  'Byte',
  'Word',
  'Nat',
  'Int',
  'Bool',
  'Str',
  'Real',
  'Complex',
  'Float',
  'FixedPoint',
  'Field',
  'Matrix',
  'Qubit',
  'QReg',
  'Share',
  'Circuit',
  'GF',
  'PrimeOrderGroup',
  'PartyView',
  'RandomOracle',
  'L0',
  'L1',
  'L2',
  'L3',
])

const BUILTIN_FNS = new Set([
  'chunks',
  'flatten',
  'reshape',
  'rotl',
  'rotr',
  'map2d',
  'map_deep',
  'transpose',
  'det',
])

const TOKEN_RE =
  /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)|\b(?:hex|HEX)"(?:\\.|[^"\\])*"|"(?:\\.|[^"\\])*"|@[A-Za-z_][A-Za-z0-9_]*|\b0x[0-9A-Fa-f_]+(?::[0-9]+)?\b|\b0b[01_]+(?::[0-9]+)?\b|\b[0-9][0-9_]*\.[0-9][0-9_]*(?:[eE][+-]?[0-9]+)?\b|\b[0-9][0-9_]*(?::[0-9]+)?\b|<-\$|←\$|<==>|==>|~>|~=|->|=>|<-|→|\|>|<<<|>>>|<<=|>>=|<<|>>|\^\^|\|\||&&|<=|>=|==|!=|\.\.=|\.\.|\+=|-=|\*=|\/=|%=|&=|\|=|⊕|[A-Za-z_][A-Za-z0-9_]*/g

export function tokenizeOven(source: string): OvenToken[] {
  const tokens: OvenToken[] = []
  let lastIndex = 0

  TOKEN_RE.lastIndex = 0
  let match: RegExpExecArray | null

  while ((match = TOKEN_RE.exec(source)) !== null) {
    const start = match.index
    const text = match[0]

    if (start > lastIndex) {
      tokens.push({ kind: 'plain', text: source.slice(lastIndex, start) })
    }

    let kind: OvenTokenKind = 'plain'

    if (text.startsWith('//') || text.startsWith('/*')) {
      kind = 'comment'
    } else if (
      text.startsWith('"') ||
      text.startsWith('hex"') ||
      text.startsWith('HEX"')
    ) {
      kind = 'string'
    } else if (text.startsWith('@')) {
      kind = 'attribute'
    } else if (/^[0-9]/.test(text)) {
      kind = 'number'
    } else if (/^[A-Za-z_]/.test(text)) {
      if (DECL_WORDS.has(text)) {
        kind = 'decl'
      } else if (BOOL_WORDS.has(text)) {
        kind = 'boolean'
      } else if (KEYWORD_WORDS.has(text)) {
        kind = 'keyword'
      } else if (
        TYPE_WORDS.has(text) ||
        /^(?:Z|F)_[0-9A-Za-z]+$/.test(text) ||
        (text === 'Z' && /^\s*\(/.test(source.slice(start + text.length)))
      ) {
        kind = 'type'
      } else if (BUILTIN_FNS.has(text)) {
        kind = 'builtin'
      } else if (/^\s*\(/.test(source.slice(start + text.length))) {
        kind = 'fn'
      } else {
        kind = 'plain'
      }
    } else {
      kind = 'operator'
    }

    tokens.push({ kind, text })
    lastIndex = start + text.length
  }

  if (lastIndex < source.length) {
    tokens.push({ kind: 'plain', text: source.slice(lastIndex) })
  }

  return tokens
}

function escapeHtml(text: string): string {
  return text
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
}

/**
 * Render `.oven` source code to build-time syntax-highlighted HTML using the
 * exact ProofOven token classes (`.po-tok-*`) styled for both light and dark themes.
 */
export function highlightOvenCode(source: string): string {
  const tokens = tokenizeOven(source)
  const inner = tokens
    .map((tok) => {
      const escaped = escapeHtml(tok.text)
      if (tok.kind === 'plain') return escaped
      return `<span class="po-tok-${tok.kind}">${escaped}</span>`
    })
    .join('')
  return `<pre class="shiki po-oven-code"><code>${inner}</code></pre>`
}
