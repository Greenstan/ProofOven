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
  // Contextual kinds (mirror the contextual scopes in oven.tmLanguage.json)
  | 'strategy' // support.function.strategy      — `by reduce`, `by egg`, ...
  | 'assumption' // support.class.assumption     — `assuming DDH(G)`, `Adv(DDH(G))`
  | 'game' // entity.name.type.game              — `Real_X ~= Ideal_Y`, `~> H1`
  | 'entity' // entity.name.type                 — declared protocol/module/functionality names
  | 'namespace' // entity.name.namespace         — `Curve.`, `std.crypto.`
  | 'constant' // constant.language / constant.other.member — `PPT`, `br-fixed`, `Curve.P192`
  | 'modifier' // storage.modifier               — `malicious`, `static`, `classical`, `corrupt`
  | 'threat-text' // string.unquoted.threat      — free-form threat description
  | 'field' // keyword.other.refine-field        — `target:`, `params:`
  | 'unit' // keyword.other.unit                 — `bits`
  | 'model' // support.type.model                — `ROM(H)`, `QROM(H)`
  | 'param' // variable.parameter                — `secparam lambda`, `n = 256` in refine
  | 'estimator' // support.constant.estimator    — `= PollardRho`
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
  'proof',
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
  'Lattice',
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

// --- Contextual vocabularies (keep in sync with editors/vscode/syntaxes/oven.tmLanguage.json) ---

const STRATEGIES = new Set([
  'reduce',
  'egg',
  'canonicalize',
  'hybrid',
  'bad_event',
  'h_coeff',
  'indiff',
  'agm',
  'ggm',
  'stat_tvd',
  'renyi',
  'qrom_o2h',
  'forking',
  'tree_forking',
  'induct',
  'sim_synth',
  'admit',
  'lean',
])

const MODEL_WORDS = new Set(['ROM', 'QROM', 'AGM', 'GGM', 'LazyRO'])

const SCHEME_KINDS = new Set(['SymEnc', 'PKE', 'KEM', 'Sig', 'MAC', 'Hash', 'Codec', 'BlockCipher'])

const SHORTHAND_EXCLUDED = new Set([
  'if',
  'else',
  'while',
  'for',
  'match',
  'loop',
  'return',
  'verify',
  'assert',
  'require',
  'abort',
  'fn',
  'let',
  'mut',
  'on',
  'on_heal',
  'case',
  'phase',
  'round',
  'party',
  'attack',
  'test',
  'property',
  'bench',
  'game',
  'scheme',
  'protocol',
  'functionality',
  'simulator',
  'scenario',
  'theorem',
  'lemma',
  'reduction',
  'struct',
  'enum',
  'module',
  'impl',
  'stub',
  'oracle',
  'assumption',
  'algebra',
  'sbox',
  'zk_tx',
  'contract',
  'detector',
  'attack_model',
  'refine',
  'sketch',
  'when',
  'with',
  'using',
  'by',
  'claim',
  'assuming',
  'requires',
  'threat',
  'import',
  'admit',
])

const SHORTHAND_METHOD_RE =
  /^[ \t]+([A-Za-z_][A-Za-z0-9_]*)\s*\((?:[^()\n]|\([^()\n]*\))*\)\s*(?:->[^:{\n]+)?\s*[:{]/

const TYPE_DECL_WORDS = new Set([
  'module',
  'protocol',
  'functionality',
  'simulator',
  'scenario',
  'scheme',
  'struct',
  'enum',
  'assumption',
  'contract',
  'zk_tx',
  'detector',
  'attack_model',
  'algebra',
])

const THREAT_RE =
  /\b(?:PPT|QPT|unbounded)\b|\b(?:semi-honest|honest-but-curious|malicious|covert|passive|active|static|adaptive|Mobile)\b|\b[0-9]+-of-[0-9]+\b|\bin\b|\b(?:ROM|QROM|AGM|GGM|LazyRO)(?=\s*\()|\b0x[0-9A-Fa-f_]+(?::[0-9]+)?\b|\b[0-9][0-9_]*(?::[0-9]+)?\b/g

const TOKEN_RE =
  /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)|\b(?:hex|HEX)"(?:\\.|[^"\\])*"|"(?:\\.|[^"\\])*"|@[A-Za-z_][A-Za-z0-9_]*|\b0x[0-9A-Fa-f_]+(?::[0-9]+)?\b|\b0b[01_]+(?::[0-9]+)?\b|\b[0-9][0-9_]*\.[0-9][0-9_]*(?:[eE][+-]?[0-9]+)?\b|\b[0-9][0-9_]*(?::[0-9]+)?\b|<-\$|←\$|<==>|==>|~>|~=_c\b|~=_s\b|≈_c\b|≈_s\b|~=|≈|===|≡|->|=>|<-|→|\|>|<<<|>>>|<<=|>>=|<<|>>|\^\^|\|\||&&|<=|>=|==|!=|\.\.=|\.\.|\+=|-=|\*=|\/=|%=|&=|\|=|⊕|\^|\||&|~|\bxor=|\b(?:br-fixed|mw-workfactor)\b|[A-Za-z_][A-Za-z0-9_]*|[()[\]{},:.=]/g

const IDENT_START = /^[A-Za-z_]/
const PUNCT = new Set(['(', ')', '[', ']', '{', '}', ',', ':', '.', '='])

type Mode =
  | 'normal'
  | 'import'
  | 'import-assump'
  | 'assume'
  | 'claim'
  | 'reduction'
  | 'reduction-for'
  | 'scheme'
  | 'scheme-is'

interface LineState {
  /** Indentation of the enclosing `refine` line, or null outside a refine block. */
  refineIndent: number | null
}

function indentOf(line: string): number {
  return line.length - line.trimStart().length
}

/** Classify a word exactly like the non-contextual rules of the TextMate grammar. */
function baseKind(text: string, rest: string): OvenTokenKind {
  if (DECL_WORDS.has(text)) return 'decl'
  if (BOOL_WORDS.has(text)) return 'boolean'
  if (KEYWORD_WORDS.has(text)) return 'keyword'
  if (TYPE_WORDS.has(text) || /^(?:Z|F)_[0-9A-Za-z]+$/.test(text) || (text === 'Z' && /^\s*\(/.test(rest)))
    return 'type'
  if (BUILTIN_FNS.has(text)) return 'builtin'
  if (/^\s*\(/.test(rest)) return 'fn'
  return 'plain'
}

function tokenizeLine(line: string, state: LineState, out: OvenToken[]): void {
  const push = (kind: OvenTokenKind, text: string) => {
    if (text) out.push({ kind, text })
  }

  const inRefine = state.refineIndent !== null
  const trimmed = line.trim()
  // `estimators:` entry — `DLOG(G) = PollardRho`
  const estimator = inRefine
    ? /^[ \t]*([A-Za-z_][A-Za-z0-9_.]*)\([^)]*\)\s*=\s*([A-Za-z_][A-Za-z0-9_/]*)\s*(?:\/\/.*)?$/.exec(line)
    : null
  // A hop chain starts with a lone game name on its own line.
  const loneGame = /^((?:Real|Ideal|Hyb)[A-Za-z0-9_]*|[HG][0-9][A-Za-z0-9_]*)\s*(?:\/\/.*)?$/.test(trimmed)
  // Indented shorthand scheme method head: `  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:`
  const shorthandMatch = !inRefine ? SHORTHAND_METHOD_RE.exec(line) : null
  const shorthandMethod =
    shorthandMatch && !SHORTHAND_EXCLUDED.has(shorthandMatch[1]) ? shorthandMatch[1] : null

  let mode: Mode = 'normal'
  let depth = 0 // paren depth since the start of the current region
  let advDepth = -1 // depth just inside `Adv(`
  let prev = '' // previous significant token
  let prevPrev = ''
  let carry: OvenTokenKind | null = null // kind continued across `A.B` chains
  let afterRealizes = false
  let afterClaimIs = false
  let reduceTarget = false
  let firstWord = true

  TOKEN_RE.lastIndex = 0
  let last = 0
  let m: RegExpExecArray | null
  while ((m = TOKEN_RE.exec(line)) !== null) {
    const start = m.index
    const text = m[0]
    push('plain', line.slice(last, start))
    last = start + text.length
    const rest = line.slice(last)

    // ---- comments / strings / attributes ------------------------------------------
    if (text.startsWith('//') || text.startsWith('/*')) {
      push('comment', text)
      continue
    }
    if (text.startsWith('hex"') || text.startsWith('HEX"')) {
      // hex"..." literal: the hex digits are numbers, like constant.numeric.hex in the grammar
      push('string', text.slice(0, 4))
      const body = text.slice(4)
      const re = /[0-9A-Fa-f_]+/g
      let hl = 0
      let hm: RegExpExecArray | null
      while ((hm = re.exec(body)) !== null) {
        push('string', body.slice(hl, hm.index))
        push('number', hm[0])
        hl = hm.index + hm[0].length
      }
      push('string', body.slice(hl))
      prevPrev = prev
      prev = text
      continue
    }
    if (text.startsWith('"')) {
      push('string', text)
      prevPrev = prev
      prev = text
      continue
    }
    if (text.startsWith('@')) {
      push('attribute', text)
      continue
    }

    // ---- `threat` takes the rest of the line as free text ------------------------
    if (text === 'threat') {
      push('keyword', text)
      let i = last
      const colon = /^\s*:/.exec(line.slice(i))
      if (colon) {
        push('plain', colon[0])
        i += colon[0].length
      }
      const cm = line.indexOf('//', i)
      const endText = cm === -1 ? line.length : cm
      const body = line.slice(i, endText)
      THREAT_RE.lastIndex = 0
      let bl = 0
      let tm: RegExpExecArray | null
      while ((tm = THREAT_RE.exec(body)) !== null) {
        push('threat-text', body.slice(bl, tm.index))
        const w = tm[0]
        let k: OvenTokenKind
        if (/^(?:PPT|QPT|unbounded)$/.test(w)) k = 'constant'
        else if (/^[0-9]+-of-[0-9]+$/.test(w) || /^[0-9]/.test(w)) k = 'number'
        else if (w === 'in') k = 'keyword'
        else if (MODEL_WORDS.has(w)) k = 'model'
        else k = 'modifier'
        push(k, w)
        bl = tm.index + w.length
      }
      push('threat-text', body.slice(bl))
      push('comment', line.slice(endText))
      return
    }

    // ---- punctuation / operators --------------------------------------------------
    if (text === 'xor=') {
      push('operator', text)
      prevPrev = prev
      prev = text
      continue
    }
    if (!IDENT_START.test(text) && !/^[0-9]/.test(text)) {
      if (
        (text === ':' || text === '{') &&
        depth === 0 &&
        (mode === 'reduction' || mode === 'reduction-for' || mode === 'scheme' || mode === 'scheme-is')
      ) {
        mode = 'normal'
      }
      if (text === '(' || text === '[' || text === '{') depth++
      if (text === ')' || text === ']' || text === '}') {
        if (advDepth !== -1 && depth === advDepth) advDepth = -1
        depth = Math.max(0, depth - 1)
      }
      // In `refine`, `=` binds a parameter / estimator (keyword.operator.assignment)
      const isOp = !PUNCT.has(text) || (text === '=' && inRefine)
      // The `.` inside a dotted assumption / reduction name belongs to that name
      const chainDot = text === '.' && (carry === 'assumption' || carry === 'fn')
      push(chainDot ? (carry as OvenTokenKind) : isOp ? 'operator' : 'plain', text)
      if (text !== '.') carry = null
      prevPrev = prev
      prev = text
      continue
    }

    // ---- numbers (+ `128 bits` in refine) ----------------------------------------
    if (/^[0-9]/.test(text)) {
      push('number', text)
      prevPrev = prev
      prev = text
      firstWord = false
      continue
    }

    // ---- words --------------------------------------------------------------------
    let kind: OvenTokenKind | null = null
    const nextIsParen = /^\s*\(/.test(rest)
    const followedByDot = /^\.[A-Za-z_]/.test(rest)
    const startsLine = firstWord
    firstWord = false

    if (carry && prev === '.') {
      kind = carry
    } else if (estimator && startsLine) {
      kind = 'assumption'
    } else if (estimator && text === estimator[2] && /^\s*(?:\/\/.*)?$/.test(rest)) {
      kind = 'estimator'
    } else if (text === 'import') {
      kind = 'keyword'
      mode = 'import'
    } else if (mode === 'import' || mode === 'import-assump') {
      if (text === 'assump' && /^\s*\./.test(rest) && mode === 'import') {
        kind = 'namespace'
        mode = 'import-assump'
      } else if (mode === 'import-assump') kind = 'assumption'
      else if (/^\s*\./.test(rest) || /^[A-Z]/.test(text)) kind = 'namespace'
      else kind = 'fn'
    } else if (
      depth === 0 &&
      mode === 'normal' &&
      (text === 'assuming' || (text === 'requires' && /^\s+[A-Z]/.test(rest)))
    ) {
      kind = 'keyword'
      mode = 'assume'
      depth = 0
    } else if (mode === 'normal' && text === 'claim' && /^\s*:/.test(rest)) {
      kind = 'keyword'
      mode = 'claim'
      depth = 0
    } else if (depth === 0 && mode === 'normal' && text === 'reduction' && /^\s+[A-Za-z_]/.test(rest)) {
      kind = 'decl'
      mode = 'reduction'
      depth = 0
    } else if (mode === 'reduction' && depth === 0) {
      if (prev === 'reduction') {
        kind = 'fn'
      } else if (text === 'for') {
        kind = 'keyword'
        mode = 'reduction-for'
      }
    } else if (mode === 'reduction-for' && depth === 0) {
      kind = 'assumption'
    } else if (depth === 0 && mode === 'normal' && text === 'scheme' && /^\s+[A-Za-z_]/.test(rest)) {
      kind = 'decl'
      mode = 'scheme'
      depth = 0
    } else if (mode === 'scheme' && depth === 0) {
      if (prev === 'scheme') {
        kind = 'entity'
      } else if (text === 'is') {
        kind = 'keyword'
        mode = 'scheme-is'
      }
    } else if (mode === 'scheme-is' && depth === 0) {
      kind = SCHEME_KINDS.has(text) ? 'type' : 'plain'
    } else if (text === 'Adv' && nextIsParen) {
      kind = 'builtin'
      advDepth = depth + 1
    } else if (text === 'Pr' && /^\s*\[/.test(rest)) {
      kind = 'builtin'
    } else if (advDepth !== -1 && depth === advDepth) {
      kind = 'assumption'
    } else if (mode === 'assume' && depth === 0) {
      kind = 'assumption'
    } else if (mode === 'claim' && depth === 0) {
      if (text === 'realizes') {
        kind = 'keyword'
        afterRealizes = true
      } else if (afterRealizes) {
        kind = 'entity'
        afterRealizes = false
      } else if (text === 'is' && /^\s+[A-Za-z_]/.test(rest)) {
        kind = 'keyword'
        afterClaimIs = true
      } else if (afterClaimIs) {
        kind = 'assumption'
        afterClaimIs = false
      } else kind = 'game'
    } else if (inRefine && startsLine && /^\s*:(?!:)/.test(rest)) {
      kind = 'field'
    } else if (inRefine && /^(?:classical|quantum|pq)$/.test(text) && /^\s+[0-9]/.test(rest)) {
      kind = 'modifier'
    } else if (inRefine && /^bits?$/.test(text) && /^[0-9]/.test(prev)) {
      kind = 'unit'
    } else if (inRefine && (text === 'br-fixed' || text === 'mw-workfactor')) {
      kind = 'constant'
    } else if (inRefine && prev === 'refine') {
      kind = 'fn'
    } else if (inRefine && /^\s*=(?!=)/.test(rest)) {
      kind = 'param'
    } else if (reduceTarget) {
      kind = 'assumption'
    } else if (prev === 'by' && STRATEGIES.has(text)) {
      kind = 'strategy'
    } else if (prev === 'using' && !/^(?:\.[A-Za-z_][A-Za-z0-9_]*)*\s*=(?!=)/.test(rest)) {
      kind = 'fn'
    } else if (prev === '~>' || (prev === 'game' && prevPrev !== '.')) {
      kind = 'game'
    } else if ((text === 'Real' || text === 'Ideal') && nextIsParen) {
      kind = 'game'
    } else if (loneGame && startsLine) {
      kind = 'game'
    } else if (prev === 'case' && (text === 'honest' || text === 'corrupt')) {
      kind = 'modifier'
    } else if (MODEL_WORDS.has(text) && nextIsParen) {
      kind = 'model'
    } else if (prev === 'theorem' || prev === 'lemma') {
      kind = 'fn'
    } else if (TYPE_DECL_WORDS.has(prev)) {
      kind = 'entity'
    } else if (prev === 'secparam') {
      kind = 'param'
    } else if (shorthandMethod !== null && startsLine && mode === 'normal' && text === shorthandMethod) {
      kind = 'fn'
    } else if (/^[A-Z]/.test(text) && followedByDot && prev !== '.') {
      kind = 'namespace'
      // `Curve.P192`: a capitalised member that is not called and not chained further
      carry = /^\.[A-Z][A-Za-z0-9_]*\b(?!\s*\(|\.)/.test(rest) ? 'constant' : null
    }

    if (kind === null) kind = baseKind(text, rest)

    // `by reduce X`: the next word names the reduced assumption
    reduceTarget = kind === 'strategy' && text === 'reduce' && /^\s+[A-Za-z_]/.test(rest)

    // Dotted chains keep the kind of their head (`ZKP.KnowledgeSoundness`, `using ZKP.HVZK`);
    // a namespace may hand `constant` to its member (`Curve.P192`).
    if (kind === 'namespace') {
      // carry already set above when the member is a constant
    } else if (followedByDot && (kind === 'assumption' || (kind === 'fn' && (prev === 'using' || carry === 'fn')))) {
      carry = kind
    } else {
      carry = null
    }

    push(kind, text)
    prevPrev = prev
    prev = text
  }
  push('plain', line.slice(last))
}

export function tokenizeOven(source: string): OvenToken[] {
  const tokens: OvenToken[] = []
  const state: LineState = { refineIndent: null }
  const lines = source.split('\n')
  let inBlockComment = false

  for (let i = 0; i < lines.length; i++) {
    let line = lines[i]
    const nl = i < lines.length - 1 ? '\n' : ''

    // Block comments may span lines: consume up to the closing `*/`.
    if (inBlockComment) {
      const close = line.indexOf('*/')
      if (close === -1) {
        tokens.push({ kind: 'comment', text: line + nl })
        continue
      }
      tokens.push({ kind: 'comment', text: line.slice(0, close + 2) })
      line = line.slice(close + 2)
      inBlockComment = false
    }

    // `refine` blocks end at the next non-blank line indented no deeper than `refine`.
    if (state.refineIndent !== null && line.trim() !== '' && indentOf(line) <= state.refineIndent) {
      state.refineIndent = null
    }
    if (/^[ \t]*refine\b/.test(line)) state.refineIndent = indentOf(line)

    tokenizeLine(line, state, tokens)

    // Track an unterminated `/* ...` opened on this line.
    const lastOpen = line.lastIndexOf('/*')
    if (lastOpen !== -1 && line.indexOf('*/', lastOpen + 2) === -1 && !isInsideLineComment(line, lastOpen)) {
      inBlockComment = true
    }
    if (nl) tokens.push({ kind: 'plain', text: nl })
  }

  return tokens
}

function isInsideLineComment(line: string, idx: number): boolean {
  const lc = line.indexOf('//')
  return lc !== -1 && lc < idx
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
