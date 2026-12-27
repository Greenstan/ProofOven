// Lightweight syntax tokenizers for generated Lean 4 (.lean) and LaTeX (.tex)
// artifacts in the Playground viewer. Reuses the same .po-tok-* theme classes as OvenEditor.

import type { OvenToken, OvenTokenKind } from './oven-highlight'

const LEAN_DECL_WORDS = new Set([
  'import',
  'open',
  'namespace',
  'end',
  'section',
  'variable',
  'variables',
  'universe',
  'def',
  'noncomputable',
  'abbrev',
  'theorem',
  'lemma',
  'example',
  'axiom',
  'structure',
  'inductive',
  'class',
  'instance',
  'where',
  'extends',
  'deriving',
  'private',
  'protected',
  'partial',
  'opaque',
  'macro',
  'syntax',
  'elab',
  'notation',
  'infix',
  'infixl',
  'infixr',
  'prefix',
  'postfix',
  'set_option',
])

const LEAN_KEYWORD_WORDS = new Set([
  'by',
  'do',
  'let',
  'in',
  'have',
  'show',
  'from',
  'fun',
  'match',
  'with',
  'if',
  'then',
  'else',
  'for',
  'while',
  'return',
  'calc',
  'suffices',
  'intro',
  'intros',
  'exact',
  'apply',
  'rw',
  'simp',
  'rfl',
  'trivial',
  'sorry',
  'admit',
  'cases',
  'induction',
  'constructor',
  'ext',
  'ring',
  'omega',
  'linarith',
  'norm_num',
  'decide',
  'aesop',
  'unfold',
  'refine',
  'use',
  'obtain',
  'rcases',
  'left',
  'right',
  'assumption',
  'contradiction',
  'exists',
  'forall',
  'and',
  'or',
  'not',
])

const LEAN_TYPE_WORDS = new Set([
  'Type',
  'Prop',
  'Sort',
  'Nat',
  'Int',
  'Bool',
  'String',
  'Char',
  'ByteArray',
  'List',
  'Array',
  'Option',
  'Unit',
  'Empty',
  'Fin',
  'BitVec',
  'UInt8',
  'UInt16',
  'UInt32',
  'UInt64',
  'Float',
  'Real',
  'Complex',
  'ZMod',
  'Matrix',
  'Vector',
  'IO',
  'StateM',
  'Except',
  'PMF',
])

const LEAN_BOOL_WORDS = new Set(['true', 'false', 'True', 'False'])

const LEAN_RE =
  /--[^\n]*|\/-[\s\S]*?(?:-\/|$)|#(?:check|eval|print|reduce|exit|synth)\b|"(?:\\.|[^"\\])*"|@[A-Za-z_][A-Za-z0-9_.]*|\b0x[0-9A-Fa-f_]+\b|\b0b[01_]+\b|\b[0-9][0-9_]*\b|:=|->|→|<-|←|=>|⇒|<->|↔|∀|∃|λ|∧|∨|¬|≠|≤|≥|∈|∉|⊆|∪|∩|⊕|·|⟨|⟩|[A-Za-z_][A-Za-z0-9_']*/g

export function tokenizeLean(source: string): OvenToken[] {
  const tokens: OvenToken[] = []
  let lastIndex = 0
  LEAN_RE.lastIndex = 0
  let match: RegExpExecArray | null

  while ((match = LEAN_RE.exec(source)) !== null) {
    const start = match.index
    const text = match[0]
    if (start > lastIndex) {
      tokens.push({ kind: 'plain', text: source.slice(lastIndex, start) })
    }

    let kind: OvenTokenKind = 'plain'
    if (text.startsWith('--') || text.startsWith('/-')) {
      kind = 'comment'
    } else if (text.startsWith('"')) {
      kind = 'string'
    } else if (text.startsWith('#') || text.startsWith('@')) {
      kind = 'attribute'
    } else if (/^[0-9]/.test(text)) {
      kind = 'number'
    } else if (/^[A-Za-z_]/.test(text)) {
      if (LEAN_DECL_WORDS.has(text)) {
        kind = 'decl'
      } else if (LEAN_BOOL_WORDS.has(text)) {
        kind = 'boolean'
      } else if (LEAN_KEYWORD_WORDS.has(text)) {
        kind = 'keyword'
      } else if (LEAN_TYPE_WORDS.has(text)) {
        kind = 'type'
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

const LATEX_RE =
  /%[^\n]*|\\[A-Za-z@]+\*?|\\[^A-Za-z\s]|\$\$|\$|\[|\]|\{|\}|&|\\\\/g

const LATEX_ENV_CMDS = new Set([
  '\\begin',
  '\\end',
  '\\usepackage',
  '\\documentclass',
  '\\newcommand',
  '\\renewcommand',
  '\\section',
  '\\subsection',
  '\\subsubsection',
  '\\caption',
  '\\label',
])

export function tokenizeLatex(source: string): OvenToken[] {
  const tokens: OvenToken[] = []
  let lastIndex = 0
  LATEX_RE.lastIndex = 0
  let match: RegExpExecArray | null

  while ((match = LATEX_RE.exec(source)) !== null) {
    const start = match.index
    const text = match[0]
    if (start > lastIndex) {
      tokens.push({ kind: 'plain', text: source.slice(lastIndex, start) })
    }

    let kind: OvenTokenKind = 'plain'
    if (text.startsWith('%')) {
      kind = 'comment'
    } else if (LATEX_ENV_CMDS.has(text)) {
      kind = 'decl'
    } else if (text.startsWith('\\')) {
      kind = 'fn'
    } else if (text === '$' || text === '$$' || text === '&') {
      kind = 'operator'
    } else {
      kind = 'attribute'
    }

    tokens.push({ kind, text })
    lastIndex = start + text.length
  }

  if (lastIndex < source.length) {
    tokens.push({ kind: 'plain', text: source.slice(lastIndex) })
  }
  return tokens
}
