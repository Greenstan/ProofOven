import { useMemo, useRef, type KeyboardEvent } from 'react'
import { tokenizeOven } from '~/lib/oven-highlight'

interface EditorDiagnostic {
  severity: string
  line: number
}

interface OvenEditorProps {
  value: string
  onChange: (next: string) => void
  onRunShortcut: () => void
  diagnostics?: EditorDiagnostic[]
}

export function OvenEditor({
  value,
  onChange,
  onRunShortcut,
  diagnostics = [],
}: OvenEditorProps) {
  const preRef = useRef<HTMLPreElement | null>(null)
  const gutterRef = useRef<HTMLDivElement | null>(null)

  const lines = useMemo(() => value.split('\n'), [value])
  const tokens = useMemo(() => tokenizeOven(value), [value])

  const lineSeverity = useMemo(() => {
    const map = new Map<number, 'error' | 'warning'>()
    for (const d of diagnostics) {
      if (!d.line || d.line < 1) continue
      const prev = map.get(d.line)
      if (d.severity === 'error') {
        map.set(d.line, 'error')
      } else if (d.severity === 'warning' && prev !== 'error') {
        map.set(d.line, 'warning')
      }
    }
    return map
  }, [diagnostics])

  const syncScroll = (target: HTMLTextAreaElement) => {
    if (preRef.current) {
      preRef.current.scrollTop = target.scrollTop
      preRef.current.scrollLeft = target.scrollLeft
    }
    if (gutterRef.current) {
      gutterRef.current.scrollTop = target.scrollTop
    }
  }

  const handleKeyDown = (e: KeyboardEvent<HTMLTextAreaElement>) => {
    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault()
      onRunShortcut()
      return
    }
    if (e.key === 'Tab') {
      e.preventDefault()
      const el = e.currentTarget
      const start = el.selectionStart
      const end = el.selectionEnd
      const next = value.slice(0, start) + '  ' + value.slice(end)
      onChange(next)
      requestAnimationFrame(() => {
        el.selectionStart = el.selectionEnd = start + 2
      })
    }
  }

  return (
    <div className="relative flex h-[480px] min-h-[420px] flex-1 overflow-hidden bg-[var(--po-code-bg)] font-mono text-[13px] leading-6">
      {/* Line numbers gutter */}
      <div
        ref={gutterRef}
        aria-hidden="true"
        className="w-11 shrink-0 overflow-hidden border-r border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/70 py-3 text-right text-[11px] text-[var(--po-text-3)] select-none"
      >
        {lines.map((_, idx) => {
          const lineNo = idx + 1
          const sev = lineSeverity.get(lineNo)
          return (
            <div
              key={lineNo}
              className={`h-6 pr-2.5 leading-6 ${
                sev === 'error'
                  ? 'bg-red-500/15 font-bold text-red-600 dark:text-red-400'
                  : sev === 'warning'
                    ? 'bg-amber-500/15 font-bold text-amber-700 dark:text-amber-300'
                    : ''
              }`}
            >
              {lineNo}
            </div>
          )
        })}
      </div>

      {/* Layered highlighted backdrop + interactive textarea */}
      <div className="relative min-w-0 flex-1 overflow-hidden">
        <pre
          ref={preRef}
          aria-hidden="true"
          className="pointer-events-none absolute inset-0 m-0 overflow-hidden p-3 font-mono text-[13px] leading-6 whitespace-pre tab-size-2"
        >
          {tokens.map((tok, i) =>
            tok.kind === 'plain' ? (
              <span key={i} className="text-[var(--po-text-1)]">
                {tok.text}
              </span>
            ) : (
              <span key={i} className={`po-tok-${tok.kind}`}>
                {tok.text}
              </span>
            ),
          )}
          {/* Trailing newline keeps final empty line height in sync with textarea */}
          {value.endsWith('\n') ? ' ' : ''}
        </pre>

        <textarea
          value={value}
          onChange={(e) => onChange(e.target.value)}
          onScroll={(e) => syncScroll(e.currentTarget)}
          onKeyDown={handleKeyDown}
          spellCheck={false}
          autoCapitalize="off"
          autoComplete="off"
          autoCorrect="off"
          wrap="off"
          aria-label="ProofOven source code editor"
          className="po-editor-textarea absolute inset-0 h-full w-full resize-none overflow-auto bg-transparent p-3 font-mono text-[13px] leading-6 whitespace-pre text-transparent caret-[var(--po-brand-1)] selection:bg-[var(--po-brand-soft-hover)] focus:outline-none"
        />
      </div>
    </div>
  )
}
