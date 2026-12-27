import { useEffect, useMemo, useState } from 'react'
import { Link } from '@tanstack/react-router'
import { ArrowRight, Check, Copy, Play, X } from 'lucide-react'
import type { KeywordEntry } from '~/lib/keyword-reference'
import { tokenizeOven } from '~/lib/oven-highlight'
import { encodeCodeToHash } from '~/lib/playground-presets'

interface KeywordModalProps {
  entry: KeywordEntry | null
  onClose: () => void
}

export function KeywordModal({ entry, onClose }: KeywordModalProps) {
  const [copied, setCopied] = useState(false)

  useEffect(() => {
    if (!entry) return
    const onKey = (e: KeyboardEvent) => {
      if (e.key === 'Escape') onClose()
    }
    window.addEventListener('keydown', onKey)
    return () => window.removeEventListener('keydown', onKey)
  }, [entry, onClose])

  useEffect(() => {
    setCopied(false)
  }, [entry?.name])

  const tokens = useMemo(
    () => (entry ? tokenizeOven(entry.example) : []),
    [entry],
  )

  if (!entry) return null

  const base = import.meta.env.BASE_URL || '/'
  const playgroundHref = `${base}playground#code=${encodeCodeToHash(entry.example)}`

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(entry.example)
      setCopied(true)
      setTimeout(() => setCopied(false), 1600)
    } catch {
      // ignore clipboard errors
    }
  }

  return (
    <div
      className="fixed inset-0 z-50 flex items-center justify-center bg-black/55 p-4 backdrop-blur-[2px]"
      onClick={onClose}
      role="dialog"
      aria-modal="true"
      aria-labelledby="po-keyword-modal-title"
    >
      <div
        className="w-full max-w-lg overflow-hidden rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg)] shadow-2xl"
        onClick={(e) => e.stopPropagation()}
      >
        {/* Header */}
        <div className="flex items-start justify-between gap-4 border-b border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] px-5 py-4">
          <div>
            <div className="flex flex-wrap items-center gap-2">
              <h3
                id="po-keyword-modal-title"
                className="m-0 font-mono text-xl font-extrabold text-[var(--po-text-1)]"
              >
                {entry.name}
              </h3>
              <span
                className={`rounded-md px-2 py-0.5 font-mono text-[10px] font-bold uppercase ${
                  entry.kind === 'hard'
                    ? 'bg-red-500/15 text-red-700 dark:text-red-300'
                    : 'bg-[var(--po-brand-soft)] text-[var(--po-brand-1)]'
                }`}
              >
                {entry.kind === 'hard' ? 'Hard keyword' : 'Contextual'}
              </span>
              <span className="text-xs font-medium text-[var(--po-text-3)]">
                {entry.category}
              </span>
            </div>
            <p className="mt-1.5 mb-0 text-sm text-[var(--po-text-2)]">
              {entry.summary}
            </p>
          </div>
          <button
            type="button"
            onClick={onClose}
            aria-label="Close keyword reference"
            className="rounded-lg p-1.5 text-[var(--po-text-3)] hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
          >
            <X className="h-4 w-4" />
          </button>
        </div>

        {/* Body */}
        <div className="space-y-4 px-5 py-4">
          <div>
            <div className="mb-1 text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
              When to use it
            </div>
            <p className="m-0 text-sm leading-relaxed text-[var(--po-text-2)]">
              {entry.whenToUse}
            </p>
          </div>

          <div>
            <div className="mb-1.5 flex items-center justify-between">
              <span className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
                Example (.oven)
              </span>
              <div className="flex items-center gap-1.5">
                <a
                  href={playgroundHref}
                  onClick={onClose}
                  className="inline-flex items-center gap-1 rounded-md border border-[var(--po-brand-1)]/40 bg-[var(--po-brand-soft)] px-2 py-0.5 text-[11px] font-semibold text-[var(--po-brand-1)] no-underline hover:bg-[var(--po-brand-soft-hover)]"
                >
                  <Play className="h-3 w-3 fill-current" />
                  Playground
                </a>
                <button
                  type="button"
                  onClick={handleCopy}
                  className="inline-flex items-center gap-1 rounded-md border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2 py-0.5 text-[11px] font-medium text-[var(--po-text-2)] hover:text-[var(--po-text-1)]"
                >
                  {copied ? (
                    <>
                      <Check className="h-3 w-3 text-emerald-500" /> Copied
                    </>
                  ) : (
                    <>
                      <Copy className="h-3 w-3" /> Copy
                    </>
                  )}
                </button>
              </div>
            </div>
            <pre className="m-0 overflow-x-auto rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] p-3.5 font-mono text-xs leading-relaxed">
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
            </pre>
          </div>
        </div>

        {/* Footer */}
        {entry.guidePath && (
          <div className="flex items-center justify-between border-t border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/60 px-5 py-3 text-xs">
            <span className="text-[var(--po-text-3)]">
              {entry.kind === 'contextual'
                ? 'Can also be used as an ordinary variable name.'
                : 'Reserved keyword in all scopes.'}
            </span>
            <Link
              to={entry.guidePath as any}
              onClick={onClose}
              className="inline-flex items-center gap-1 font-semibold text-[var(--po-brand-1)] no-underline hover:underline"
            >
              {entry.guideLabel || 'Read guide'}
              <ArrowRight className="h-3.5 w-3.5" />
            </Link>
          </div>
        )}
      </div>
    </div>
  )
}
