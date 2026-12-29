import { useEffect, useMemo, useState } from 'react'
import { useNavigate } from '@tanstack/react-router'
import {
  Check,
  Code2,
  Copy,
  ExternalLink,
  Layers,
  Play,
  ShieldCheck,
  X,
} from 'lucide-react'
import type { StdlibImplementation } from '~/lib/docs-types'

const GITHUB_BLOB_BASE = 'https://github.com/Greenstan/ProofOven/blob/main/'
export const PLAYGROUND_IMPORT_KEY = 'po_playground_import'

interface StdlibImplModalProps {
  impl: StdlibImplementation | null
  onClose: () => void
}

export function StdlibImplModal({ impl, onClose }: StdlibImplModalProps) {
  const [copied, setCopied] = useState(false)
  const navigate = useNavigate()

  useEffect(() => {
    if (!impl) return
    const onKey = (e: KeyboardEvent) => {
      if (e.key === 'Escape') onClose()
    }
    window.addEventListener('keydown', onKey)
    return () => window.removeEventListener('keydown', onKey)
  }, [impl, onClose])

  useEffect(() => {
    setCopied(false)
  }, [impl?.id])

  const lineNumbers = useMemo(() => {
    if (!impl) return []
    const count = Math.max(1, impl.endLine - impl.startLine + 1)
    return Array.from({ length: count }, (_, idx) => impl.startLine + idx)
  }, [impl])

  if (!impl) return null

  const isOven = impl.layer === 'oven-l1'
  const lineRange = `L${impl.startLine}-L${impl.endLine}`
  const githubUrl = `${GITHUB_BLOB_BASE}${impl.repoPath}#${lineRange}`

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(impl.code)
      setCopied(true)
      setTimeout(() => setCopied(false), 1600)
    } catch {
      // ignore clipboard errors
    }
  }

  const handleOpenPlayground = () => {
    try {
      sessionStorage.setItem(PLAYGROUND_IMPORT_KEY, impl.code)
    } catch {
      // ignore storage errors
    }
    onClose()
    navigate({ to: '/playground' as any })
  }

  return (
    <div
      className="fixed inset-0 z-50 flex items-center justify-center bg-black/60 p-3 backdrop-blur-[2px] sm:p-5"
      onClick={onClose}
      role="dialog"
      aria-modal="true"
      aria-labelledby="po-stdlib-impl-title"
    >
      <div
        className="flex w-full max-w-4xl flex-col overflow-hidden rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg)] shadow-2xl"
        onClick={(e) => e.stopPropagation()}
      >
        {/* Header */}
        <div className="flex items-start justify-between gap-4 border-b border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] px-5 py-4">
          <div className="min-w-0 flex-1">
            <div className="flex flex-wrap items-center gap-2">
              <Code2 className="h-4.5 w-4.5 shrink-0 text-[var(--po-brand-1)]" />
              <h3
                id="po-stdlib-impl-title"
                className="m-0 font-mono text-lg font-extrabold text-[var(--po-text-1)] sm:text-xl"
              >
                {impl.title}
              </h3>

              <span
                className={`inline-flex items-center gap-1 rounded-md border px-2 py-0.5 text-[11px] font-bold ${
                  isOven
                    ? 'border-emerald-500/35 bg-emerald-500/12 text-emerald-700 dark:text-emerald-300'
                    : 'border-amber-500/35 bg-amber-500/12 text-amber-800 dark:text-amber-300'
                }`}
              >
                {isOven ? (
                  <ShieldCheck className="h-3 w-3" />
                ) : (
                  <Layers className="h-3 w-3" />
                )}
                {impl.layerLabel}
              </span>
            </div>

            {impl.moduleNotes && (
              <p className="mt-1.5 mb-0 text-xs leading-relaxed text-[var(--po-text-2)] sm:text-sm">
                {impl.moduleNotes}
              </p>
            )}

            <div className="mt-2 flex flex-wrap items-center gap-2 text-xs">
              <a
                href={githubUrl}
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-1 rounded-md bg-[var(--po-bg-mute)] px-2 py-0.5 font-mono text-[11px] text-[var(--po-text-2)] no-underline transition-colors hover:text-[var(--po-brand-1)]"
              >
                <span className="truncate">
                  {impl.repoPath}#{lineRange}
                </span>
                <ExternalLink className="h-3 w-3 shrink-0 opacity-75" />
              </a>
              <span className="font-mono text-[11px] text-[var(--po-text-3)]">
                {lineNumbers.length} lines
              </span>
            </div>
          </div>

          <button
            type="button"
            onClick={onClose}
            aria-label="Close implementation viewer"
            className="shrink-0 rounded-lg p-1.5 text-[var(--po-text-3)] transition-colors hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
          >
            <X className="h-4.5 w-4.5" />
          </button>
        </div>

        {/* Action bar */}
        <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[var(--po-border-subtle)] bg-[var(--po-bg)] px-5 py-2.5">
          <div className="flex items-center gap-2 text-xs text-[var(--po-text-3)]">
            <span className="rounded bg-[var(--po-bg-mute)] px-1.5 py-0.5 font-mono text-[10px] font-bold tracking-wider uppercase text-[var(--po-text-2)]">
              {impl.lang}
            </span>
            <span>
              {isOven
                ? 'Executed by ProofOven VM; scheme correctness is round-trip tested, with L3 correctness certificates deferred where lowering is unsupported'
                : 'Pure safe Rust (#![forbid(unsafe_code)]) kernel slice'}
            </span>
          </div>

          <div className="flex flex-wrap items-center gap-1.5">
            {isOven && (
              <button
                type="button"
                onClick={handleOpenPlayground}
                className="inline-flex cursor-pointer items-center gap-1.5 rounded-lg border border-[var(--po-brand-1)]/45 bg-[var(--po-brand-soft)] px-2.5 py-1 text-xs font-semibold text-[var(--po-brand-1)] transition-colors hover:bg-[var(--po-brand-soft-hover)]"
              >
                <Play className="h-3 w-3 fill-current" />
                Load in Playground
              </button>
            )}

            <button
              type="button"
              onClick={handleCopy}
              className="inline-flex cursor-pointer items-center gap-1.5 rounded-lg border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2.5 py-1 text-xs font-medium text-[var(--po-text-2)] transition-colors hover:border-[var(--po-brand-1)]/40 hover:text-[var(--po-text-1)]"
            >
              {copied ? (
                <>
                  <Check className="h-3.5 w-3.5 text-emerald-500" />
                  <span className="text-emerald-600 dark:text-emerald-400">Copied</span>
                </>
              ) : (
                <>
                  <Copy className="h-3.5 w-3.5" />
                  Copy Code
                </>
              )}
            </button>

            <a
              href={githubUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 rounded-lg border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2.5 py-1 text-xs font-medium text-[var(--po-text-2)] no-underline transition-colors hover:border-[var(--po-brand-1)]/40 hover:text-[var(--po-text-1)]"
            >
              <ExternalLink className="h-3.5 w-3.5" />
              View on GitHub
            </a>
          </div>
        </div>

        {/* Scrollable code pane with aligned line numbers */}
        <div className="max-h-[65vh] overflow-auto bg-[var(--po-code-bg)]">
          <div className="flex min-w-max">
            <div
              aria-hidden="true"
              className="sticky left-0 z-10 select-none border-r border-[var(--po-border-subtle)] bg-[var(--po-code-bg)] py-4 pr-3 pl-3.5 text-right font-mono text-[0.865rem] leading-[1.65] text-[var(--po-text-3)]/70"
            >
              {lineNumbers.map((n) => (
                <div key={n}>{n}</div>
              ))}
            </div>
            <div
              className="min-w-0 flex-1 [&_pre.shiki]:!m-0 [&_pre.shiki]:!overflow-visible [&_pre.shiki]:!px-4 [&_pre.shiki]:!py-4 [&_pre.shiki]:!text-[0.865rem] [&_pre.shiki]:!leading-[1.65]"
              dangerouslySetInnerHTML={{ __html: impl.html }}
            />
          </div>
        </div>
      </div>
    </div>
  )
}
