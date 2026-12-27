import { useState } from 'react'
import { Link } from '@tanstack/react-router'
import { Check, Copy, Play } from 'lucide-react'
import { encodeCodeToHash } from '~/lib/playground-presets'

const LANG_LABELS: Record<string, string> = {
  oven: 'oven',
  proofoven: 'oven',
  kitchen: 'kitchen',
  bash: 'bash',
  sh: 'sh',
  rust: 'rust',
  toml: 'toml',
  json: 'json',
  latex: 'latex',
  lua: 'lua',
  text: 'text',
}

export function CodeBlock({
  lang,
  code,
  html,
  compact = false,
}: {
  lang: string
  code: string
  html: string
  compact?: boolean
}) {
  const [copied, setCopied] = useState(false)

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(code)
      setCopied(true)
      setTimeout(() => setCopied(false), 1800)
    } catch {
      // ignore clipboard errors in restricted environments
    }
  }

  return (
    <div
      className={`group relative overflow-hidden rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] ${
        compact ? 'my-0' : 'my-5'
      }`}
    >
      <div className="flex items-center justify-between border-b border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/80 px-3.5 py-1.5">
        <span className="font-mono text-[11px] font-semibold tracking-wider text-[var(--po-text-3)] uppercase">
          {LANG_LABELS[lang] || lang || 'text'}
        </span>
        <div className="flex items-center gap-1.5">
          {(lang === 'oven' || lang === 'proofoven') && (
            <Link
              to="/playground"
              hash={`code=${encodeCodeToHash(code)}`}
              className="inline-flex items-center gap-1 rounded-md px-2 py-0.5 text-[11px] font-semibold text-[var(--po-brand-1)] no-underline transition-colors hover:bg-[var(--po-brand-soft)]"
              title="Open this snippet in the ProofOven WASM Playground"
            >
              <Play className="h-3 w-3 fill-current" />
              <span>Playground</span>
            </Link>
          )}
          <button
            type="button"
            onClick={handleCopy}
            className="inline-flex items-center gap-1 rounded-md px-2 py-0.5 text-[11px] font-medium text-[var(--po-text-3)] transition-colors hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
            aria-label="Copy code to clipboard"
          >
            {copied ? (
              <>
                <Check className="h-3.5 w-3.5 text-emerald-500" />
                <span className="text-emerald-600 dark:text-emerald-400">Copied</span>
              </>
            ) : (
              <>
                <Copy className="h-3.5 w-3.5" />
                <span>Copy</span>
              </>
            )}
          </button>
        </div>
      </div>
      <div dangerouslySetInnerHTML={{ __html: html }} />
    </div>
  )
}
