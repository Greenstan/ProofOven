import { useEffect, useMemo, useRef, useState } from 'react'
import { useNavigate } from '@tanstack/react-router'
import MiniSearch from 'minisearch'
import { ArrowRight, FileText, Hash, Search, X } from 'lucide-react'
import { docsBundle } from 'virtual:proofoven-docs'
import type { SearchEntry } from '~/lib/docs-types'
import { getTrackLabel } from '~/lib/navigation'

export function SearchModal({
  open,
  onClose,
}: {
  open: boolean
  onClose: () => void
}) {
  const [query, setQuery] = useState('')
  const [activeIndex, setActiveIndex] = useState(0)
  const inputRef = useRef<HTMLInputElement>(null)
  const navigate = useNavigate()

  const miniSearch = useMemo(() => {
    const ms = new MiniSearch<SearchEntry>({
      fields: ['title', 'heading', 'text'],
      storeFields: ['route', 'track', 'title', 'heading', 'anchor', 'snippet'],
      searchOptions: {
        boost: { title: 4, heading: 3 },
        fuzzy: 0.2,
        prefix: true,
      },
    })
    ms.addAll(docsBundle.searchEntries)
    return ms
  }, [])

  const results = useMemo(() => {
    const q = query.trim()
    if (!q) {
      return docsBundle.searchEntries.filter((e) => !e.heading).slice(0, 8)
    }
    return miniSearch.search(q).slice(0, 12) as unknown as SearchEntry[]
  }, [query, miniSearch])

  useEffect(() => {
    if (open) {
      setQuery('')
      setActiveIndex(0)
      setTimeout(() => inputRef.current?.focus(), 20)
    }
  }, [open])

  useEffect(() => {
    setActiveIndex(0)
  }, [query])

  if (!open) return null

  const go = (item: SearchEntry) => {
    onClose()
    navigate({
      to: item.route as any,
      hash: item.anchor || undefined,
    })
  }

  return (
    <div
      className="fixed inset-0 z-50 flex items-start justify-center bg-black/50 px-4 pt-[12vh] backdrop-blur-xs"
      onClick={onClose}
    >
      <div
        className="w-full max-w-2xl overflow-hidden rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg)] shadow-2xl"
        onClick={(e) => e.stopPropagation()}
      >
        <div className="flex items-center gap-3 border-b border-[var(--po-border)] px-4 py-3.5">
          <Search className="h-5 w-5 text-[var(--po-brand-1)]" />
          <input
            ref={inputRef}
            type="text"
            value={query}
            onChange={(e) => setQuery(e.target.value)}
            onKeyDown={(e) => {
              if (e.key === 'Escape') onClose()
              if (e.key === 'ArrowDown') {
                e.preventDefault()
                setActiveIndex((i) => Math.min(i + 1, results.length - 1))
              }
              if (e.key === 'ArrowUp') {
                e.preventDefault()
                setActiveIndex((i) => Math.max(i - 1, 0))
              }
              if (e.key === 'Enter' && results[activeIndex]) {
                e.preventDefault()
                go(results[activeIndex])
              }
            }}
            placeholder="Search docs, primitives (MLKEM, AES128), diagnostics (BRK-19, Frozen Heart)..."
            className="flex-1 bg-transparent text-sm text-[var(--po-text-1)] placeholder:text-[var(--po-text-3)] focus:outline-none"
          />
          <button
            type="button"
            onClick={onClose}
            className="rounded-md p-1 text-[var(--po-text-3)] hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
            aria-label="Close search"
          >
            <X className="h-4 w-4" />
          </button>
        </div>

        <div className="max-h-[58vh] overflow-y-auto p-2">
          {results.length === 0 ? (
            <div className="px-4 py-10 text-center text-sm text-[var(--po-text-3)]">
              No results found for &ldquo;{query}&rdquo;.
            </div>
          ) : (
            <ul className="m-0 list-none space-y-1 p-0">
              {results.map((item, idx) => {
                const active = idx === activeIndex
                return (
                  <li key={item.id}>
                    <button
                      type="button"
                      onMouseEnter={() => setActiveIndex(idx)}
                      onClick={() => go(item)}
                      className={`flex w-full items-start gap-3 rounded-xl px-3.5 py-2.5 text-left transition-colors ${
                        active
                          ? 'bg-[var(--po-brand-soft)] text-[var(--po-text-1)]'
                          : 'text-[var(--po-text-2)] hover:bg-[var(--po-bg-soft)]'
                      }`}
                    >
                      <div className="mt-0.5 text-[var(--po-brand-1)]">
                        {item.heading ? (
                          <Hash className="h-4 w-4" />
                        ) : (
                          <FileText className="h-4 w-4" />
                        )}
                      </div>
                      <div className="min-w-0 flex-1">
                        <div className="flex flex-wrap items-center gap-2">
                          <span className="truncate text-sm font-semibold text-[var(--po-text-1)]">
                            {item.heading || item.title}
                          </span>
                          <span className="rounded bg-[var(--po-bg-mute)] px-1.5 py-0.5 text-[10px] font-medium text-[var(--po-text-3)]">
                            {getTrackLabel(item.track)}
                          </span>
                        </div>
                        {item.heading && (
                          <div className="text-xs text-[var(--po-text-3)]">
                            {item.title}
                          </div>
                        )}
                        <div className="mt-0.5 line-clamp-1 text-xs text-[var(--po-text-3)]">
                          {item.snippet}
                        </div>
                      </div>
                      <ArrowRight
                        className={`mt-1 h-4 w-4 shrink-0 transition-opacity ${
                          active ? 'text-[var(--po-brand-1)] opacity-100' : 'opacity-0'
                        }`}
                      />
                    </button>
                  </li>
                )
              })}
            </ul>
          )}
        </div>

        <div className="flex items-center justify-between border-t border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] px-4 py-2 text-[11px] text-[var(--po-text-3)]">
          <div className="flex items-center gap-3">
            <span>
              <kbd className="rounded border border-[var(--po-border)] bg-[var(--po-bg)] px-1.5 py-0.5">
                ↑↓
              </kbd>{' '}
              navigate
            </span>
            <span>
              <kbd className="rounded border border-[var(--po-border)] bg-[var(--po-bg)] px-1.5 py-0.5">
                ↵
              </kbd>{' '}
              open
            </span>
            <span>
              <kbd className="rounded border border-[var(--po-border)] bg-[var(--po-bg)] px-1.5 py-0.5">
                esc
              </kbd>{' '}
              close
            </span>
          </div>
          <span>ProofOven Local Search</span>
        </div>
      </div>
    </div>
  )
}
