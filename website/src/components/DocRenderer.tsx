import { useEffect, useRef, useState } from 'react'
import type { DocBlock } from '~/lib/docs-types'
import {
  HARD_KEYWORDS,
  KEYWORD_REFERENCE,
  type KeywordEntry,
} from '~/lib/keyword-reference'
import { CodeBlock } from './CodeBlock'
import { FurtherReading } from './FurtherReading'
import { KeywordModal } from './KeywordModal'
import { SecurityProfileCard } from './SecurityProfileCard'

function isHardKeywordsBlock(code: string): boolean {
  const words = code.trim().split(/\s+/)
  return (
    words.length === HARD_KEYWORDS.length &&
    words.every((w) => KEYWORD_REFERENCE[w]?.kind === 'hard')
  )
}

export function DocRenderer({ blocks }: { blocks: DocBlock[] }) {
  const containerRef = useRef<HTMLDivElement | null>(null)
  const [activeKeyword, setActiveKeyword] = useState<KeywordEntry | null>(null)

  // Enhance inline <code> elements that match a known .oven keyword so clicking opens KeywordModal
  useEffect(() => {
    const root = containerRef.current
    if (!root) return

    const codeEls = root.querySelectorAll<HTMLElement>('.po-prose code')
    const cleanups: Array<() => void> = []

    for (const el of codeEls) {
      if (el.closest('pre')) continue
      const word = el.textContent?.trim()
      if (!word || !Object.prototype.hasOwnProperty.call(KEYWORD_REFERENCE, word)) {
        continue
      }
      const entry = KEYWORD_REFERENCE[word]
      el.classList.add('po-kw-link')
      el.setAttribute('role', 'button')
      el.setAttribute('tabindex', '0')
      el.setAttribute('title', `Click for ${entry.name} description, usage guide & example`)

      const onClick = () => setActiveKeyword(entry)
      const onKeyDown = (e: KeyboardEvent) => {
        if (e.key === 'Enter' || e.key === ' ') {
          e.preventDefault()
          setActiveKeyword(entry)
        }
      }
      el.addEventListener('click', onClick)
      el.addEventListener('keydown', onKeyDown)
      cleanups.push(() => {
        el.removeEventListener('click', onClick)
        el.removeEventListener('keydown', onKeyDown)
      })
    }

    return () => {
      for (const fn of cleanups) fn()
    }
  }, [blocks])

  return (
    <>
      <div ref={containerRef} className="po-doc-blocks">
        {blocks.map((block, idx) => {
          switch (block.type) {
            case 'html':
              return (
                <div
                  key={idx}
                  className="po-prose"
                  dangerouslySetInnerHTML={{ __html: block.html }}
                />
              )
            case 'code':
              if (block.lang === 'text' && isHardKeywordsBlock(block.code)) {
                const words = block.code.trim().split(/\s+/)
                return (
                  <div
                    key={idx}
                    className="my-5 rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] p-4"
                  >
                    <div className="mb-2.5 flex items-center justify-between text-[11px] text-[var(--po-text-3)]">
                      <span className="font-mono font-bold tracking-wider uppercase">
                        Hard keywords ({words.length})
                      </span>
                      <span>Click any keyword for guide &amp; example</span>
                    </div>
                    <div className="flex flex-wrap gap-1.5">
                      {words.map((w) => (
                        <button
                          key={w}
                          type="button"
                          onClick={() => setActiveKeyword(KEYWORD_REFERENCE[w])}
                          className="cursor-pointer rounded-md border border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] px-2.5 py-1 font-mono text-[13px] font-medium text-[var(--po-text-1)] transition-colors hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)] hover:text-[var(--po-brand-1)]"
                        >
                          {w}
                        </button>
                      ))}
                    </div>
                  </div>
                )
              }
              return (
                <CodeBlock
                  key={idx}
                  lang={block.lang}
                  code={block.code}
                  html={block.html}
                />
              )
            case 'security-profile':
              return <SecurityProfileCard key={idx} data={block.data} />
            case 'further-reading':
              return (
                <FurtherReading
                  key={idx}
                  heading={block.heading}
                  level={block.level}
                  items={block.items}
                />
              )
          }
        })}
      </div>

      <KeywordModal
        entry={activeKeyword}
        onClose={() => setActiveKeyword(null)}
      />
    </>
  )
}
