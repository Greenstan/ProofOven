import { useEffect, useState } from 'react'
import type { TocHeading } from '~/lib/docs-types'

export function TableOfContents({ headings }: { headings: TocHeading[] }) {
  const [activeId, setActiveId] = useState<string>(headings[0]?.id ?? '')

  useEffect(() => {
    if (headings.length === 0) return
    setActiveId(headings[0].id)

    const observer = new IntersectionObserver(
      (entries) => {
        for (const entry of entries) {
          if (entry.isIntersecting) {
            setActiveId(entry.target.id)
            break
          }
        }
      },
      {
        rootMargin: '-80px 0px -70% 0px',
        threshold: 0,
      },
    )

    for (const h of headings) {
      const el = document.getElementById(h.id)
      if (el) observer.observe(el)
    }

    return () => observer.disconnect()
  }, [headings])

  if (headings.length === 0) return null

  return (
    <aside className="hidden w-[var(--po-toc-width)] shrink-0 xl:block">
      <div className="sticky top-[var(--po-nav-height)] max-h-[calc(100vh-var(--po-nav-height))] overflow-y-auto px-4 pt-8 pb-10">
        <div className="mb-3 text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
          On this page
        </div>
        <ul className="m-0 list-none border-l border-[var(--po-border)] p-0">
          {headings.map((h) => {
            const active = activeId === h.id
            return (
              <li key={h.id}>
                <a
                  href={`#${h.id}`}
                  className={`-ml-px block border-l-2 py-1 text-[0.8rem] leading-snug no-underline transition-colors ${
                    h.level === 3 ? 'pl-5' : 'pl-3'
                  } ${
                    active
                      ? 'border-[var(--po-brand-1)] font-semibold text-[var(--po-brand-1)]'
                      : 'border-transparent text-[var(--po-text-3)] hover:text-[var(--po-text-1)]'
                  }`}
                >
                  {h.text}
                </a>
              </li>
            )
          })}
        </ul>
      </div>
    </aside>
  )
}
