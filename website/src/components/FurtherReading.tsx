import { BookMarked, ExternalLink } from 'lucide-react'
import type { FurtherReadingItem } from '~/lib/docs-types'

const BADGE_STYLE: Record<string, string> = {
  NIST: 'bg-blue-500/12 text-blue-700 dark:text-blue-300 border-blue-500/25',
  RFC: 'bg-emerald-500/12 text-emerald-700 dark:text-emerald-300 border-emerald-500/25',
  ePrint: 'bg-amber-500/14 text-amber-800 dark:text-amber-300 border-amber-500/30',
  Attack: 'bg-red-500/12 text-red-700 dark:text-red-300 border-red-500/30',
  Book: 'bg-purple-500/12 text-purple-700 dark:text-purple-300 border-purple-500/25',
  Tool: 'bg-teal-500/12 text-teal-700 dark:text-teal-300 border-teal-500/25',
  Wiki: 'bg-slate-500/12 text-slate-700 dark:text-slate-300 border-slate-500/25',
  Paper: 'bg-orange-500/12 text-orange-700 dark:text-orange-300 border-orange-500/25',
}

export function FurtherReading({
  heading,
  level,
  items,
}: {
  heading: string
  level: number
  items: FurtherReadingItem[]
}) {
  const id = heading
    .toLowerCase()
    .replace(/[^\w\s-]/g, '')
    .trim()
    .replace(/\s+/g, '-')

  return (
    <section
      id={level === 2 ? id : undefined}
      className={`${
        level === 2 ? 'mt-10 border-t border-[var(--po-border-subtle)] pt-6' : 'mt-5'
      } mb-6 rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-4`}
    >
      <div className="mb-3 flex items-center gap-2 text-xs font-bold tracking-wider text-[var(--po-text-3)] uppercase">
        <BookMarked className="h-3.5 w-3.5 text-[var(--po-brand-1)]" />
        <span>{heading}</span>
      </div>
      <ul className="m-0 grid list-none grid-cols-1 gap-2 p-0 sm:grid-cols-2">
        {items.map((item) => (
          <li key={item.url + item.label} className="m-0">
            <a
              href={item.url}
              target="_blank"
              rel="noopener noreferrer"
              className="group flex h-full items-start justify-between gap-2.5 rounded-lg border border-[var(--po-border-subtle)] bg-[var(--po-bg)] px-3 py-2.5 text-sm no-underline transition-all hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)]"
            >
              <div className="flex min-w-0 flex-col gap-1">
                <span
                  className={`inline-flex w-fit items-center rounded border px-1.5 py-0.5 text-[10px] font-semibold tracking-wide uppercase ${
                    BADGE_STYLE[item.badge] || BADGE_STYLE.Paper
                  }`}
                >
                  {item.badge}
                </span>
                <span className="leading-snug font-medium text-[var(--po-text-1)] group-hover:text-[var(--po-brand-1)]">
                  {item.label}
                </span>
              </div>
              <ExternalLink className="mt-0.5 h-3.5 w-3.5 shrink-0 text-[var(--po-text-3)] transition-transform group-hover:translate-x-0.5 group-hover:-translate-y-0.5 group-hover:text-[var(--po-brand-1)]" />
            </a>
          </li>
        ))}
      </ul>
    </section>
  )
}
