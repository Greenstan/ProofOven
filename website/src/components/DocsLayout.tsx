import { useState, type ReactNode } from 'react'
import { Link } from '@tanstack/react-router'
import { ArrowLeft, ArrowRight, Pencil } from 'lucide-react'
import type { CompiledDoc } from '~/lib/docs-types'
import { GITHUB_EDIT_BASE, getPrevNext, getTrackLabel } from '~/lib/navigation'
import { useThemeAndSearch } from '~/routes/__root'
import { Navbar } from './Navbar'
import { Sidebar } from './Sidebar'
import { TableOfContents } from './TableOfContents'

export function DocsLayout({
  doc,
  children,
  wide = false,
}: {
  doc: CompiledDoc
  children: ReactNode
  wide?: boolean
}) {
  const { dark, toggleTheme, openSearch } = useThemeAndSearch()
  const [mobileOpen, setMobileOpen] = useState(false)
  const { prev, next } = getPrevNext(doc.route)

  return (
    <div className="min-h-screen bg-[var(--po-bg)] text-[var(--po-text-1)]">
      <Navbar
        dark={dark}
        onToggleTheme={toggleTheme}
        onOpenSearch={openSearch}
        showMenuButton
        onOpenMobileMenu={() => setMobileOpen(true)}
      />

      <div className="mx-auto flex max-w-[1440px]">
        <Sidebar
          currentRoute={doc.route}
          mobileOpen={mobileOpen}
          onCloseMobile={() => setMobileOpen(false)}
        />

        <main className="min-w-0 flex-1 px-5 py-8 sm:px-8 lg:px-12">
          <article className={`mx-auto ${wide ? 'max-w-5xl' : 'max-w-[760px]'}`}>
            {/* Track Eyebrow + Title */}
            <div className="mb-7 border-b border-[var(--po-border-subtle)] pb-6">
              <div className="mb-2 text-xs font-bold tracking-wider text-[var(--po-brand-1)] uppercase">
                {getTrackLabel(doc.track)}
              </div>
              <h1 className="m-0 text-3xl font-extrabold tracking-tight text-[var(--po-text-1)] sm:text-[2.15rem] sm:leading-tight">
                {doc.title}
              </h1>
            </div>

            {children}

            {/* Edit on GitHub + Prev/Next Pager */}
            <footer className="mt-14 border-t border-[var(--po-border-subtle)] pt-6">
              <div className="mb-6 flex items-center justify-between text-xs text-[var(--po-text-3)]">
                <a
                  href={`${GITHUB_EDIT_BASE}/${doc.sourcePath}`}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="inline-flex items-center gap-1.5 font-medium text-[var(--po-text-2)] no-underline hover:text-[var(--po-brand-1)]"
                >
                  <Pencil className="h-3.5 w-3.5" />
                  Edit this page on GitHub
                </a>
                <span className="font-mono text-[11px]">docs/{doc.sourcePath}</span>
              </div>

              <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
                {prev ? (
                  <Link
                    to={prev.route as any}
                    className="group flex flex-col rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/50 px-4 py-3.5 no-underline transition-all hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)]"
                  >
                    <span className="inline-flex items-center gap-1 text-[11px] font-medium text-[var(--po-text-3)]">
                      <ArrowLeft className="h-3 w-3" /> Previous page
                    </span>
                    <span className="mt-1 text-sm font-semibold text-[var(--po-brand-1)]">
                      {prev.title}
                    </span>
                  </Link>
                ) : (
                  <div />
                )}

                {next ? (
                  <Link
                    to={next.route as any}
                    className="group flex flex-col items-end rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/50 px-4 py-3.5 text-right no-underline transition-all hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)]"
                  >
                    <span className="inline-flex items-center gap-1 text-[11px] font-medium text-[var(--po-text-3)]">
                      Next page <ArrowRight className="h-3 w-3" />
                    </span>
                    <span className="mt-1 text-sm font-semibold text-[var(--po-brand-1)]">
                      {next.title}
                    </span>
                  </Link>
                ) : (
                  <div />
                )}
              </div>
            </footer>
          </article>
        </main>

        {!wide && <TableOfContents headings={doc.headings} />}
      </div>
    </div>
  )
}
