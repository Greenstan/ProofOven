import { Link, useRouterState } from '@tanstack/react-router'
import { Menu, Moon, Search, Sun } from 'lucide-react'
import { GITHUB_REPO_URL, TOP_NAV } from '~/lib/navigation'

export function GitHubIcon({ className = 'h-4 w-4' }: { className?: string }) {
  return (
    <svg
      viewBox="0 0 24 24"
      fill="currentColor"
      className={className}
      aria-hidden="true"
    >
      <path d="M12 2C6.477 2 2 6.484 2 12.017c0 4.425 2.865 8.18 6.839 9.504.5.092.682-.217.682-.483 0-.237-.008-.868-.013-1.703-2.782.605-3.369-1.343-3.369-1.343-.454-1.158-1.11-1.466-1.11-1.466-.908-.62.069-.608.069-.608 1.003.07 1.53 1.032 1.53 1.032.892 1.53 2.341 1.088 2.91.832.092-.647.35-1.088.636-1.338-2.22-.253-4.555-1.113-4.555-4.951 0-1.093.39-1.988 1.029-2.688-.103-.253-.446-1.272.098-2.65 0 0 .84-.27 2.75 1.026A9.564 9.564 0 0 1 12 6.844a9.59 9.59 0 0 1 2.504.337c1.909-1.296 2.747-1.027 2.747-1.027.546 1.379.202 2.398.1 2.651.64.7 1.028 1.595 1.028 2.688 0 3.848-2.339 4.695-4.566 4.943.359.309.678.92.678 1.855 0 1.338-.012 2.419-.012 2.747 0 .268.18.58.688.482A10.02 10.02 0 0 0 22 12.017C22 6.484 17.522 2 12 2Z" />
    </svg>
  )
}

export function Navbar({
  dark,
  onToggleTheme,
  onOpenSearch,
  onOpenMobileMenu,
  showMenuButton = false,
}: {
  dark: boolean
  onToggleTheme: () => void
  onOpenSearch: () => void
  onOpenMobileMenu?: () => void
  showMenuButton?: boolean
}) {
  const pathname = useRouterState({ select: (s) => s.location.pathname })
  const baseUrl = import.meta.env.BASE_URL || '/'
  const iconSrc = `${baseUrl}icon.svg`

  return (
    <header className="sticky top-0 z-40 h-[var(--po-nav-height)] border-b border-[var(--po-border)] bg-[var(--po-bg)]/85 backdrop-blur-md">
      <div className="mx-auto flex h-full max-w-[1440px] items-center justify-between gap-4 px-4 sm:px-6">
        {/* Left: Mobile drawer + Brand */}
        <div className="flex items-center gap-3">
          {showMenuButton && onOpenMobileMenu && (
            <button
              type="button"
              onClick={onOpenMobileMenu}
              className="inline-flex items-center justify-center rounded-lg p-2 text-[var(--po-text-2)] hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)] lg:hidden"
              aria-label="Open navigation menu"
            >
              <Menu className="h-5 w-5" />
            </button>
          )}
          <Link
            to="/"
            className="flex items-center gap-2.5 text-[var(--po-text-1)] no-underline"
          >
            <img
              src={iconSrc}
              alt="ProofOven"
              className="h-8 w-8 object-contain"
            />
            <span className="text-[1.08rem] font-extrabold tracking-tight">
              ProofOven
            </span>
          </Link>
        </div>

        {/* Center/Right: Search pill + Nav links + Theme + GitHub */}
        <div className="flex items-center gap-2 sm:gap-4">
          <button
            type="button"
            onClick={onOpenSearch}
            className="inline-flex items-center gap-2 rounded-lg border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2.5 py-1.5 text-xs text-[var(--po-text-3)] transition-colors hover:border-[var(--po-brand-1)]/50 hover:text-[var(--po-text-1)] sm:w-52 sm:justify-between"
            aria-label="Search documentation"
          >
            <span className="inline-flex items-center gap-2">
              <Search className="h-3.5 w-3.5" />
              <span className="hidden sm:inline">Search docs...</span>
            </span>
            <kbd className="hidden rounded border border-[var(--po-border)] bg-[var(--po-bg)] px-1.5 py-0.5 text-[10px] font-medium text-[var(--po-text-3)] sm:inline">
              ⌘K
            </kbd>
          </button>

          <nav className="hidden items-center gap-1 md:flex" aria-label="Main">
            {TOP_NAV.map((item) => {
              const active =
                pathname.includes(`/${item.track}`) ||
                (item.track === 'guide' && pathname.endsWith('/quickstart'))
              return (
                <Link
                  key={item.route}
                  to={item.route as any}
                  className={`rounded-lg px-3 py-1.5 text-sm font-medium no-underline transition-colors ${
                    active
                      ? 'bg-[var(--po-brand-soft)] text-[var(--po-brand-1)]'
                      : 'text-[var(--po-text-2)] hover:bg-[var(--po-bg-soft)] hover:text-[var(--po-text-1)]'
                  }`}
                >
                  {item.label}
                </Link>
              )
            })}
          </nav>

          <div className="h-5 w-px bg-[var(--po-border)]" />

          <button
            type="button"
            onClick={onToggleTheme}
            className="inline-flex h-8 w-8 items-center justify-center rounded-lg text-[var(--po-text-2)] transition-colors hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
            aria-label={dark ? 'Switch to light mode' : 'Switch to dark mode'}
            title={dark ? 'Switch to light mode' : 'Switch to dark mode'}
          >
            {dark ? <Sun className="h-4 w-4" /> : <Moon className="h-4 w-4" />}
          </button>

          <a
            href={GITHUB_REPO_URL}
            target="_blank"
            rel="noopener noreferrer"
            className="inline-flex h-8 w-8 items-center justify-center rounded-lg text-[var(--po-text-2)] transition-colors hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
            aria-label="ProofOven on GitHub"
            title="GitHub Repository"
          >
            <GitHubIcon className="h-4 w-4" />
          </a>
        </div>
      </div>
    </header>
  )
}
