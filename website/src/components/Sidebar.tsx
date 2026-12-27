import { Link } from '@tanstack/react-router'
import { X } from 'lucide-react'
import { SIDEBAR_GROUPS } from '~/lib/navigation'

function SidebarList({
  currentRoute,
  onNavigate,
}: {
  currentRoute: string
  onNavigate?: () => void
}) {
  return (
    <nav className="space-y-6 pb-12" aria-label="Documentation sections">
      {SIDEBAR_GROUPS.map((group) => (
        <div key={group.title}>
          <div className="mb-2 px-2.5 text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            {group.title}
          </div>
          <ul className="m-0 list-none space-y-0.5 p-0">
            {group.items.map((item) => {
              const active = currentRoute === item.route
              return (
                <li key={item.route}>
                  <Link
                    to={item.route as any}
                    onClick={onNavigate}
                    className={`flex items-center justify-between gap-2 rounded-lg px-2.5 py-1.5 text-[0.865rem] no-underline transition-colors ${
                      active
                        ? 'bg-[var(--po-brand-soft)] font-semibold text-[var(--po-brand-1)]'
                        : 'text-[var(--po-text-2)] hover:bg-[var(--po-bg-mute)]/70 hover:text-[var(--po-text-1)]'
                    }`}
                  >
                    <span className="truncate">{item.title}</span>
                    {item.badge && (
                      <span
                        className={`shrink-0 rounded px-1.5 py-0.5 text-[10px] font-semibold ${
                          item.badge === 'Warn'
                            ? 'bg-amber-500/15 text-amber-700 dark:text-amber-300'
                            : item.badge === 'PQC'
                              ? 'bg-teal-500/15 text-teal-700 dark:text-teal-300'
                              : 'bg-[var(--po-bg-mute)] text-[var(--po-text-3)]'
                        }`}
                      >
                        {item.badge}
                      </span>
                    )}
                  </Link>
                </li>
              )
            })}
          </ul>
        </div>
      ))}
    </nav>
  )
}

export function Sidebar({
  currentRoute,
  mobileOpen,
  onCloseMobile,
}: {
  currentRoute: string
  mobileOpen: boolean
  onCloseMobile: () => void
}) {
  return (
    <>
      {/* Desktop Sticky Sidebar */}
      <aside className="hidden w-[var(--po-sidebar-width)] shrink-0 border-r border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/55 lg:block">
        <div className="sticky top-[var(--po-nav-height)] max-h-[calc(100vh-var(--po-nav-height))] overflow-y-auto px-4 pt-6">
          <SidebarList currentRoute={currentRoute} />
        </div>
      </aside>

      {/* Mobile Drawer */}
      {mobileOpen && (
        <div
          className="fixed inset-0 z-50 bg-black/45 backdrop-blur-xs lg:hidden"
          onClick={onCloseMobile}
        >
          <div
            className="h-full w-72 max-w-[82vw] overflow-y-auto border-r border-[var(--po-border)] bg-[var(--po-bg)] px-4 pt-4 shadow-xl"
            onClick={(e) => e.stopPropagation()}
          >
            <div className="mb-4 flex items-center justify-between border-b border-[var(--po-border-subtle)] pb-3">
              <span className="text-sm font-bold text-[var(--po-text-1)]">
                Navigation
              </span>
              <button
                type="button"
                onClick={onCloseMobile}
                className="rounded-md p-1 text-[var(--po-text-3)] hover:bg-[var(--po-bg-mute)] hover:text-[var(--po-text-1)]"
                aria-label="Close navigation menu"
              >
                <X className="h-4 w-4" />
              </button>
            </div>
            <SidebarList
              currentRoute={currentRoute}
              onNavigate={onCloseMobile}
            />
          </div>
        </div>
      )}
    </>
  )
}
