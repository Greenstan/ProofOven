import {
  createContext,
  useCallback,
  useContext,
  useEffect,
  useState,
  type ReactNode,
} from 'react'
import {
  HeadContent,
  Outlet,
  Scripts,
  createRootRoute,
} from '@tanstack/react-router'
import { SearchModal } from '~/components/SearchModal'
import appCss from '~/styles/app.css?url'

interface ThemeSearchContextValue {
  dark: boolean
  toggleTheme: () => void
  openSearch: () => void
}

const ThemeSearchContext = createContext<ThemeSearchContextValue>({
  dark: false,
  toggleTheme: () => {},
  openSearch: () => {},
})

export function useThemeAndSearch() {
  return useContext(ThemeSearchContext)
}

const THEME_INIT_SCRIPT = `(function(){try{var s=localStorage.getItem('po-theme');var d=s?s==='dark':window.matchMedia('(prefers-color-scheme: dark)').matches;if(d)document.documentElement.classList.add('dark');}catch(e){}})();`

export const Route = createRootRoute({
  head: () => {
    const base = import.meta.env.BASE_URL || '/'
    const siteOrigin =
      base === '/' ? 'https://greenstan.github.io/ProofOven/' : `https://greenstan.github.io${base}`
    const ogImageUrl = `${siteOrigin}og-image.png`
    return {
      meta: [
        { charSet: 'utf-8' },
        { name: 'viewport', content: 'width=device-width, initial-scale=1' },
        { title: 'ProofOven — Cryptographic Language, Simulator & Lean 4 Prover' },
        {
          name: 'description',
          content:
            'Keyboard-first cryptographic programming language (.oven), multi-party simulator, automated cryptanalysis workbench, and Lean 4-certified security prover.',
        },
        { property: 'og:type', content: 'website' },
        { property: 'og:site_name', content: 'ProofOven' },
        {
          property: 'og:title',
          content: 'ProofOven — Cryptographic Language, Simulator & Lean 4 Prover',
        },
        {
          property: 'og:description',
          content:
            'Write ciphers, ZKP circuits, and multi-round protocols once in ASCII math — simulate in Rust, attack automatically, certify in Lean 4, and export LaTeX.',
        },
        { property: 'og:image', content: ogImageUrl },
        { property: 'og:image:type', content: 'image/png' },
        { property: 'og:image:width', content: '1200' },
        { property: 'og:image:height', content: '630' },
        { property: 'og:image:alt', content: 'ProofOven — Cryptographic specs, proofs, and attacks in one language.' },
        { name: 'twitter:card', content: 'summary_large_image' },
        {
          name: 'twitter:title',
          content: 'ProofOven — Cryptographic Language, Simulator & Lean 4 Prover',
        },
        {
          name: 'twitter:description',
          content:
            'Write ciphers, ZKP circuits, and multi-round protocols once in ASCII math — simulate in Rust, attack automatically, certify in Lean 4, and export LaTeX.',
        },
        { name: 'twitter:image', content: ogImageUrl },
      ],
      links: [
        { rel: 'stylesheet', href: appCss },
        { rel: 'icon', type: 'image/svg+xml', href: `${base}icon.svg` },
      ],
    }
  },
  component: RootComponent,
  notFoundComponent: NotFoundPage,
})

function RootDocument({ children }: { children: ReactNode }) {
  return (
    <html lang="en" suppressHydrationWarning>
      <head>
        <script dangerouslySetInnerHTML={{ __html: THEME_INIT_SCRIPT }} />
        <HeadContent />
      </head>
      <body>
        {children}
        <Scripts />
      </body>
    </html>
  )
}

function RootComponent() {
  const [dark, setDark] = useState(false)
  const [searchOpen, setSearchOpen] = useState(false)

  useEffect(() => {
    setDark(document.documentElement.classList.contains('dark'))
  }, [])

  const toggleTheme = useCallback(() => {
    setDark((prev) => {
      const next = !prev
      document.documentElement.classList.toggle('dark', next)
      try {
        localStorage.setItem('po-theme', next ? 'dark' : 'light')
      } catch {
        // ignore storage errors
      }
      return next
    })
  }, [])

  const openSearch = useCallback(() => setSearchOpen(true), [])

  useEffect(() => {
    const onKeyDown = (e: KeyboardEvent) => {
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') {
        e.preventDefault()
        setSearchOpen((prev) => !prev)
      }
    }
    window.addEventListener('keydown', onKeyDown)
    return () => window.removeEventListener('keydown', onKeyDown)
  }, [])

  return (
    <RootDocument>
      <ThemeSearchContext.Provider value={{ dark, toggleTheme, openSearch }}>
        <Outlet />
        <SearchModal open={searchOpen} onClose={() => setSearchOpen(false)} />
      </ThemeSearchContext.Provider>
    </RootDocument>
  )
}

function NotFoundPage() {
  return (
    <div className="flex min-h-screen flex-col items-center justify-center px-6 text-center">
      <div className="text-sm font-bold tracking-wider text-[var(--po-brand-1)] uppercase">
        404
      </div>
      <h1 className="mt-2 text-3xl font-extrabold text-[var(--po-text-1)]">
        Page not found
      </h1>
      <p className="mt-2 max-w-md text-sm text-[var(--po-text-2)]">
        The documentation page you requested doesn&apos;t exist or was moved.
      </p>
      <a
        href={import.meta.env.BASE_URL || '/'}
        className="mt-6 rounded-full bg-[var(--po-brand-1)] px-5 py-2.5 text-sm font-semibold text-white no-underline hover:bg-[var(--po-brand-2)] dark:text-[#1b1b1f]"
      >
        Back to Home
      </a>
    </div>
  )
}
