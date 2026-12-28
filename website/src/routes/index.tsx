import { useState } from 'react'
import { createFileRoute, Link } from '@tanstack/react-router'
import { ArrowRight } from 'lucide-react'
import { docsBundle } from 'virtual:proofoven-docs'
import { AnimatedOvenLogo } from '~/components/AnimatedOvenLogo'
import { CodeBlock } from '~/components/CodeBlock'
import { GitHubIcon, Navbar } from '~/components/Navbar'
import { ToolsShowcase } from '~/components/ToolsShowcase'
import { GITHUB_REPO_URL } from '~/lib/navigation'
import { useThemeAndSearch } from './__root'

export const Route = createFileRoute('/')({
  component: HomePage,
})

const FEATURES = [
  {
    title: 'ASCII Math Syntax',
    body: 'Write ciphers, finite fields GF(2^n), Z(n), Matrix, first-class Lattice bases, ZKP circuits, and multi-round protocols in plain ASCII with optional LSP prettification.',
    link: '/guide/01-syntax-and-basics',
  },
  {
    title: 'Safe Rust VM & Simulator',
    body: 'Run standalone math functions or reactive multi-party protocols on a #![forbid(unsafe_code)] VM with seeded traces, REPL, and sweeps.',
    link: '/guide/03-protocols-and-scenarios',
  },
  {
    title: 'Security Profile Guardrails & Frontier Stdlib',
    body: 'Safe #![forbid(unsafe_code)] primitives including ML-KEM, RSA-OAEP/PSS, SPECK, Ascon, and std.adv.* schemes (FROST, ABE, IPFE, TraitorTracing, VDF, PathORAM). Each ships with bit-security metadata and compiler warnings for broken or legacy calls.',
    link: '/stdlib',
  },
  {
    title: 'Automated Cryptanalysis & Symbolic MSR',
    body: 'Tier-0 Horn-Clause and Stateful MSR protocol analysis alongside re-executed witnesses for replay, nonce reuse, Frozen Heart, concurrent ROS, under-constrained ZK, and broken ciphers.',
    link: '/guide/06-cryptanalysis-and-bench',
  },
  {
    title: 'Lean 4 Certified Proofs',
    body: 'Scale from L0 sketches to L3 zero-sorry Lean 4 certificates checked by Adequacy Gates 1–6 (including Mobile/Cohort), 120/120 verified egg rewrite rules, DensitySem/AsyncUC, and Owl info-flow analysis.',
    link: '/guide/05-proofs-and-baking',
  },
  {
    title: 'Single-Source Deliverables',
    body: 'Export cryptocode LaTeX, safe Rust, Lean 4 certificates, or standalone native CLI binaries from one .oven file.',
    link: '/cli/commands',
  },
]

const SHOWCASE_TABS = [
  { id: 'protocol', label: 'Multi-Round Protocol' },
  { id: 'caesar', label: 'Write & Attack' },
  { id: 'math', label: 'Crypto Math' },
  { id: 'workflow', label: 'CLI Workflow' },
] as const

function HomePage() {
  const { dark, toggleTheme, openSearch } = useThemeAndSearch()
  const [activeTab, setActiveTab] =
    useState<(typeof SHOWCASE_TABS)[number]['id']>('protocol')

  const snippet = docsBundle.homeSnippets[activeTab]

  return (
    <div className="min-h-screen bg-[var(--po-bg)] text-[var(--po-text-1)]">
      <Navbar
        dark={dark}
        onToggleTheme={toggleTheme}
        onOpenSearch={openSearch}
      />

      {/* Clean Pinia-style Hero */}
      <section className="relative overflow-hidden px-6 pt-14 pb-16 sm:pt-20 sm:pb-20">
        <div className="mx-auto grid max-w-6xl grid-cols-1 items-center gap-10 lg:grid-cols-12">
          <div className="order-2 text-center lg:order-1 lg:col-span-7 lg:text-left">
            <h1 className="m-0 text-5xl font-black tracking-tight sm:text-6xl">
              <span className="po-hero-title">ProofOven</span>
            </h1>

            <p className="mt-4 text-2xl font-bold tracking-tight text-[var(--po-text-1)] sm:text-3xl sm:leading-snug">
              Cryptographic specs, proofs, and attacks in one language.
            </p>

            <p className="mx-auto mt-4 max-w-xl text-base leading-relaxed text-[var(--po-text-2)] sm:text-lg lg:mx-0">
              Write a cipher, ZKP circuit, or multi-round protocol once in plain
              ASCII math. Run it on the Rust VM, test it against built-in
              attacks, verify proofs in Lean 4, and export LaTeX or native
              binaries.
            </p>

            <div className="mt-8 flex flex-wrap items-center justify-center gap-3 lg:justify-start">
              <Link
                to="/quickstart"
                className="inline-flex items-center gap-2 rounded-full bg-[var(--po-brand-1)] px-6 py-2.5 text-sm font-semibold text-white no-underline transition-colors hover:bg-[var(--po-brand-2)] dark:text-[#1b1b1f]"
              >
                Get Started
                <ArrowRight className="h-4 w-4" />
              </Link>

              <Link
                to="/stdlib"
                className="inline-flex items-center gap-2 rounded-full border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-5 py-2.5 text-sm font-semibold text-[var(--po-text-1)] no-underline transition-colors hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)]"
              >
                Security Matrix
              </Link>

              <a
                href={GITHUB_REPO_URL}
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-2 rounded-full border border-[var(--po-border)] bg-[var(--po-bg)] px-5 py-2.5 text-sm font-semibold text-[var(--po-text-2)] no-underline transition-colors hover:bg-[var(--po-bg-soft)] hover:text-[var(--po-text-1)]"
              >
                <GitHubIcon className="h-4 w-4" />
                GitHub
              </a>
            </div>
          </div>

          {/* Interactive Animated Hearth & Chimney Smoke Key Logo */}
          <div className="order-1 flex items-center justify-center lg:order-2 lg:col-span-5">
            <AnimatedOvenLogo
              dark={dark}
              className="h-64 w-64 sm:h-80 sm:w-80"
            />
          </div>
        </div>
      </section>

      {/* Clean 3x2 Feature Grid (Pinia-style, no decorative icon boxes) */}
      <section className="mx-auto max-w-6xl px-6 pb-16">
        <div className="grid grid-cols-1 gap-4 sm:grid-cols-2 lg:grid-cols-3">
          {FEATURES.map((f) => (
            <Link
              key={f.title}
              to={f.link as any}
              className="group flex flex-col rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/70 p-6 no-underline transition-colors hover:border-[var(--po-brand-1)]/45 hover:bg-[var(--po-bg-soft)]"
            >
              <h2 className="m-0 text-base font-bold text-[var(--po-text-1)] group-hover:text-[var(--po-brand-1)]">
                {f.title}
              </h2>
              <p className="mt-2 mb-0 text-sm leading-relaxed text-[var(--po-text-2)]">
                {f.body}
              </p>
            </Link>
          ))}
        </div>
      </section>

      {/* ProofOven CLI Toolchain Showcase */}
      <ToolsShowcase />

      {/* Code Preview Strip */}
      <section className="mx-auto max-w-5xl px-6 pb-20">
        <div className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/55 p-5 sm:p-6">
          <div className="mb-4 flex flex-col gap-3 sm:flex-row sm:items-center sm:justify-between">
            <h2 className="m-0 text-base font-bold text-[var(--po-text-1)]">
              Example{' '}
              <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">
                .oven
              </code>{' '}
              workflow
            </h2>
            <div className="flex flex-wrap gap-1.5">
              {SHOWCASE_TABS.map((t) => (
                <button
                  key={t.id}
                  type="button"
                  onClick={() => setActiveTab(t.id)}
                  className={`rounded-lg px-3 py-1.5 text-xs font-semibold transition-colors ${
                    activeTab === t.id
                      ? 'bg-[var(--po-brand-1)] text-white dark:text-[#1b1b1f]'
                      : 'bg-[var(--po-bg)] text-[var(--po-text-2)] hover:bg-[var(--po-bg-mute)]'
                  }`}
                >
                  {t.label}
                </button>
              ))}
            </div>
          </div>

          {snippet && (
            <CodeBlock
              lang={snippet.lang}
              code={snippet.code}
              html={snippet.html}
              compact
            />
          )}
        </div>
      </section>

      {/* Minimal Footer */}
      <footer className="border-t border-[var(--po-border-subtle)] py-7 text-center text-xs text-[var(--po-text-3)]">
        <div className="mx-auto flex max-w-6xl flex-wrap items-center justify-center gap-x-3 gap-y-1 px-6">
          <a
            href={`${GITHUB_REPO_URL}/blob/main/LICENSE`}
            target="_blank"
            rel="noopener noreferrer"
            className="text-[var(--po-text-2)] no-underline hover:text-[var(--po-brand-1)]"
          >
            MIT Licensed
          </a>
          <span>·</span>
          <span>© 2026 Jaffer Mahdi</span>
          <span>·</span>
          <Link
            to="/reference/$slug"
            params={{ slug: 'acknowledgments' }}
            className="text-[var(--po-text-2)] no-underline hover:text-[var(--po-brand-1)]"
          >
            Acknowledgments
          </Link>
        </div>
      </footer>
    </div>
  )
}
