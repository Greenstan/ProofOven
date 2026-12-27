import { useState } from 'react'
import { createFileRoute, Link } from '@tanstack/react-router'
import {
  ArrowRight,
  CheckCircle2,
  Code2,
  FileCode2,
  Flame,
  ShieldAlert,
  ShieldCheck,
  Terminal,
} from 'lucide-react'
import { docsBundle } from 'virtual:proofoven-docs'
import { CodeBlock } from '~/components/CodeBlock'
import { GitHubIcon, Navbar } from '~/components/Navbar'
import { GITHUB_REPO_URL } from '~/lib/navigation'
import { useThemeAndSearch } from './__root'

export const Route = createFileRoute('/')({
  component: HomePage,
})

const FEATURES = [
  {
    icon: Code2,
    title: 'Keyboard-First ASCII Math',
    body: 'Write ciphers, finite fields GF(2^n), Z(n), ZKP circuits, and multi-round protocols in clean ASCII with optional LSP math prettification.',
    link: '/guide/01-syntax-and-basics',
  },
  {
    icon: Terminal,
    title: 'Roast & Simulate Instantly',
    body: 'Execute standalone functions or reactive multi-party protocols on a #![forbid(unsafe_code)] Rust VM with seeded traces, REPL, and sweeps.',
    link: '/guide/03-protocols-and-scenarios',
  },
  {
    icon: ShieldCheck,
    title: 'Built-In Security Profiles',
    body: 'Every stdlib primitive ships with a Security Profile Card (status, assumptions, classical vs. quantum bits, pitfalls, and compiler guardrails).',
    link: '/stdlib',
  },
  {
    icon: Flame,
    title: 'Automated Cryptanalysis',
    body: 'Run oven attack to synthesize re-executed witnesses for replay, nonce reuse, Frozen Heart, concurrent ROS, under-constrained ZK, and weak ciphers.',
    link: '/guide/06-cryptanalysis-and-bench',
  },
  {
    icon: CheckCircle2,
    title: 'Lean 4 Certified Baking',
    body: 'Scale progressively from L0 sketches to L3 zero-sorry Lean 4 proofs backed by Adequacy Gates 1–5, egg rewriting, and Owl info-flow checks.',
    link: '/guide/05-proofs-and-baking',
  },
  {
    icon: FileCode2,
    title: 'Zero-Drift Cooking',
    body: 'Export camera-ready Overleaf cryptocode LaTeX, verified Rust, Lean 4 certificates, or standalone native CLI binaries from one .oven source.',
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
  const [activeTab, setActiveTab] = useState<(typeof SHOWCASE_TABS)[number]['id']>('protocol')
  const baseUrl = import.meta.env.BASE_URL || '/'

  const snippet = docsBundle.homeSnippets[activeTab]

  return (
    <div className="min-h-screen bg-[var(--po-bg)] text-[var(--po-text-1)]">
      <Navbar
        dark={dark}
        onToggleTheme={toggleTheme}
        onOpenSearch={openSearch}
      />

      {/* Pinia-style Hero */}
      <section className="relative overflow-hidden px-6 pt-14 pb-16 sm:pt-20 sm:pb-24">
        <div className="mx-auto grid max-w-6xl grid-cols-1 items-center gap-12 lg:grid-cols-12">
          <div className="order-2 text-center lg:order-1 lg:col-span-7 lg:text-left">
            <div className="mb-4 inline-flex items-center gap-2 rounded-full border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-3 py-1 text-xs font-semibold text-[var(--po-text-2)]">
              <span className="h-2 w-2 rounded-full bg-[var(--po-brand-1)]" />
              Rust Compiler &amp; Solver + Lean 4 Certifying Core
            </div>

            <h1 className="m-0 text-5xl font-black tracking-tight sm:text-6xl">
              <span className="po-hero-title">ProofOven</span>
            </h1>

            <p className="mt-4 text-2xl font-bold tracking-tight text-[var(--po-text-1)] sm:text-3xl sm:leading-snug">
              The cryptographic workbench you&apos;ll enjoy using
            </p>

            <p className="mx-auto mt-4 max-w-xl text-base leading-relaxed text-[var(--po-text-2)] sm:text-lg lg:mx-0">
              Write a cipher, mathematical utility, ZKP contract, or multi-round
              protocol <strong>once</strong> in clean ASCII math — then roast,
              attack, prove security in Lean 4, and cook LaTeX or native binaries.
            </p>

            <div className="mt-8 flex flex-wrap items-center justify-center gap-3 lg:justify-start">
              <Link
                to="/quickstart"
                className="inline-flex items-center gap-2 rounded-full bg-[var(--po-brand-1)] px-6 py-3 text-sm font-semibold text-white no-underline shadow-sm transition-all hover:bg-[var(--po-brand-2)] dark:text-[#1b1b1f]"
              >
                Get Started
                <ArrowRight className="h-4 w-4" />
              </Link>

              <Link
                to="/stdlib"
                className="inline-flex items-center gap-2 rounded-full border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-5 py-3 text-sm font-semibold text-[var(--po-text-1)] no-underline transition-colors hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)]"
              >
                <ShieldAlert className="h-4 w-4 text-[var(--po-brand-1)]" />
                Security Matrix
              </Link>

              <a
                href={GITHUB_REPO_URL}
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-2 rounded-full border border-[var(--po-border)] bg-[var(--po-bg)] px-5 py-3 text-sm font-semibold text-[var(--po-text-2)] no-underline transition-colors hover:border-[var(--po-border)] hover:bg-[var(--po-bg-soft)] hover:text-[var(--po-text-1)]"
              >
                <GitHubIcon className="h-4 w-4" />
                GitHub
              </a>
            </div>
          </div>

          {/* Glowing Mascot Container (Pinia pineapple energy, ProofOven hearth mascot) */}
          <div className="order-1 flex items-center justify-center lg:order-2 lg:col-span-5">
            <div className="relative flex h-64 w-64 items-center justify-center sm:h-80 sm:w-80">
              <div className="po-hero-glow absolute inset-4 rounded-full" />
              <img
                src={`${baseUrl}icon.svg`}
                alt="ProofOven Mascot"
                className="relative z-10 h-56 w-56 object-contain drop-shadow-xl transition-transform duration-300 hover:scale-[1.03] sm:h-72 sm:w-72"
              />
            </div>
          </div>
        </div>
      </section>

      {/* 6 Feature Cards (Pinia 3x2 grid) */}
      <section className="mx-auto max-w-6xl px-6 pb-16">
        <div className="grid grid-cols-1 gap-4 sm:grid-cols-2 lg:grid-cols-3">
          {FEATURES.map((f) => {
            const Icon = f.icon
            return (
              <Link
                key={f.title}
                to={f.link as any}
                className="group flex flex-col rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/70 p-6 no-underline transition-all hover:-translate-y-0.5 hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-bg-soft)]"
              >
                <div className="mb-4 inline-flex h-11 w-11 items-center justify-center rounded-xl bg-[var(--po-brand-soft)] text-[var(--po-brand-1)]">
                  <Icon className="h-5 w-5" />
                </div>
                <h2 className="m-0 text-base font-bold text-[var(--po-text-1)] group-hover:text-[var(--po-brand-1)]">
                  {f.title}
                </h2>
                <p className="mt-2 mb-0 text-sm leading-relaxed text-[var(--po-text-2)]">
                  {f.body}
                </p>
              </Link>
            )
          })}
        </div>
      </section>

      {/* Interactive Code Preview Strip */}
      <section className="mx-auto max-w-5xl px-6 pb-20">
        <div className="rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/55 p-5 sm:p-7">
          <div className="mb-4 flex flex-col gap-3 sm:flex-row sm:items-center sm:justify-between">
            <div>
              <h2 className="m-0 text-lg font-bold text-[var(--po-text-1)]">
                See `.oven` in action
              </h2>
              <p className="mt-1 mb-0 text-xs text-[var(--po-text-3)]">
                Syntax-highlighted at build time with ProofOven&apos;s TextMate grammar
              </p>
            </div>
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

      {/* Clean Footer */}
      <footer className="border-t border-[var(--po-border-subtle)] py-8 text-center text-xs text-[var(--po-text-3)]">
        <div className="mx-auto max-w-6xl px-6">
          <p className="m-0">
            ProofOven Documentation — Built with TanStack Start, TanStack Router,
            TanStack Table &amp; Shiki.
          </p>
          <p className="mt-1.5 mb-0">
            Core Rust workspace dual-licensed under MIT OR Apache-2.0.
          </p>
        </div>
      </footer>
    </div>
  )
}
