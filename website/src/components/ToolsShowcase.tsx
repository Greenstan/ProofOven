import { useEffect, useState, type ComponentType, type SVGProps } from 'react'
import { Link } from '@tanstack/react-router'
import { ArrowUpRight } from 'lucide-react'
import {
  AttackIcon,
  BakeIcon,
  BigOIcon,
  CookIcon,
  EstimateIcon,
  PantryIcon,
  RoastIcon,
  TestIcon,
  TraceIcon,
} from './ToolIcons'

interface BarRow {
  label: string
  sublabel?: string
  value: number
  display: string
  accent?: boolean
}

interface ToolSpec {
  id: string
  cmd: string
  shortName: string
  role: string
  group: 'Core' | 'Analysis' | 'Roadmap'
  status: 'AVAILABLE' | 'SOON'
  accent: string
  Icon: ComponentType<SVGProps<SVGSVGElement>>
  description: string
  commands: string[]
  docsRoute: string
  docsLabel: string
  panelTitle: string
  panelSubtitle: string
  panelKind: 'bars' | 'list' | 'verdicts'
  bars?: BarRow[]
  listItems?: Array<{ tag: string; text: string; soon?: boolean }>
  panelNote?: string
}

const TOOLS: ToolSpec[] = [
  {
    id: 'roast',
    cmd: 'oven roast',
    shortName: 'roast',
    role: 'VM & Protocol Simulator',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#E05A47',
    Icon: RoastIcon,
    description:
      'Run standalone crypto math, ciphers, and multi-party protocols on a memory-safe Rust VM with deterministic seeded replays, live OS entropy, and per-party transcript views.',
    commands: [
      'oven roast psi_ca.oven --seed 0xC0FFEE',
      "oven eval caesar.oven 'caesar_enc(pt, 3)'",
      'oven repl math_demo.oven',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Execution guide',
    panelTitle: 'Conciseness — Math, P-256 ECC & Shamir',
    panelSubtitle: 'Lines of code for the same P-256 ECDH + Shamir secret-sharing workflow',
    panelKind: 'bars',
    bars: [
      { label: 'ProofOven', sublabel: '.oven', value: 16, display: '16 LOC', accent: true },
      { label: 'Python 3', sublabel: 'pure', value: 107, display: '107 LOC' },
      { label: 'Rust', sublabel: 'num-bigint', value: 136, display: '136 LOC' },
    ],
    panelNote: 'Median runtime on the same workload: 10.3 ms in ProofOven vs 164.4 ms (Python) and 97.9 ms (Rust).',
  },
  {
    id: 'bake',
    cmd: 'oven bake',
    shortName: 'bake',
    role: 'L0–L3 Formal Prover',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#0D9488',
    Icon: BakeIcon,
    description:
      'Verify security games progressively from high-level sketches (L0) to machine-checked Lean 4 certificates (L3) — checking information flow, reduction soundness, and concrete bit-security.',
    commands: [
      'oven bake psi_ca.oven --level L2 --synthesize-sim',
      'oven bake hybrid_kem.oven --level L3 --quantum',
      'oven bake app.oven --strict --format sarif',
    ],
    docsRoute: '/guide/05-proofs-and-baking',
    docsLabel: 'Proofs & baking',
    panelTitle: 'Formal verdicts & CI exit codes',
    panelSubtitle: 'Consistent machine-readable outcomes across terminal, JSON, and SARIF',
    panelKind: 'verdicts',
    listItems: [
      { tag: '✓ BAKED (0)', text: 'Zero admits, Lean 4 kernel verified, clean axioms, and proven bits meet target' },
      { tag: '◐ PAR-BAKED (0/2)', text: 'Valid proof outline passing all soundness checks with open admit steps' },
      { tag: '◔ UNDERBAKED (3)', text: 'Blocked by a soundness check or a missing hardness assumption' },
      { tag: '⚠ BURNT (4)', text: 'Proof holds, but concrete classical or quantum security is below target' },
      { tag: '🔥 BURNT (5)', text: 'Verified attack witness found, falsified reduction, or Lean kernel rejection' },
    ],
  },
  {
    id: 'attack',
    cmd: 'oven attack',
    shortName: 'attack',
    role: 'Automated Cryptanalysis',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#EA580C',
    Icon: AttackIcon,
    description:
      'Run built-in cryptanalysis engines alongside custom detector and attack_model plugins. Every candidate attack is re-executed against the VM before reporting BURNT — zero false positives.',
    commands: [
      'oven attack caesar.oven --pillar sym',
      'oven attack withdraw.oven --pillar zk',
      'oven attack schnorr.oven --pillar ros',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Cryptanalysis',
    panelTitle: 'Built-in attack pillars & pure-Rust solver',
    panelSubtitle: 'Reports the exact search horizon when no attack is found — never claims "Secure"',
    panelKind: 'list',
    listItems: [
      { tag: '--pillar nt', text: 'CRT/Hastad, Coppersmith, Wiener, Pollard-rho, LLL/BKZ HNP & small LWE' },
      { tag: '--pillar sym', text: 'MILP/SAT differential & linear trails, classical cipher breaks & ECB leaks' },
      { tag: '--pillar bv', text: 'Pure-Rust CDCL SAT solver with LRAT proofs and bit-vector bit-blasting' },
      { tag: '--pillar zk', text: 'Under-constrained witnesses, missing range checks & Fiat-Shamir Frozen Heart' },
      { tag: '--pillar ros', text: 'Concurrent 3-move linear Schnorr & blind-signature ROS attack detector' },
    ],
  },
  {
    id: 'cook',
    cmd: 'oven cook',
    shortName: 'cook',
    role: 'Single-Source Exporter',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#CA8A04',
    Icon: CookIcon,
    description:
      'Export Overleaf-ready LaTeX, standalone native executables, Lean 4 proof modules, or safe no_std Rust directly from one hash-pinned .oven specification.',
    commands: [
      'oven cook psi_ca.oven --to latex --out tex/',
      'oven cook psi_ca.oven --to bin --out ./psi-ca',
      'oven cook cipher.oven --to rust --certify',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Export targets',
    panelTitle: 'Zero-drift deliverables from one source',
    panelSubtitle: 'Every generated artifact is stamped with the specification’s BLAKE3 digest',
    panelKind: 'list',
    listItems: [
      { tag: '--to latex', text: 'cryptocode, algorithm2e, TikZ sequence diagrams & companion BibTeX' },
      { tag: '--to bin', text: 'Standalone native executable defaulting to live 256-bit OS entropy' },
      { tag: '--to lean', text: 'Standalone Lean 4 certificate module ready for lake build' },
      { tag: '--to rust', text: 'Safe no_std Rust with optional Aeneas formal verification bridge' },
    ],
  },
  {
    id: 'bigo',
    cmd: 'oven bigo',
    shortName: 'bigo',
    role: 'Asymptotic Complexity',
    group: 'Analysis',
    status: 'AVAILABLE',
    accent: '#7C3AED',
    Icon: BigOIcon,
    description:
      'Infer static Big-O / Theta bounds across time, depth, communication bits, rounds, oracle queries, space, and qubits — then cross-check against empirical parameter sweeps.',
    commands: [
      'oven bigo psi_ca.oven --axes all --empirical',
      'oven bigo psi_ca.oven --sweep n=16..256 --latex',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Complexity guide',
    panelTitle: 'Static recurrence + empirical verification',
    panelSubtitle: 'Flags mismatches automatically if empirical scaling disagrees with declared @Cost bounds',
    panelKind: 'bars',
    bars: [
      { label: 'time', sublabel: 'ops', value: 78, display: 'O(δ · |X|)', accent: true },
      { label: 'comm', sublabel: 'bits', value: 62, display: 'O(δ · |X| · λ)' },
      { label: 'rounds', sublabel: 'sync', value: 38, display: 'O(δ)' },
      { label: 'queries', sublabel: 'ROM H', value: 28, display: 'O(δ)' },
    ],
    panelNote: 'Emit ready-to-paste complexity tables for papers with --latex.',
  },
  {
    id: 'estimate',
    cmd: 'oven estimate',
    shortName: 'estimate',
    role: 'Concrete Security Bits',
    group: 'Analysis',
    status: 'AVAILABLE',
    accent: '#2563EB',
    Icon: EstimateIcon,
    description:
      'Compute concrete classical and post-quantum security bits, surface bottleneck assumptions and tightness losses, and synthesize minimal parameter sets.',
    commands: [
      'oven estimate kem.oven --target-bits 128 --quantum',
      'oven estimate lwe.oven --synthesize-params --plot',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Estimator reference',
    panelTitle: 'Supported hardness families',
    panelSubtitle: 'Built-in pure-Rust estimators — no SageMath or external scripts required',
    panelKind: 'list',
    listItems: [
      { tag: 'ml-kem / mlwe', text: 'Primal & dual BKZ core-SVP and sieving bounds (FIPS 203)' },
      { tag: 'ml-dsa / slh-dsa', text: 'Lattice & hash-only post-quantum signature margins (FIPS 204/205)' },
      { tag: 'ddh / dlog / rsa', text: 'Pollard-rho, GNFS & TNFS classical bounds (drops to 0 bits under --quantum)' },
      { tag: 'mceliece / mq / lpn', text: 'Code-based, multivariate quadratic & LPN concrete estimates' },
    ],
  },
  {
    id: 'test',
    cmd: 'oven test',
    shortName: 'test',
    role: 'KAT & Property Runner',
    group: 'Analysis',
    status: 'AVAILABLE',
    accent: '#16A34A',
    Icon: TestIcon,
    description:
      'Run inline unit tests, randomized property tests with automatic counterexample shrinking, and NIST/RFC/Wycheproof known-answer vectors right next to your spec.',
    commands: [
      'oven test caesar.oven --seed 0x50524F4F46',
      'oven test --tier pr --junit report.xml',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Testing guide',
    panelTitle: 'Measured runtime & memory — Stdlib Crypto Batch',
    panelSubtitle: '500× AES-128 + 500× SHA-256 + 500× CRT (lower is faster)',
    panelKind: 'bars',
    bars: [
      { label: 'ProofOven', sublabel: 'stdlib', value: 7.4, display: '7.40 ms · 8.3 MiB', accent: true },
      { label: 'Python 3', sublabel: 'PyCA crypto', value: 113.6, display: '113.6 ms · 23.6 MiB' },
      { label: 'Rust', sublabel: 'RustCrypto', value: 2.1, display: '2.10 ms · 1.9 MiB' },
    ],
    panelNote: 'Same batch takes 12 lines in ProofOven vs 29 (Python) and 39 (Rust).',
  },
  {
    id: 'pantry',
    cmd: 'oven pantry',
    shortName: 'pantry',
    role: 'Packages & Solver Packs',
    group: 'Roadmap',
    status: 'SOON',
    accent: '#D97706',
    Icon: PantryIcon,
    description:
      'Manage ProofOven.kitchen manifests, reproducible lockfiles, and optional isolated solver packs for Lean 4, SMT, and algebraic backends.',
    commands: [
      'oven pantry install @pack/lean',
      'oven pantry install @pack/smt',
      'oven doctor',
    ],
    docsRoute: '/cli/pantry-and-kitchen',
    docsLabel: 'Pantry & Kitchen',
    panelTitle: 'Built-in core & optional solver packs',
    panelSubtitle: 'Heavy external toolchains are opt-in and isolated in separate processes',
    panelKind: 'list',
    listItems: [
      { tag: '@pack/lean', text: 'Prebuilt Lean 4 toolchain & cached proof libraries' },
      { tag: '@pack/smt', text: 'External Z3 / cvc5 finite-field SMT solver integration' },
      { tag: '@pack/verify-rust', text: 'Charon + Aeneas Rust-to-Lean verification bridge' },
      { tag: '@pack/groebner', text: 'msolve Gröbner-basis algebraic solver', soon: true },
      { tag: 'registry', text: 'Remote package publishing with oven pantry publish', soon: true },
    ],
  },
  {
    id: 'trace',
    cmd: 'oven trace',
    shortName: 'trace',
    role: 'Time-Travel Debugger',
    group: 'Roadmap',
    status: 'SOON',
    accent: '#B45309',
    Icon: TraceIcon,
    description:
      'Step forward and backward through saved .oventrace.jsonl transcripts with side-by-side PartyView panes, conditional breakpoints, and DAP editor integration.',
    commands: [
      'oven trace psi_ca.oven --tui --break-on nonce_reuse',
      'oven trace run.oventrace.jsonl --dap-stdio',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Tracing roadmap',
    panelTitle: 'Time-travel protocol debugging',
    panelSubtitle: 'Inspect messages, coin flips, and oracle queries without re-running',
    panelKind: 'list',
    listItems: [
      { tag: '--break-on', text: 'Halt on abort, oracle:<H>, nonce_reuse, or round:<r>' },
      { tag: '--dap-stdio', text: 'Connect VS Code / Neovim breakpoints & reverse stepping' },
      { tag: '--into-primitives', text: 'Step inside SHA-256 rounds, AES SubBytes & NTT butterflies', soon: true },
      { tag: 'round inspector', text: 'Opt-in per-round compression and state diff inspector', soon: true },
    ],
  },
]

const GROUPS: Array<ToolSpec['group']> = ['Core', 'Analysis', 'Roadmap']

export function ToolsShowcase() {
  const [activeId, setActiveId] = useState(TOOLS[0].id)

  useEffect(() => {
    const observer = new IntersectionObserver(
      (entries) => {
        for (const entry of entries) {
          if (entry.isIntersecting) {
            setActiveId(entry.target.id.replace(/^tool-/, ''))
            break
          }
        }
      },
      { rootMargin: '-25% 0px -60% 0px', threshold: 0 },
    )

    for (const tool of TOOLS) {
      const el = document.getElementById(`tool-${tool.id}`)
      if (el) observer.observe(el)
    }
    return () => observer.disconnect()
  }, [])

  return (
    <section className="mx-auto max-w-6xl px-6 py-16 sm:py-24">
      {/* ProofOven-native section header */}
      <div className="mb-10 border-b border-[var(--po-border-subtle)] pb-8">
        <div className="flex flex-col justify-between gap-4 md:flex-row md:items-end">
          <div>
            <p className="m-0 font-mono text-xs font-semibold tracking-wider text-[var(--po-brand-1)] uppercase">
              The oven CLI
            </p>
            <h2 className="mt-2 mb-0 text-3xl leading-tight font-extrabold tracking-tight text-[var(--po-text-1)] sm:text-4xl">
              From first sketch to Lean 4 certificate.
            </h2>
          </div>
          <p className="m-0 max-w-md text-sm leading-relaxed text-[var(--po-text-2)]">
            Every stage of the cryptographic workflow runs against the same{' '}
            <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">
              .oven
            </code>{' '}
            source — no glue scripts between simulator, solver, prover, and
            paper.
          </p>
        </div>
      </div>

      <div className="flex gap-8 lg:gap-10">
        {/* Grouped sticky rail */}
        <aside className="hidden w-44 shrink-0 lg:block">
          <nav
            className="sticky top-24 space-y-5"
            aria-label="ProofOven CLI tools"
          >
            {GROUPS.map((group) => {
              const items = TOOLS.filter((t) => t.group === group)
              return (
                <div key={group}>
                  <div className="mb-1.5 px-2.5 text-[10px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
                    {group}
                  </div>
                  <div className="space-y-0.5">
                    {items.map((t) => {
                      const active = activeId === t.id
                      return (
                        <a
                          key={t.id}
                          href={`#tool-${t.id}`}
                          className={`flex items-center justify-between rounded-lg px-2.5 py-1.5 text-sm no-underline transition-colors ${
                            active
                              ? 'bg-[var(--po-bg-soft)] font-semibold text-[var(--po-text-1)] ring-1 ring-[var(--po-border)]'
                              : 'text-[var(--po-text-3)] hover:bg-[var(--po-bg-soft)]/60 hover:text-[var(--po-text-1)]'
                          }`}
                        >
                          <span className="flex items-center gap-2 truncate">
                            <span
                              className="h-2 w-2 shrink-0 rounded-full transition-transform"
                              style={{
                                backgroundColor: t.accent,
                                opacity: active ? 1 : 0.45,
                                transform: active ? 'scale(1.15)' : 'scale(1)',
                              }}
                            />
                            <span className="font-mono text-[13px]">
                              {t.shortName}
                            </span>
                          </span>
                          {t.status === 'SOON' && (
                            <span className="rounded bg-amber-500/15 px-1.5 py-0.5 text-[9px] font-bold text-amber-700 uppercase dark:text-amber-300">
                              soon
                            </span>
                          )}
                        </a>
                      )
                    })}
                  </div>
                </div>
              )
            })}
          </nav>
        </aside>

        {/* Stacked hearth-styled tool cards */}
        <div className="min-w-0 flex-1 space-y-6">
          {TOOLS.map((tool) => {
            const Icon = tool.Icon
            const maxBar = Math.max(
              1,
              ...(tool.bars?.map((b) => b.value) ?? [1]),
            )

            return (
              <article
                key={tool.id}
                id={`tool-${tool.id}`}
                className="scroll-mt-24 overflow-hidden rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/70 transition-colors hover:border-[var(--po-border)]"
              >
                {/* Tinted top header bar with ProofOven icon */}
                <div
                  className="flex flex-wrap items-center justify-between gap-4 border-b border-[var(--po-border-subtle)] px-5 py-4 sm:px-6"
                  style={{
                    background: `linear-gradient(90deg, color-mix(in srgb, ${tool.accent} 12%, transparent) 0%, transparent 65%)`,
                  }}
                >
                  <div className="flex items-center gap-3.5">
                    <Icon className="h-11 w-11 shrink-0 sm:h-12 sm:w-12" />
                    <div>
                      <div className="flex flex-wrap items-center gap-2">
                        <h3 className="m-0 font-mono text-lg font-extrabold tracking-tight text-[var(--po-text-1)] sm:text-xl">
                          {tool.cmd}
                        </h3>
                        {tool.status === 'SOON' ? (
                          <span className="rounded-full border border-amber-500/35 bg-amber-500/15 px-2 py-0.5 text-[10px] font-bold tracking-wide text-amber-700 uppercase dark:text-amber-300">
                            Coming soon
                          </span>
                        ) : (
                          <span
                            className="rounded-full px-2 py-0.5 text-[10px] font-semibold tracking-wide"
                            style={{
                              backgroundColor: `color-mix(in srgb, ${tool.accent} 14%, transparent)`,
                              color: tool.accent,
                            }}
                          >
                            {tool.role}
                          </span>
                        )}
                      </div>
                      {tool.status === 'SOON' && (
                        <div className="mt-0.5 text-xs text-[var(--po-text-3)]">
                          {tool.role}
                        </div>
                      )}
                    </div>
                  </div>

                  <Link
                    to={tool.docsRoute as any}
                    className="inline-flex items-center gap-1 rounded-lg border border-[var(--po-border)] bg-[var(--po-bg)] px-3 py-1.5 text-xs font-semibold text-[var(--po-text-2)] no-underline transition-colors hover:border-[var(--po-brand-1)]/50 hover:text-[var(--po-brand-1)]"
                  >
                    {tool.docsLabel}
                    <ArrowUpRight className="h-3.5 w-3.5" />
                  </Link>
                </div>

                {/* Balanced 2-column body */}
                <div className="grid grid-cols-1 divide-y divide-[var(--po-border-subtle)] md:grid-cols-12 md:divide-x md:divide-y-0">
                  {/* Left: summary + CLI usage */}
                  <div className="flex flex-col justify-between p-5 sm:p-6 md:col-span-6">
                    <p className="m-0 text-sm leading-relaxed text-[var(--po-text-2)]">
                      {tool.description}
                    </p>

                    <div className="mt-5 overflow-x-auto rounded-xl border border-[var(--po-border-subtle)] bg-[var(--po-bg)] px-4 py-3 font-mono text-[12px] leading-relaxed">
                      {tool.commands.map((line) => (
                        <div key={line} className="whitespace-nowrap">
                          <span
                            className="mr-2 select-none font-bold"
                            style={{ color: tool.accent }}
                          >
                            $
                          </span>
                          <span className="text-[var(--po-text-1)]">{line}</span>
                        </div>
                      ))}
                    </div>
                  </div>

                  {/* Right: benchmarks / verdicts / capabilities */}
                  <div className="flex flex-col justify-between bg-[var(--po-bg)]/45 p-5 sm:p-6 md:col-span-6">
                    <div>
                      <h4 className="m-0 text-sm font-bold text-[var(--po-text-1)]">
                        {tool.panelTitle}
                      </h4>
                      <p className="mt-1 mb-0 text-xs text-[var(--po-text-3)]">
                        {tool.panelSubtitle}
                      </p>

                      {tool.panelKind === 'bars' && tool.bars && (
                        <div className="mt-5 space-y-3.5">
                          {tool.bars.map((row) => {
                            const pct = Math.max(
                              6,
                              Math.round((row.value / maxBar) * 100),
                            )
                            return (
                              <div
                                key={row.label}
                                className="grid grid-cols-12 items-center gap-3"
                              >
                                <div className="col-span-4 sm:col-span-3">
                                  <div className="text-xs font-semibold text-[var(--po-text-1)]">
                                    {row.label}
                                  </div>
                                  {row.sublabel && (
                                    <div className="text-[11px] text-[var(--po-text-3)]">
                                      {row.sublabel}
                                    </div>
                                  )}
                                </div>
                                <div className="col-span-5 h-3.5 overflow-hidden rounded-full bg-[var(--po-bg-mute)] sm:col-span-6">
                                  <div
                                    className="h-full rounded-full transition-all duration-500"
                                    style={{
                                      width: `${pct}%`,
                                      backgroundColor: row.accent
                                        ? tool.accent
                                        : 'var(--po-text-3)',
                                      opacity: row.accent ? 0.92 : 0.35,
                                    }}
                                  />
                                </div>
                                <div
                                  className={`col-span-3 text-right font-mono text-[11px] whitespace-nowrap sm:text-xs ${
                                    row.accent
                                      ? 'font-bold text-[var(--po-text-1)]'
                                      : 'text-[var(--po-text-2)]'
                                  }`}
                                >
                                  {row.display}
                                </div>
                              </div>
                            )
                          })}
                        </div>
                      )}

                      {(tool.panelKind === 'list' ||
                        tool.panelKind === 'verdicts') &&
                        tool.listItems && (
                          <ul className="m-0 mt-4 list-none space-y-2 p-0">
                            {tool.listItems.map((item) => (
                              <li
                                key={item.tag}
                                className="flex flex-col gap-0.5 rounded-lg border border-[var(--po-border-subtle)] bg-[var(--po-bg)] px-3 py-2 sm:flex-row sm:items-baseline sm:gap-2.5"
                              >
                                <span
                                  className="shrink-0 font-mono text-[11px] font-bold whitespace-nowrap"
                                  style={{
                                    color:
                                      tool.panelKind === 'verdicts'
                                        ? undefined
                                        : tool.accent,
                                  }}
                                >
                                  {item.tag}
                                </span>
                                <span className="flex-1 text-xs leading-snug text-[var(--po-text-2)]">
                                  {item.text}
                                </span>
                                {item.soon && (
                                  <span className="w-fit shrink-0 rounded bg-amber-500/15 px-1.5 py-0.5 text-[9px] font-bold text-amber-700 uppercase dark:text-amber-300">
                                    soon
                                  </span>
                                )}
                              </li>
                            ))}
                          </ul>
                        )}
                    </div>

                    {tool.panelNote && (
                      <p className="mt-4 mb-0 text-[11px] text-[var(--po-text-3)]">
                        {tool.panelNote}
                      </p>
                    )}
                  </div>
                </div>
              </article>
            )
          })}
        </div>
      </div>
    </section>
  )
}
