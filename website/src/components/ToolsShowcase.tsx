import { useEffect, useState, type ComponentType, type SVGProps } from 'react'
import { Link } from '@tanstack/react-router'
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
  status: 'AVAILABLE' | 'SOON'
  sticker: string
  accentBg: string
  barColor: string
  Icon: ComponentType<SVGProps<SVGSVGElement>>
  description: string
  replaces?: string[]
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
    status: 'AVAILABLE',
    sticker: 'REWRITES SCRIPTS',
    accentBg: '#FF7FA8',
    barColor: '#FF5C93',
    Icon: RoastIcon,
    description:
      'Runs standalone crypto math, ciphers, and multi-party protocols on a safe Rust VM with seeded replays, live OS entropy, and per-party PartyView logs.',
    replaces: ['python', 'sage', 'ad-hoc sims'],
    commands: [
      '$ oven roast psi_ca.oven --seed 0xC0FFEE',
      '$ oven eval caesar.oven \'caesar_enc(pt, 3)\'',
      '$ oven repl math_demo.oven',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Execution docs',
    panelTitle: 'Code conciseness — Math, P-256 ECC & Shamir (W3)',
    panelSubtitle: 'Normalized lines of code (lower is shorter) from benchmarks/phase01_cross_tool',
    panelKind: 'bars',
    bars: [
      { label: 'ProofOven', sublabel: '.oven', value: 16, display: '16 LOC', accent: true },
      { label: 'Python 3', sublabel: 'pure', value: 107, display: '107 LOC' },
      { label: 'Rust', sublabel: 'num-bigint', value: 136, display: '136 LOC' },
    ],
    panelNote: 'W3 also ran in 10.28 ms wall median vs 164.42 ms (Python) and 97.88 ms (Rust).',
  },
  {
    id: 'bake',
    cmd: 'oven bake',
    status: 'AVAILABLE',
    sticker: 'CERTIFIED L3',
    accentBg: '#5FE3C7',
    barColor: '#14B8A6',
    Icon: BakeIcon,
    description:
      'Proves protocol security progressively from L0 sketches to L3 Lean 4 kernel certificates — enforcing Owl info-flow, Adequacy Gates 1–5, and concrete bit-security.',
    replaces: ['easycrypt', 'cryptoverif'],
    commands: [
      '$ oven bake psi_ca.oven --level L2 --synthesize-sim',
      '$ oven bake hybrid_kem.oven --level L3 --quantum',
      '$ oven bake app.oven --strict --format sarif',
    ],
    docsRoute: '/guide/05-proofs-and-baking',
    docsLabel: 'Proving docs',
    panelTitle: 'Deterministic bake verdicts & CI exit codes',
    panelSubtitle: 'Every theorem ends in one formal verdict across terminal, JSON, and SARIF',
    panelKind: 'verdicts',
    listItems: [
      { tag: '✓ BAKED (0)', text: 'Zero admit, Lean 4 kernel verified, #print axioms clean, lambda_prov >= target' },
      { tag: '◐ PAR-BAKED (0/2)', text: 'Valid L2 outline passing Adequacy Gates 1–5 with open admit hops' },
      { tag: '◔ UNDERBAKED (3)', text: 'Blocked by Adequacy Gates 1–5 or missing assumption' },
      { tag: '⚠ BURNT (4)', text: 'Valid proof, but concrete classical or quantum bits below target' },
      { tag: '🔥 BURNT (5)', text: 'Re-executed attack witness, falsified reduction, or Lean reject' },
    ],
  },
  {
    id: 'attack',
    cmd: 'oven attack',
    status: 'AVAILABLE',
    sticker: 'ZERO FALSE +',
    accentBg: '#FF8A65',
    barColor: '#F97316',
    Icon: AttackIcon,
    description:
      'Runs built-in cryptanalysis pillars plus user-defined detector and attack_model plugins. Re-executes every witness against proofoven-eval before reporting BURNT.',
    replaces: ['custom scripts', 'manual audits'],
    commands: [
      '$ oven attack caesar.oven --pillar sym',
      '$ oven attack withdraw.oven --pillar zk',
      '$ oven attack schnorr.oven --pillar ros',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Cryptanalysis docs',
    panelTitle: 'Built-in attack pillars & pure-Rust solver',
    panelSubtitle: 'When no attack is found, emits an Epistemic Horizon Receipt (never claims "Secure")',
    panelKind: 'list',
    listItems: [
      { tag: '--pillar nt', text: 'CRT/Hastad, Coppersmith, Wiener, Pollard-rho, LLL/BKZ HNP & small LWE' },
      { tag: '--pillar sym', text: 'MILP/SAT differential & linear trails, classical BRK-19..21, BRK-ECB' },
      { tag: '--pillar bv', text: 'Pure-Rust proofoven-solver (CDCL + 1-UIP + LRAT + QF_BV bit-blaster)' },
      { tag: '--pillar zk', text: 'Under-constrained witnesses, missing range checks & Frozen Heart' },
      { tag: '--pillar ros', text: 'Concurrent 3-move linear Schnorr / blind-signature ROS detector' },
    ],
  },
  {
    id: 'cook',
    cmd: 'oven cook',
    status: 'AVAILABLE',
    sticker: '4 TARGETS',
    accentBg: '#FDE067',
    barColor: '#EAB308',
    Icon: CookIcon,
    description:
      'Exports camera-ready Overleaf LaTeX, standalone native CLI executables, Lean 4 kernel modules, or safe no_std Rust directly from one BLAKE3-stamped .oven source.',
    commands: [
      '$ oven cook psi_ca.oven --to latex --out tex/',
      '$ oven cook psi_ca.oven --to bin --out ./psi-ca',
      '$ oven cook cipher.oven --to rust --certify',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Cooking docs',
    panelTitle: 'Zero-drift single-source deliverables',
    panelSubtitle: 'Every generated artifact stays pinned to your TypedIR BLAKE3 digest',
    panelKind: 'list',
    listItems: [
      { tag: '--to latex', text: 'cryptocode, algorithm2e, TikZ sequence diagrams & Companion BibTeX' },
      { tag: '--to bin', text: 'Standalone native executable defaulting to live 256-bit OsRng entropy' },
      { tag: '--to lean', text: 'Standalone Lean 4 StatePkg / BitWordSem / VCVio certificate module' },
      { tag: '--to rust', text: 'Safe Rust (--certify) or external Aeneas audit (--verify-aeneas)' },
    ],
  },
  {
    id: 'bigo',
    cmd: 'oven bigo',
    status: 'AVAILABLE',
    sticker: 'MULTI-AXIS',
    accentBg: '#C4B5FD',
    barColor: '#8B5CF6',
    Icon: BigOIcon,
    description:
      'Infers static Big-O / Theta complexity across time, depth, communication bits, rounds, oracle queries, space, and qubits — then cross-checks with empirical sweeps.',
    commands: [
      '$ oven bigo psi_ca.oven --axes all --empirical',
      '$ oven bigo psi_ca.oven --sweep n=16..256 --latex',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Complexity docs',
    panelTitle: 'Static recurrence + empirical verification',
    panelSubtitle: 'Automatically flags W_BIGO_MISMATCH if fitted exponent disagrees with @ Cost',
    panelKind: 'bars',
    bars: [
      { label: 'time', sublabel: 'ops', value: 78, display: 'O(δ · |X|)', accent: true },
      { label: 'comm', sublabel: 'bits', value: 62, display: 'O(δ · |X| · λ)' },
      { label: 'rounds', sublabel: 'sync', value: 38, display: 'O(δ)' },
      { label: 'queries', sublabel: 'ROM H', value: 28, display: 'O(δ)' },
    ],
    panelNote: 'Export ready-to-paste complexity tables to Overleaf with --latex.',
  },
  {
    id: 'estimate',
    cmd: 'oven estimate',
    status: 'AVAILABLE',
    sticker: 'PQ READY',
    accentBg: '#93C5FD',
    barColor: '#3B82F6',
    Icon: EstimateIcon,
    description:
      'Computes concrete classical and post-quantum bit-security, highlights bottleneck assumptions and tightness gaps, and synthesizes minimum parameter sets.',
    replaces: ['manual spreadsheets'],
    commands: [
      '$ oven estimate kem.oven --target-bits 128 --quantum',
      '$ oven estimate lwe.oven --synthesize-params --plot',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Estimator docs',
    panelTitle: 'Supported concrete security families',
    panelSubtitle: 'Built-in proofoven-estimators (Tier-0 pure Rust, no SageMath required)',
    panelKind: 'list',
    listItems: [
      { tag: 'ml-kem / mlwe', text: 'Primal & dual BKZ core-SVP and sieving bounds (FIPS 203)' },
      { tag: 'ml-dsa / slh-dsa', text: 'Lattice & hash-only post-quantum signature margins (FIPS 204/205)' },
      { tag: 'ddh / dlog / rsa', text: 'Pollard-rho, GNFS & TNFS classical bounds (0 b Q under --quantum)' },
      { tag: 'mceliece / mq / lpn', text: 'Code-based, multivariate quadratic & LPN concrete estimates' },
    ],
  },
  {
    id: 'test',
    cmd: 'oven test',
    status: 'AVAILABLE',
    sticker: 'KAT + PROP',
    accentBg: '#86EFAC',
    barColor: '#22C55E',
    Icon: TestIcon,
    description:
      'Runs inline unit tests, randomized property tests with automatic shrinking, and NIST/RFC/Wycheproof known-answer vectors right alongside your cipher or protocol.',
    commands: [
      '$ oven test caesar.oven --seed 0x50524F4F46',
      '$ oven test --tier pr --junit report.xml',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Testing docs',
    panelTitle: 'Measured runtime & memory (W5 Stdlib Batch)',
    panelSubtitle: '500x AES-128 + 500x SHA-256 + 500x CRT (lower is better)',
    panelKind: 'bars',
    bars: [
      { label: 'ProofOven', sublabel: 'stdlib', value: 7.4, display: '7.40 ms · 8.3 MiB', accent: true },
      { label: 'Python 3', sublabel: 'PyCA crypto', value: 113.6, display: '113.6 ms · 23.6 MiB' },
      { label: 'Rust', sublabel: 'RustCrypto', value: 2.1, display: '2.10 ms · 1.9 MiB' },
    ],
    panelNote: 'W5 takes 12 normalized LOC in ProofOven vs 29 (Python) and 39 (Rust).',
  },
  {
    id: 'pantry',
    cmd: 'oven pantry',
    status: 'SOON',
    sticker: 'PACKS + SOON',
    accentBg: '#F7D0A0',
    barColor: '#EA7824',
    Icon: PantryIcon,
    description:
      'Manages ProofOven.kitchen manifests, deterministic proofoven.lock files, and optional subprocess-isolated Tier-2 packs (@pack/lean, @pack/smt, @pack/groebner).',
    commands: [
      '$ oven pantry install @pack/lean',
      '$ oven pantry install @pack/smt',
      '$ oven doctor',
    ],
    docsRoute: '/cli/pantry-and-kitchen',
    docsLabel: 'Pantry docs',
    panelTitle: 'Tier-0 default core & opt-in Tier-2 IPC packs',
    panelSubtitle: 'GPL/LGPL and heavy external solvers stay strictly isolated over subprocess IPC',
    panelKind: 'list',
    listItems: [
      { tag: '@pack/lean', text: 'Prebuilt Lean 4 toolchain & cached .olean artifacts' },
      { tag: '@pack/smt', text: 'External Z3 / cvc5 (QF_FF) over SMT-LIB2 subprocess IPC' },
      { tag: '@pack/verify-rust', text: 'Charon + Aeneas Rust-to-Lean verification bridge' },
      { tag: '@pack/groebner', text: 'msolve algebraic solver (GPL-2.0+ isolated IPC)', soon: true },
      { tag: 'registry', text: 'Remote `oven pantry publish` package registry', soon: true },
    ],
  },
  {
    id: 'trace',
    cmd: 'oven trace',
    status: 'SOON',
    sticker: 'SOON: PHASE 4',
    accentBg: '#FDBA74',
    barColor: '#D97706',
    Icon: TraceIcon,
    description:
      'Step forward and backward through saved .oventrace.jsonl transcripts with side-by-side PartyView panes, conditional breakpoints, and DAP IDE integration.',
    commands: [
      '$ oven trace psi_ca.oven --tui --break-on nonce_reuse',
      '$ oven trace run.oventrace.jsonl --dap-stdio',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Tracing docs',
    panelTitle: 'Time-travel debugging & Phase 4 roadmap',
    panelSubtitle: 'Inspect every message, coin flip, and oracle query without re-running',
    panelKind: 'list',
    listItems: [
      { tag: '--break-on', text: 'Halt on abort, oracle:<H>, nonce_reuse, or round:<r>' },
      { tag: '--dap-stdio', text: 'Connect VS Code / Neovim breakpoints & reverse stepping' },
      { tag: '--into-primitives', text: 'Step inside SHA-256 W[0..64], AES SubBytes & NTT butterflies', soon: true },
      { tag: 'SHA256_trace', text: 'Explicit opt-in per-round compression state inspector', soon: true },
    ],
  },
]

function StarburstBadge({ label, soon }: { label: string; soon?: boolean }) {
  return (
    <div
      className={`relative flex h-16 w-16 shrink-0 rotate-6 items-center justify-center sm:h-[72px] sm:w-[72px] ${
        soon ? 'text-[#241913]' : 'text-[#241913]'
      }`}
      aria-label={label}
    >
      <svg viewBox="0 0 100 100" className="absolute inset-0 h-full w-full drop-shadow-xs">
        <polygon
          points="50,2 58,15 73,7 74,22 90,22 83,36 98,44 85,53 95,67 79,68 82,84 67,78 62,94 50,83 38,94 33,78 18,84 21,68 5,67 15,53 2,44 17,36 10,22 26,22 27,7 42,15"
          fill={soon ? '#FFF3A8' : '#FFFFFF'}
          stroke="#241913"
          strokeWidth="3.5"
          strokeLinejoin="round"
        />
      </svg>
      <span className="relative z-10 px-2 text-center text-[9px] leading-[1.08] font-black tracking-tight uppercase sm:text-[9.5px]">
        {label}
      </span>
    </div>
  )
}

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
      {/* Bun-style bold header row */}
      <div className="mb-12 flex flex-col justify-between gap-4 md:flex-row md:items-end">
        <div>
          <h2 className="m-0 text-3xl leading-[1.12] font-black tracking-tight text-[var(--po-text-1)] sm:text-5xl">
            Nine tools, one binary.
            <br />
            <span className="text-[var(--po-text-3)]">
              Adopt one, or all of them.
            </span>
          </h2>
        </div>
        <p className="m-0 max-w-sm text-sm leading-relaxed text-[var(--po-text-2)]">
          Use <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">oven roast</code>,{' '}
          <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">oven attack</code>, or{' '}
          <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">oven bake</code> directly on{' '}
          <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">.oven</code> files. Zero glue scripts required.
        </p>
      </div>

      <div className="flex gap-8 lg:gap-10">
        {/* Sticky left index rail (mirrors bun.sh) */}
        <aside className="hidden w-40 shrink-0 lg:block">
          <nav
            className="sticky top-24 space-y-1 border-l border-[var(--po-border)]"
            aria-label="ProofOven CLI tools"
          >
            {TOOLS.map((t) => {
              const active = activeId === t.id
              return (
                <a
                  key={t.id}
                  href={`#tool-${t.id}`}
                  className={`-ml-px flex items-center justify-between border-l-2 py-1.5 pl-4 text-sm font-medium no-underline transition-colors ${
                    active
                      ? 'font-bold text-[var(--po-text-1)]'
                      : 'border-transparent text-[var(--po-text-3)] hover:text-[var(--po-text-1)]'
                  }`}
                  style={{
                    borderLeftColor: active ? t.barColor : 'transparent',
                  }}
                >
                  <span className="truncate">{t.cmd}</span>
                  {t.status === 'SOON' && (
                    <span className="rounded bg-amber-500/15 px-1 py-0.5 text-[9px] font-bold text-amber-700 uppercase dark:text-amber-300">
                      soon
                    </span>
                  )}
                </a>
              )
            })}
          </nav>
        </aside>

        {/* Stacked 2-column bold tool cards */}
        <div className="min-w-0 flex-1 space-y-7">
          {TOOLS.map((tool) => {
            const Icon = tool.Icon
            const maxBar = Math.max(
              1,
              ...(tool.bars?.map((b) => b.value) ?? [1]),
            )

            return (
              <div
                key={tool.id}
                id={`tool-${tool.id}`}
                className="grid scroll-mt-24 grid-cols-1 overflow-hidden rounded-2xl border border-[var(--po-border)] md:grid-cols-12"
              >
                {/* Left bold pastel card */}
                <div
                  className="relative flex flex-col justify-between p-6 text-[#241913] sm:p-7 md:col-span-6"
                  style={{ backgroundColor: tool.accentBg }}
                >
                  <div>
                    <div className="flex items-start justify-between gap-3">
                      <div className="flex items-center gap-3.5">
                        <Icon className="h-12 w-12 shrink-0 drop-shadow-xs sm:h-14 sm:w-14" />
                        <h3 className="m-0 text-2xl font-black tracking-tight text-[#241913] sm:text-[1.85rem]">
                          {tool.cmd}
                        </h3>
                      </div>
                      <StarburstBadge
                        label={tool.sticker}
                        soon={tool.status === 'SOON'}
                      />
                    </div>

                    <p className="mt-4 mb-0 text-sm leading-relaxed font-medium text-[#2b2019]">
                      {tool.description}
                    </p>

                    {tool.replaces && tool.replaces.length > 0 && (
                      <div className="mt-4">
                        <div className="text-[11px] font-bold tracking-wider text-[#241913]/65 uppercase">
                          Replaces
                        </div>
                        <div className="mt-1 flex flex-wrap gap-x-2.5 gap-y-1 font-mono text-xs font-semibold text-[#241913]/75 line-through decoration-2">
                          {tool.replaces.map((r) => (
                            <span key={r}>{r}</span>
                          ))}
                        </div>
                      </div>
                    )}

                    <pre className="mt-5 mb-0 overflow-x-auto rounded-lg bg-[#121110] px-4 py-3.5 font-mono text-[12px] leading-relaxed text-[#f5efe6]">
                      {tool.commands.join('\n')}
                    </pre>
                  </div>

                  <div className="mt-5">
                    <Link
                      to={tool.docsRoute as any}
                      className="inline-flex items-center gap-1 text-sm font-bold text-[#241913] underline decoration-[#241913]/40 underline-offset-4 transition-colors hover:decoration-[#241913]"
                    >
                      {tool.docsLabel} →
                    </Link>
                  </div>
                </div>

                {/* Right detail / benchmark / capability card */}
                <div className="flex flex-col justify-between bg-[var(--po-bg-soft)] p-6 sm:p-7 md:col-span-6">
                  <div>
                    <h4 className="m-0 text-base font-bold text-[var(--po-text-1)]">
                      {tool.panelTitle}
                    </h4>
                    <p className="mt-1 mb-0 text-xs text-[var(--po-text-3)]">
                      {tool.panelSubtitle}
                    </p>

                    {tool.panelKind === 'bars' && tool.bars && (
                      <div className="mt-6 space-y-4">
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
                                <div className="text-xs font-bold text-[var(--po-text-1)]">
                                  {row.label}
                                </div>
                                {row.sublabel && (
                                  <div className="text-[11px] text-[var(--po-text-3)]">
                                    {row.sublabel}
                                  </div>
                                )}
                              </div>
                              <div className="col-span-5 h-5 overflow-hidden rounded bg-[var(--po-bg-mute)] sm:col-span-6">
                                <div
                                  className="h-full rounded transition-all duration-500"
                                  style={{
                                    width: `${pct}%`,
                                    backgroundColor: row.accent
                                      ? tool.barColor
                                      : 'var(--po-text-3)',
                                    opacity: row.accent ? 1 : 0.45,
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
                        <ul className="m-0 mt-5 list-none space-y-2.5 p-0">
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
                                      : tool.barColor,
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
                    <p className="mt-5 mb-0 text-[11px] text-[var(--po-text-3)]">
                      {tool.panelNote}
                    </p>
                  )}
                </div>
              </div>
            )
          })}
        </div>
      </div>
    </section>
  )
}
