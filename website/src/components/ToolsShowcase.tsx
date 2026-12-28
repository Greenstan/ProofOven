import {
  useEffect,
  useState,
  type ComponentType,
  type CSSProperties,
  type SVGProps,
} from 'react'
import { Link } from '@tanstack/react-router'
import { ArrowUpRight } from 'lucide-react'
import {
  ArtifactIcon,
  AttackIcon,
  BakeIcon,
  BigOIcon,
  CookIcon,
  EstimateIcon,
  PantryIcon,
  ResolveIcon,
  RoastIcon,
  StudioIcon,
  TestIcon,
  TraceIcon,
  VerifyCertIcon,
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
  group: 'Core' | 'Analysis' | 'Ecosystem'
  status: 'AVAILABLE'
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
  listItems?: Array<{ tag: string; text: string }>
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
      'Run standalone crypto math (GF(2^n), Matrix, and first-class Lattice bases with LLL/BKZ), ciphers, and multi-party protocols on a memory-safe Rust VM with deterministic seeded replays, live OS entropy, and per-party transcript views.',
    commands: [
      'oven roast psi_ca.oven --seed 0xC0FFEE',
      "oven eval caesar.oven 'caesar_enc(pt, 3)'",
      'oven repl math_demo.oven',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Execution guide',
    panelTitle: 'Conciseness: Math, P-256 ECC & Shamir',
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
    id: 'resolve',
    cmd: 'oven resolve',
    shortName: 'resolve',
    role: 'Property-Directed Primitive Resolver',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#0284C7',
    Icon: ResolveIcon,
    description:
      'Resolve L0 stub specifications (properties, operational views, threat level, minimum bit-security, and executable behavioral laws) into ranked concrete stdlib primitives or curated combinators, with exact MUS and impossibility diagnostics.',
    commands: [
      'oven resolve stub_aead.oven --quantum',
      'oven resolve app.oven --emit-using',
      'oven resolve app.oven --write',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Resolver guide',
    panelTitle: 'Deterministic resolution & L3 pinning',
    panelSubtitle: 'Shared JSON output across native CLI and WASM playground',
    panelKind: 'list',
    listItems: [
      { tag: 'law checks', text: 'Runs seeded proofoven-eval trials on stub behavioral laws and reports concrete hex counterexamples' },
      { tag: '3-way unsat', text: 'Separates theoretical impossibilities (E_RESOLVE_IMPOSSIBLE_SPEC), legacy-only matches, and exact MUS catalog gaps' },
      { tag: '--write', text: 'Materializes rank-1 concrete imports cleanly into .oven source before L3 strict certification' },
      { tag: '--auto-resolve', text: 'Binds rank-1 matches for L0-L2 roast/bake runs; rejected under L3 --strict until explicitly pinned' },
    ],
  },
  {
    id: 'bake',
    cmd: 'oven bake',
    shortName: 'bake',
    role: 'L0-L3 Fail-Closed Formal Prover',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#0D9488',
    Icon: BakeIcon,
    description:
      'Check security games from L0 sketches up to strict L3 structural proofs under Wave 1\' fail-closed semantics. Structurally clean L3 proofs return PROOFED while BAKED is reserved for V3 semantic certificates (Spec 15 Slice 1). Tactics without a mechanically checked Core soundness lemma fail closed as admit-equivalent, paired with proofoven-certcheck, opt-in --certify-lean / --certify-both, 152 verified rewrite rules, Adequacy Gates 1-6, structured threat validation, and exact rational bound algebra.',
    commands: [
      'oven bake psi_ca.oven --level L3',
      'oven bake hybrid_kem.oven --level L3 --quantum --certify-both',
      'oven bake app.oven --strict --format sarif',
    ],
    docsRoute: '/guide/05-proofs-and-baking',
    docsLabel: 'Proofs & baking',
    panelTitle: 'Fail-closed formal verdicts (Spec 15 F1-F6)',
    panelSubtitle: 'BAKED is reserved for V3 semantic certificates; unchecked tactics fail closed',
    panelKind: 'verdicts',
    listItems: [
      { tag: '✓ BAKED (0)', text: 'Reserved for V3 semantic Core certificates (Spec 15 Slice 1); not awarded to purely structural runs' },
      { tag: '◌ PROOFED (0/2)', text: 'Current best L3 verdict: structurally clean with zero unchecked tactics or adequacy gaps (V3 cert pending)' },
      { tag: '◐ PAR-BAKED (0/2)', text: 'Valid L2 outline passing adequacy checks with open admit or unchecked tactic gaps' },
      { tag: '◔ UNDERBAKED (3)', text: 'Blocked by Adequacy Gates 1-6, unchecked tactics at L3, invalid threat syntax, or missing assumptions' },
      { tag: '⚠ BURNT (4)', text: 'Proof structure holds, but concrete classical or quantum security bits fall below target' },
      { tag: '🔥 BURNT (5)', text: 'Claim-matched re-executed attack witness, falsified reduction, or certificate kernel rejection' },
    ],
  },
  {
    id: 'verify-cert',
    cmd: 'oven verify-cert',
    shortName: 'verify-cert',
    role: 'Sub-Millisecond Certificate Checker',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#10B981',
    Icon: VerifyCertIcon,
    description:
      'Independently check ProofOven proof certificates (ProofCertV1 / ProofCertV2) using the default pure-Rust proofoven-certcheck micro-kernel (39 µs kernel, ~11 ms CLI) with zero Lean 4 runtime required. Opt into --certify-lean for external Lean 4 checking or --certify-both for 1-to-1 differential parity (V3 semantic certificates pending Spec 15 Slice 1).',
    commands: [
      'oven verify-cert cert.json',
      'oven bake psi_ca.oven --level L3 --certify-lean',
      'oven bake psi_ca.oven --level L3 --certify-both',
    ],
    docsRoute: '/guide/05-proofs-and-baking',
    docsLabel: 'Certificate checker',
    panelTitle: 'Kernel latency & dual-backend parity',
    panelSubtitle: 'Default Rust micro-kernel vs external Lean 4 kernel on identical certificate receipts',
    panelKind: 'list',
    listItems: [
      { tag: '39 µs kernel', text: 'Default pure-Rust proofoven-certcheck validates 152 rewrite rules, bindings, and exact rational loss bounds with #![forbid(unsafe_code)]' },
      { tag: '~11 ms CLI', text: 'End-to-end oven verify-cert execution with zero toolchain installation or .olean warmup' },
      { tag: '--certify-lean', text: 'Opt-in Lean 4 kernel checking via @pack/lean for independent external verification' },
      { tag: '--certify-both', text: 'Cross-checks Rust and Lean 4 kernels in lockstep and asserts 1-to-1 verdict parity' },
    ],
  },
  {
    id: 'attack',
    cmd: 'oven attack',
    shortName: 'attack',
    role: 'Automated Cryptanalysis & Symbolic MSR',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#EA580C',
    Icon: AttackIcon,
    description:
      'Run built-in cryptanalysis pillars, the Tier-0 clean-room Rust Horn-Clause + Stateful Multiset Rewriting (MSR) symbolic engine, or Mode B concrete target audits (keys, moduli, signatures, traces, S-boxes). Dynamic attack witnesses are independently re-executed to prevent false positives, while static/plugin findings are labeled as static diagnostics with their exact search horizon.',
    commands: [
      'oven attack --pillar sym --sym-mode all',
      'oven attack protocol.oven --pillar proto',
      'oven attack rfid.oven --pillar equiv',
      'oven attack weak_rsa.json --format json',
      'oven attack withdraw.oven --pillar zk',
    ],
    docsRoute: '/guide/06-cryptanalysis-and-bench',
    docsLabel: 'Cryptanalysis',
    panelTitle: 'Attack pillars, Tier-0 Horn/MSR & Mode B targets',
    panelSubtitle: 'Reports the exact search horizon when no attack is found; never claims "Secure".',
    panelKind: 'list',
    listItems: [
      { tag: '--pillar proto', text: 'Tier-0 Horn-Clause + Stateful MSR symbolic engine (unbounded-session secrecy, injective agreement & replay)' },
      { tag: '--pillar equiv', text: 'Unbounded symbolic observational/trace equivalence (diff bi-processes, POR & witness re-execution)' },
      { tag: '--pillar nt', text: 'CRT/Hastad, Coppersmith, Wiener, Pollard-rho, LLL/BKZ HNP & small LWE (plus scriptable std.lattice.Lattice builders)' },
      { tag: 'target.json', text: 'Mode B RSA/CRT (incl. multi-prime), Boneh-Durfee/CFRAC/SQUFOF/Pollard/ECM/Coppersmith, Bellcore, common-modulus RSA, product-tree batch-GCD, PEM/DER/X.509/OpenSSH keys, DLP, BKZ ECDSA HNP, LWE, S-box audits & --select-key' },
      { tag: '--pillar sym', text: 'HiGHS MILP & CaDiCaL SAT differential/linear trails plus --sym-mode impossible|boomerang|rot-xor|division|all' },
      { tag: '--pillar bv', text: 'Pure-Rust CDCL SAT solver with LRAT proofs and bit-vector bit-blasting' },
      { tag: '--pillar zk', text: 'AC4 linear-first sparse F_p solver, under-constrained witnesses, missing range checks & Frozen Heart' },
      { tag: '--pillar ros', text: 'Concurrent 3-move linear Schnorr & blind-signature ROS attack detector' },
    ],
  },
  {
    id: 'cook',
    cmd: 'oven cook',
    shortName: 'cook',
    role: 'Single-Source Certified Exporter',
    group: 'Core',
    status: 'AVAILABLE',
    accent: '#CA8A04',
    Icon: CookIcon,
    description:
      'Export Overleaf-ready LaTeX, standalone native executables, Lean 4 proof modules, or safe #![forbid(unsafe_code)] Rust. Supports Tier-0 Lean 4 translation-validation certificates (--to rust --certify) and optional Tier-2 Charon/Aeneas auditing (--verify-aeneas).',
    commands: [
      'oven cook psi_ca.oven --to latex --out tex/',
      'oven cook psi_ca.oven --to bin --out ./psi-ca',
      'oven cook cipher.oven --to rust --certify',
      'oven cook cipher.oven --to rust --verify-aeneas',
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
      { tag: '--to rust --certify', text: 'Safe no_std Rust + Lean 4 .cert.lean translation-validation proof & dudect/disasm CT audit' },
      { tag: '--verify-aeneas', text: 'Tier-2 external Rust-to-Lean functional audit via @pack/verify-rust (Charon + Aeneas)' },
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
      'Infer static Big-O / Theta bounds across time, depth, communication bits, rounds, oracle queries, space, and qubits, then cross-check them against empirical parameter sweeps.',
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
    panelSubtitle: 'Built-in pure-Rust estimators with no SageMath or external scripts required.',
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
    panelTitle: 'Measured runtime & memory: Stdlib Crypto Batch',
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
    id: 'trace',
    cmd: 'oven trace',
    shortName: 'trace',
    role: 'Time-Travel Debugger',
    group: 'Analysis',
    status: 'AVAILABLE',
    accent: '#B45309',
    Icon: TraceIcon,
    description:
      'Step forward and backward through saved .oventrace.jsonl transcripts with side-by-side PartyView panes, conditional breakpoints, opt-in primitive round inspection, and DAP editor integration.',
    commands: [
      'oven trace psi_ca.oven --tui --break-on nonce_reuse',
      'oven trace cipher.oven --into-primitives',
      'oven trace run.oventrace.jsonl --dap-stdio',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Trace reference',
    panelTitle: 'Time-travel protocol & primitive debugging',
    panelSubtitle: 'Inspect messages, coin flips, oracle queries, and inner cipher rounds without re-running',
    panelKind: 'list',
    listItems: [
      { tag: '--break-on', text: 'Halt on abort, oracle:<H>, nonce_reuse, or round:<r>' },
      { tag: '--dap-stdio', text: 'Connect VS Code / Neovim breakpoints & reverse stepping' },
      { tag: '--into-primitives', text: 'Step inside SHA-256 rounds, AES-128 SubBytes/MixColumns, ChaCha20 & NTT butterflies' },
      { tag: 'round inspector', text: 'Opt-in per-round compression and state diff inspector with zero fast-path overhead' },
    ],
  },
  {
    id: 'studio',
    cmd: 'oven studio',
    shortName: 'studio',
    role: 'Visual Desktop Workbench (Tauri 2)',
    group: 'Ecosystem',
    status: 'AVAILABLE',
    accent: '#4F46E5',
    Icon: StudioIcon,
    description:
      'Launch the standalone Tauri 2 desktop workbench wired to the local oven CLI. Includes a live Protocol Flow Diagram, 2-way CST-synced ProtocolNodeComposer, clickable AES 4×4 Active S-Box Heatmap, and a 41-primitive searchable stdlib picker.',
    commands: [
      'oven studio protocol.oven',
      'oven studio --check',
      'oven kernel notebook.oven.md --install-jupyter',
    ],
    docsRoute: '/cli/editors-and-lsp',
    docsLabel: 'Studio & LSP',
    panelTitle: 'Interactive cryptographic workbench',
    panelSubtitle: 'Visual diagrams stay losslessly synchronized with ASCII .oven source on disk',
    panelKind: 'list',
    listItems: [
      { tag: 'Protocol Flow', text: 'Interactive Sequence Diagram & Component Dataflow canvas with click-to-jump & SVG export' },
      { tag: '2-Way Composer', text: 'CST-synced visual builder for parties, rounds, and arrows preserving comments & indentation' },
      { tag: 'S-Box Heatmap', text: 'Clickable 4×4 AES state matrix showing SubBytes, DDT weight bits, LAT bias & wide-trail bounds' },
      { tag: 'Jupyter Kernel', text: 'Run literate .oven.md notebooks or connect Jupyter via oven kernel --stdio' },
    ],
  },
  {
    id: 'verify-artifact',
    cmd: 'oven verify-artifact',
    shortName: 'verify-artifact',
    role: 'Conference Badges & 24/24 Exotic Scorecard',
    group: 'Ecosystem',
    status: 'AVAILABLE',
    accent: '#D97706',
    Icon: ArtifactIcon,
    description:
      'Audit a paper artifact directory end-to-end (checks, Adequacy Gates, tests, falsifiers, mutation kill-rate, and Lean 4 axioms) to mint BLAKE3-stamped ArtifactBadgeV1 SVG conference badges and score the 24/24 Exotic Completeness Matrix (EX-01..EX-24).',
    commands: [
      'oven verify-artifact paper_artifact/ --strict --out-badge badge.svg',
      'oven exotic-scorecard --format rich',
      'oven audit-axioms --strict',
    ],
    docsRoute: '/cli/commands',
    docsLabel: 'Artifact verifier',
    panelTitle: 'Reproducible conference evaluation & scorecard',
    panelSubtitle: 'Cryptographically bound receipts for IACR, IEEE S&P, CCS, and USENIX Security artifacts',
    panelKind: 'list',
    listItems: [
      { tag: 'Gold / Certified', text: 'Reserved for V3 semantic certificates (Spec 15 Slice 1) with zero errors, zero witnesses, zero admits, and clean axioms' },
      { tag: 'Silver / Functional', text: 'Structurally clean L3 PROOFED runs, or runnable L1/L2 specifications with open admit/tactic gaps' },
      { tag: 'SVG Badge', text: 'Editorial conference verification badge stamped with short BLAKE3 provenance digest' },
      { tag: '24/24 Exotic Matrix', text: 'oven exotic-scorecard evaluates EX-01..EX-24 (VDF, TLP, QKD, iO, IPFE, ABE, FROST, PathORAM, zkML) on a 0–20 rubric' },
    ],
  },
  {
    id: 'pantry',
    cmd: 'oven pantry',
    shortName: 'pantry',
    role: 'Packages & Isolated Solver Packs',
    group: 'Ecosystem',
    status: 'AVAILABLE',
    accent: '#059669',
    Icon: PantryIcon,
    description:
      'Manage ProofOven.kitchen manifests, reproducible proofoven.lock lockfiles, offline mirrors, and optional subprocess-isolated Tier-2 solver packs for Lean 4, SMT, Rust-to-Lean auditing, and algebraic backends.',
    commands: [
      'oven pantry install @pack/lean',
      'oven pantry install @pack/smt --mirror ./mirror',
      'oven doctor',
    ],
    docsRoute: '/cli/pantry-and-kitchen',
    docsLabel: 'Pantry & Kitchen',
    panelTitle: 'Permissive core & optional IPC solver packs',
    panelSubtitle: 'Heavy or copyleft external toolchains remain opt-in and isolated in separate processes',
    panelKind: 'list',
    listItems: [
      { tag: '@pack/lean', text: 'Prebuilt Lean 4 toolchain & cached ProofOven .olean proof libraries' },
      { tag: '@pack/smt', text: 'External Z3 / cvc5 finite-field (QF_FF) SMT solver subprocess IPC' },
      { tag: '@pack/verify-rust', text: 'Charon + Aeneas Rust-to-Lean functional verification bridge' },
      { tag: '--mirror / vendor', text: 'Offline/air-gapped mirrors, lockfile auditing, and local vendoring for reproducible CI' },
    ],
  },
]

const GROUPS: Array<ToolSpec['group']> = ['Core', 'Analysis', 'Ecosystem']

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
              Spec, simulate, attack, and prove from one file.
            </h2>
          </div>
          <p className="m-0 max-w-md text-sm leading-relaxed text-[var(--po-text-2)]">
            Every CLI command reads the same{' '}
            <code className="rounded bg-[var(--po-code-inline-bg)] px-1.5 py-0.5 text-[0.88em] text-[var(--po-code-inline-text)]">
              .oven
            </code>{' '}
            source, with no glue scripts between the simulator, solver, prover,
            and LaTeX output.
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
                style={{ '--tool-accent': tool.accent } as CSSProperties}
                className="scroll-mt-24 overflow-hidden rounded-2xl border border-[var(--po-border)] bg-[var(--po-bg-soft)]/70 transition-colors hover:border-[var(--po-border)]"
              >
                {/* Tinted top header bar with ProofOven icon */}
                <div
                  className="flex flex-wrap items-center justify-between gap-4 border-b border-[var(--po-border-subtle)] px-5 py-4 sm:px-6"
                  style={{
                    background: `linear-gradient(90deg, color-mix(in srgb, ${tool.accent} 10%, transparent) 0%, transparent 65%)`,
                  }}
                >
                  <div className="flex items-center gap-4">
                    <Icon className="h-14 w-14 shrink-0 sm:h-16 sm:w-16" />
                    <div>
                      <h3 className="m-0 font-mono text-xl font-extrabold tracking-tight text-[var(--po-text-1)] sm:text-2xl">
                        {tool.cmd}
                      </h3>
                      <div className="mt-0.5 text-xs font-medium text-[var(--po-text-2)]">
                        {tool.role}
                      </div>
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
                          <span className="po-tool-accent-text mr-2 font-bold select-none">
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
                                  className={`shrink-0 font-mono text-[11px] font-bold whitespace-nowrap ${
                                    tool.panelKind === 'verdicts'
                                      ? 'text-[var(--po-text-1)]'
                                      : 'po-tool-accent-text'
                                  }`}
                                >
                                  {item.tag}
                                </span>
                                <span className="flex-1 text-xs leading-snug text-[var(--po-text-2)]">
                                  {item.text}
                                </span>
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
