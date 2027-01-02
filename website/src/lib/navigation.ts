import type { TrackId } from './docs-types'

export interface NavItem {
  title: string
  shortTitle?: string
  route: string
  badge?: string
}

export interface SidebarGroup {
  title: string
  track: TrackId
  items: NavItem[]
}

export const TOP_NAV: Array<{ label: string; route: string; track: TrackId | 'playground' }> = [
  { label: 'Guide', route: '/guide/01-syntax-and-basics', track: 'guide' },
  { label: 'Stdlib', route: '/stdlib', track: 'stdlib' },
  { label: 'CLI', route: '/cli/commands', track: 'cli' },
  { label: 'Reference', route: '/reference/architecture', track: 'reference' },
  { label: 'Playground', route: '/playground', track: 'playground' },
]

export const SIDEBAR_GROUPS: SidebarGroup[] = [
  {
    title: 'Getting Started',
    track: 'quickstart',
    items: [
      { title: 'Install & Quickstart', route: '/quickstart' },
    ],
  },
  {
    title: 'Language & Proofs',
    track: 'guide',
    items: [
      { title: '01. Syntax & Basics', route: '/guide/01-syntax-and-basics' },
      { title: '02. Functions & Pipelines', route: '/guide/02-functions-and-pipelines' },
      { title: '03. Protocols & Scenarios', route: '/guide/03-protocols-and-scenarios' },
      { title: '04. Zero-Knowledge Proofs', route: '/guide/04-zkp-and-contracts' },
      { title: '05. Security Proofs & Baking', route: '/guide/05-proofs-and-baking' },
      { title: '06. Cryptanalysis & Bench', route: '/guide/06-cryptanalysis-and-bench' },
    ],
  },
  {
    title: 'Standard Library',
    track: 'stdlib',
    items: [
      { title: 'Master Security Matrix', route: '/stdlib', badge: 'Matrix' },
      { title: 'Math & Algebra', route: '/stdlib/math-and-algebra' },
      { title: 'Lattices & Reduction', route: '/stdlib/lattices' },
      { title: 'Bytes & Codecs', route: '/stdlib/bytes-and-codecs' },
      { title: 'Distributions & RNG', route: '/stdlib/distributions-and-rng' },
      { title: 'Hashing & MACs', route: '/stdlib/hashing-and-macs' },
      { title: 'Symmetric Encryption', route: '/stdlib/symmetric-encryption' },
      { title: 'Public-Key & Elliptic Curves', route: '/stdlib/public-key-and-ec' },
      { title: 'Post-Quantum Crypto', route: '/stdlib/post-quantum', badge: 'PQC' },
      { title: 'MPC, 2PC & Garbling', route: '/stdlib/mpc-2pc-and-garbling' },
      { title: 'ZKP & Commitments', route: '/stdlib/zkp-and-commitments' },
      { title: 'Advanced Enc & Obfuscation', route: '/stdlib/advanced-encryption-and-obfuscation' },
      { title: 'Classical & Legacy Schemes', route: '/stdlib/classical-and-legacy', badge: 'Warn' },
      { title: 'Hardness Assumptions', route: '/stdlib/assumptions' },
    ],
  },
  {
    title: 'CLI & Tooling',
    track: 'cli',
    items: [
      { title: 'CLI Commands Reference', route: '/cli/commands' },
      { title: 'Pantry & Kitchen Manifests', route: '/cli/pantry-and-kitchen' },
      { title: 'Editors, Highlighting & LSP', route: '/cli/editors-and-lsp' },
    ],
  },
  {
    title: 'Reference',
    track: 'reference',
    items: [
      { title: 'Architecture Overview', route: '/reference/architecture' },
      { title: 'Scope & Guarantees', route: '/reference/scope-and-guarantees' },
      { title: 'Verdicts & Output Format', route: '/reference/verdicts-and-output' },
      { title: 'Engines & Trust Levels', route: '/reference/engines-and-trust' },
      { title: 'Diagnostics Reference', route: '/reference/diagnostics', badge: 'Table' },
      { title: 'Alternatives & Landscape', route: '/reference/alternatives' },
      { title: 'Case Study: PSI-CA Audit', route: '/reference/case-study-psi-ca' },
      { title: 'Acknowledgments', route: '/reference/acknowledgments' },
    ],
  },
]

export const FLAT_NAV_ORDER: NavItem[] = SIDEBAR_GROUPS.flatMap((g) => g.items)

export function getPrevNext(route: string): { prev?: NavItem; next?: NavItem } {
  const normalized = route.endsWith('/') && route !== '/' ? route.slice(0, -1) : route
  const idx = FLAT_NAV_ORDER.findIndex((item) => item.route === normalized)
  if (idx === -1) return {}
  return {
    prev: idx > 0 ? FLAT_NAV_ORDER[idx - 1] : undefined,
    next: idx < FLAT_NAV_ORDER.length - 1 ? FLAT_NAV_ORDER[idx + 1] : undefined,
  }
}

export function getTrackLabel(track: TrackId): string {
  switch (track) {
    case 'quickstart':
      return 'Getting Started'
    case 'guide':
      return 'Guide'
    case 'stdlib':
      return 'Standard Library'
    case 'cli':
      return 'CLI & Tooling'
    case 'reference':
      return 'Reference'
  }
}

export const GITHUB_REPO_URL = 'https://github.com/Greenstan/ProofOven'
export const GITHUB_EDIT_BASE = 'https://github.com/Greenstan/ProofOven/edit/main/docs'
