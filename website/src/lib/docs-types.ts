export type TrackId = 'guide' | 'stdlib' | 'cli' | 'reference' | 'quickstart'

export type SecurityStatusKind =
  | 'SECURE'
  | 'STANDARDIZED PQC'
  | 'LEGACY'
  | 'BROKEN'
  | 'TOY'
  | 'THEORETICAL'

export type QuantumStatusKind = 'safe' | 'hybrid' | 'vulnerable' | 'none'

export interface TocHeading {
  id: string
  text: string
  level: 2 | 3
}

export type ImplLayer = 'oven-l1' | 'rust-l0'

export interface StdlibImplementation {
  id: string
  title: string
  layer: ImplLayer
  layerLabel: string
  lang: 'oven' | 'rust'
  repoPath: string
  startLine: number
  endLine: number
  code: string
  html: string
  certifiedL3?: boolean
  moduleNotes?: string
}

export interface SecurityProfileData {
  status: SecurityStatusKind
  statusRaw: string
  statusNote?: string
  assumptionsHtml: string
  concreteSecurityRaw: string
  concreteSecurityHtml: string
  classicalSummary?: string
  quantumSummary?: string
  quantumStatus: QuantumStatusKind
  standardsHtml: string
  attacksHtml: string
  detectionHtml: string
  replacementHtml: string
  implId?: string
}

export interface FurtherReadingItem {
  label: string
  url: string
  badge: string
}

export type DocBlock =
  | { type: 'html'; html: string }
  | { type: 'code'; lang: string; code: string; html: string }
  | { type: 'security-profile'; data: SecurityProfileData }
  | { type: 'further-reading'; heading: string; level: number; items: FurtherReadingItem[] }

export interface CompiledDoc {
  route: string
  sourcePath: string
  track: TrackId
  slug: string
  title: string
  description: string
  headings: TocHeading[]
  blocks: DocBlock[]
}

export interface SecurityMatrixRow {
  id: string
  primitive: string
  primitiveHtml: string
  importPath: string
  status: SecurityStatusKind
  statusRaw: string
  securityBits: string
  quantumSafe: boolean
  assumptions: string
  standards: string
  guideRoute: string
  guideLabel: string
  implId?: string
  implLayer?: ImplLayer
}

export interface DiagnosticRow {
  id: string
  code: string
  category: string
  kind: 'error' | 'warning' | 'break'
  severityOrPillar: string
  meaning: string
  meaningHtml: string
  fix: string
  fixHtml: string
}

export interface SearchEntry {
  id: string
  route: string
  track: TrackId
  title: string
  heading?: string
  anchor?: string
  snippet: string
  text: string
}

export interface ProofOvenDocsBundle {
  docsByRoute: Record<string, CompiledDoc>
  allRoutes: string[]
  securityMatrix: SecurityMatrixRow[]
  diagnostics: DiagnosticRow[]
  searchEntries: SearchEntry[]
  homeSnippets: Record<string, { lang: string; code: string; html: string }>
  stdlibImplementations: Record<string, StdlibImplementation>
}
