import fs from 'node:fs'
import path from 'node:path'
import type { Plugin } from 'vite'
import { unified } from 'unified'
import remarkParse from 'remark-parse'
import remarkGfm from 'remark-gfm'
import remarkMath from 'remark-math'
import remarkRehype from 'remark-rehype'
import rehypeKatex from 'rehype-katex'
import rehypeStringify from 'rehype-stringify'
import { createHighlighter, type Highlighter, type LanguageRegistration } from 'shiki'
import type {
  CompiledDoc,
  DiagnosticRow,
  DocBlock,
  FurtherReadingItem,
  ProofOvenDocsBundle,
  SearchEntry,
  SecurityMatrixRow,
  SecurityProfileData,
  SecurityStatusKind,
  StdlibImplementation,
  QuantumStatusKind,
  TocHeading,
  TrackId,
} from './docs-types'
import {
  extractAllStdlibImplementations,
  resolveHeadingImplId,
  resolveMatrixImplId,
} from './stdlib-sources.ts'

const VIRTUAL_MODULE_ID = 'virtual:proofoven-docs'
const RESOLVED_VIRTUAL_ID = '\0' + VIRTUAL_MODULE_ID

function slugify(text: string): string {
  return text
    .toLowerCase()
    .replace(/`([^`]+)`/g, '$1')
    .replace(/[^\w\s-]/g, '')
    .trim()
    .replace(/\s+/g, '-')
    .replace(/-+/g, '-')
}

function stripMarkdown(md: string): string {
  return md
    .replace(/```[\s\S]*?```/g, ' ')
    .replace(/`([^`]+)`/g, '$1')
    .replace(/\[([^\]]+)\]\([^)]+\)/g, '$1')
    .replace(/[*_~#>]/g, '')
    .replace(/\|/g, ' ')
    .replace(/\s+/g, ' ')
    .trim()
}

function classifyStatus(raw: string): SecurityStatusKind {
  // Always inspect only the leading status token (before any parenthetical note like "*(...)*")
  // so notes mentioning "STANDARDIZED PQC" or "LEGACY" never override the primary status.
  const primary = raw
    .split(/\*\s*\(/)[0]
    .split(/\(/)[0]
    .replace(/[`*_]/g, '')
    .trim()
    .toUpperCase()

  if (primary.startsWith('STANDARDIZED PQC')) return 'STANDARDIZED PQC'
  if (primary.startsWith('LEGACY')) return 'LEGACY'
  if (primary.startsWith('TOY')) return 'TOY'
  if (primary.startsWith('BROKEN')) return 'BROKEN'
  if (primary.startsWith('THEORETICAL')) return 'THEORETICAL'
  if (primary.startsWith('SECURE')) return 'SECURE'

  // Fallback for unexpected wording
  const fullPrimary = raw.split(/\*\s*\(/)[0].toUpperCase()
  if (fullPrimary.includes('STANDARDIZED PQC')) return 'STANDARDIZED PQC'
  if (fullPrimary.includes('LEGACY')) return 'LEGACY'
  if (fullPrimary.includes('TOY')) return 'TOY'
  if (fullPrimary.includes('BROKEN')) return 'BROKEN'
  if (fullPrimary.includes('THEORETICAL')) return 'THEORETICAL'
  return 'SECURE'
}

function classifySourceBadge(url: string, label: string): string {
  const u = url.toLowerCase()
  const l = label.toLowerCase()
  if (u.includes('csrc.nist.gov') || l.includes('fips') || l.includes('nist')) return 'NIST'
  if (u.includes('datatracker.ietf.org') || l.includes('rfc ')) return 'RFC'
  if (u.includes('eprint.iacr.org')) return 'ePrint'
  if (u.includes('shattered.io') || u.includes('sweet32') || l.includes('frozen heart') || l.includes('zkbugs') || l.includes('attack')) return 'Attack'
  if (u.includes('cryptobook.us') || u.includes('imc.html') || u.includes('shoup.net') || u.includes('securecomputation.org') || l.includes('book') || l.includes('textbook')) return 'Book'
  if (u.includes('github.com') || u.includes('lean-lang.org') || u.includes('cryptol.net') || u.includes('tamarin') || u.includes('docs.rs')) return 'Tool'
  if (u.includes('wikipedia.org')) return 'Wiki'
  return 'Paper'
}

function resolveDocLink(href: string, sourceRelPath: string, basePath: string): string {
  if (/^(https?:|mailto:|#)/.test(href)) return href
  const [rawTarget, hash] = href.split('#')
  const hashSuffix = hash ? `#${hash}` : ''
  if (!rawTarget) return hashSuffix

  const baseDir = path.posix.dirname(sourceRelPath)
  const resolved = path.posix.normalize(path.posix.join(baseDir, rawTarget))
  if (resolved.startsWith('..')) {
    return `https://github.com/Greenstan/ProofOven/blob/main/${resolved.replace(/^(\.\.\/)+/, '')}${hashSuffix}`
  }

  let route = '/'
  if (resolved === 'README.md' || resolved === 'index.md') {
    route = '/quickstart'
  } else if (resolved === 'stdlib/README.md' || resolved === 'stdlib/' || resolved === 'stdlib') {
    route = '/stdlib'
  } else {
    route = '/' + resolved.replace(/\.md$/, '').replace(/\/README$/, '')
  }

  const normalizedBase = basePath === '/' ? '' : basePath.replace(/\/$/, '')
  return `${normalizedBase}${route}${hashSuffix}`
}

function enhanceInlineLinks(html: string, basePath: string): string {
  const normalizedBase = basePath === '/' ? '' : basePath.replace(/\/$/, '')
  // Link standalone diagnostic codes inside <code>...</code> to /reference/diagnostics
  return html.replace(
    /<code>((?:E|W)_[A-Z0-9_]+|BRK-[A-Z0-9]+)<\/code>/g,
    (_m, code: string) =>
      `<a class="po-diag-link" href="${normalizedBase}/reference/diagnostics?q=${encodeURIComponent(code)}"><code>${code}</code></a>`,
  )
}

async function renderMarkdownFragment(
  md: string,
  sourceRelPath: string,
  basePath: string,
  headingSlugs?: Map<string, number>,
  tocOut?: TocHeading[],
): Promise<string> {
  const processor = unified()
    .use(remarkParse)
    .use(remarkGfm)
    .use(remarkMath)
    .use(remarkRehype, { allowDangerousHtml: false })
    .use(rehypeKatex)
    .use(() => (tree: any) => {
      const walk = (node: any) => {
        if (!node || typeof node !== 'object') return
        if (node.type === 'element') {
          if (node.tagName === 'a' && node.properties?.href) {
            const orig = String(node.properties.href)
            if (/^https?:\/\//.test(orig)) {
              node.properties.target = '_blank'
              node.properties.rel = 'noopener noreferrer'
              node.properties.className = [...(node.properties.className || []), 'po-ext-link']
            } else {
              node.properties.href = resolveDocLink(orig, sourceRelPath, basePath)
            }
          }
          if ((node.tagName === 'h2' || node.tagName === 'h3' || node.tagName === 'h4') && headingSlugs) {
            const text = extractHastText(node).trim()
            const baseSlug = slugify(text) || 'section'
            const seen = headingSlugs.get(baseSlug) ?? 0
            headingSlugs.set(baseSlug, seen + 1)
            const id = seen === 0 ? baseSlug : `${baseSlug}-${seen}`
            node.properties = node.properties || {}
            node.properties.id = id
            if (tocOut && (node.tagName === 'h2' || node.tagName === 'h3')) {
              tocOut.push({
                id,
                text,
                level: node.tagName === 'h2' ? 2 : 3,
              })
            }
            node.children = [
              ...(node.children || []),
              {
                type: 'element',
                tagName: 'a',
                properties: {
                  href: `#${id}`,
                  className: ['po-heading-anchor'],
                  'aria-label': `Permalink to ${text}`,
                },
                children: [{ type: 'text', value: '#' }],
              },
            ]
          }
          if (node.tagName === 'table') {
            // Wrap tables in a scrollable container via parent handling below
            node.properties = node.properties || {}
            node.properties.className = [...(node.properties.className || []), 'po-md-table']
          }
        }
        if (Array.isArray(node.children)) {
          for (let i = 0; i < node.children.length; i++) {
            const child = node.children[i]
            walk(child)
            if (child?.type === 'element' && child.tagName === 'table') {
              node.children[i] = {
                type: 'element',
                tagName: 'div',
                properties: { className: ['po-table-wrap'] },
                children: [child],
              }
            }
          }
        }
      }
      walk(tree)
    })
    .use(rehypeStringify)

  const out = String(await processor.process(md))
  return out
}

function extractHastText(node: any): string {
  if (!node) return ''
  if (node.type === 'text') return String(node.value || '')
  if (Array.isArray(node.children)) {
    return node.children.map(extractHastText).join('')
  }
  return ''
}

function splitMarkdownInlineTableRow(line: string): string[] {
  let trimmed = line.trim()
  if (trimmed.startsWith('|')) trimmed = trimmed.slice(1)
  if (trimmed.endsWith('|')) trimmed = trimmed.slice(0, -1)
  const cells: string[] = []
  let current = ''
  for (let i = 0; i < trimmed.length; i++) {
    if (trimmed[i] === '\\' && trimmed[i + 1] === '|') {
      current += '|'
      i++
    } else if (trimmed[i] === '|') {
      cells.push(current.trim())
      current = ''
    } else {
      current += trimmed[i]
    }
  }
  cells.push(current.trim())
  return cells
}

function isTableSeparator(line: string): boolean {
  const t = line.trim()
  return /^\|?\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)+\|?$/.test(t)
}

function parseClassicalQuantum(
  raw: string,
  status: SecurityStatusKind,
): {
  classicalSummary?: string
  quantumSummary?: string
  quantumStatus: QuantumStatusKind
} {
  const clean = stripMarkdown(raw)

  const mentionsQBroken =
    /0\s*b\s*(quantum|q)\b/i.test(clean) ||
    /quantum-broken/i.test(clean) ||
    /broken.*shor/i.test(clean)

  const mentionsPqOption =
    /\b(128|192|256)\s*b\+?\s*(pq|quantum)\b/i.test(clean) ||
    /\b(mlwe|lwe|lattice tt|fri|nnl01)\b/i.test(clean)

  const pqIsOpenResearch = /pq\s+io\s+remains\s+(open|an\s+active\s+research)/i.test(clean)

  let quantumStatus: QuantumStatusKind = 'none'
  if (status === 'BROKEN' || status === 'TOY' || status === 'LEGACY') {
    // Already broken/deprecated classically — no need for a redundant quantum pill
    quantumStatus = 'none'
  } else if (status === 'STANDARDIZED PQC') {
    quantumStatus = 'safe'
  } else if (pqIsOpenResearch) {
    // e.g. iO: JLS21 is quantum-broken, while PQ iO is still open research (not a ready option)
    quantumStatus = 'none'
  } else if (mentionsQBroken && mentionsPqOption) {
    // Instantiation-dependent (e.g., DH-OT vs MLWE-OT, pairing ABE vs LWE-ABE, SNARK vs FRI)
    quantumStatus = 'hybrid'
  } else if (mentionsQBroken) {
    quantumStatus = 'vulnerable'
  }

  // Try splitting on middle dot "·" or "/" when both classical & quantum appear
  const parts = clean.split(/\s*·\s*/)
  if (parts.length >= 2) {
    const cl = parts.find((p) => /classical|cl\b|infinite|collision|key/i.test(p)) || parts[0]
    const q = parts.find((p) => /quantum|\bq\b|grover|shor/i.test(p)) || parts[1]
    return {
      classicalSummary: cl.length > 52 ? cl.slice(0, 49) + '…' : cl,
      quantumSummary: q.length > 52 ? q.slice(0, 49) + '…' : q,
      quantumStatus,
    }
  }

  return {
    classicalSummary: clean.length > 58 ? clean.slice(0, 55) + '…' : clean,
    quantumSummary: quantumStatus === 'vulnerable' ? '0 b quantum' : undefined,
    quantumStatus,
  }
}

async function compileMarkdownToBlocks(
  rawMd: string,
  sourceRelPath: string,
  basePath: string,
  highlighter: Highlighter,
  stdlibImplementations: Record<string, StdlibImplementation>,
): Promise<{
  title: string
  description: string
  headings: TocHeading[]
  blocks: DocBlock[]
  searchEntries: SearchEntry[]
  route: string
  track: TrackId
  slug: string
}> {
  const lines = rawMd.replace(/\r\n/g, '\n').split('\n')

  // Extract H1 title & first paragraph description
  let title = path.basename(sourceRelPath, '.md')
  let description = ''
  let startIdx = 0
  for (let i = 0; i < lines.length; i++) {
    const m = lines[i].match(/^#\s+(.+)$/)
    if (m) {
      title = stripMarkdown(m[1])
      startIdx = i + 1
      break
    }
  }
  for (let i = startIdx; i < lines.length; i++) {
    const t = lines[i].trim()
    if (!t || t.startsWith('#') || t.startsWith('|') || t.startsWith('---') || t.startsWith('```')) {
      if (description) break
      continue
    }
    description = stripMarkdown(t)
    break
  }

  const normalizedRel = sourceRelPath.replace(/\\/g, '/')
  let route = '/'
  let track: TrackId = 'guide'
  let slug = ''
  if (normalizedRel === 'README.md') {
    route = '/quickstart'
    track = 'quickstart'
    slug = 'quickstart'
  } else if (normalizedRel === 'stdlib/README.md') {
    route = '/stdlib'
    track = 'stdlib'
    slug = 'index'
  } else {
    const [dir, file] = normalizedRel.split('/')
    track = (['guide', 'stdlib', 'cli', 'reference'].includes(dir) ? dir : 'guide') as TrackId
    slug = file.replace(/\.md$/, '')
    route = `/${track}/${slug}`
  }

  const blocks: DocBlock[] = []
  const headings: TocHeading[] = []
  const headingSlugs = new Map<string, number>()

  let mdBuffer: string[] = []
  const flushBuffer = async () => {
    const joined = mdBuffer.join('\n').trim()
    mdBuffer = []
    if (!joined) return
    const html = await renderMarkdownFragment(joined, normalizedRel, basePath, headingSlugs, headings)
    if (html.trim()) {
      blocks.push({ type: 'html', html })
    }
  }

  let i = startIdx
  let lastHeadingText = ''
  while (i < lines.length) {
    const line = lines[i]
    const headingLineMatch = line.match(/^#{2,3}\s+(.+)$/)
    if (headingLineMatch) {
      lastHeadingText = headingLineMatch[1].replace(/[`*]/g, '').trim()
    }

    // 1. Fenced code blocks -> Shiki at build time.
    // The first info-string word is the language; trailing §K.3-2 tags
    // (`fragment`, `planned`, `expect-error=...`) are corpus-harness metadata only.
    const fenceMatch = line.match(/^```([a-zA-Z0-9_-]*)(?:[ \t]+[^`]*)?$/)
    if (fenceMatch) {
      await flushBuffer()
      const rawLang = (fenceMatch[1] || 'text').toLowerCase()
      const codeLines: string[] = []
      i++
      while (i < lines.length && !lines[i].startsWith('```')) {
        codeLines.push(lines[i])
        i++
      }
      i++ // skip closing ```
      const code = codeLines.join('\n')
      const shikiLang = mapShikiLang(rawLang, highlighter)
      const html = highlighter.codeToHtml(code, {
        lang: shikiLang,
        themes: {
          light: 'github-light',
          dark: 'github-dark-default',
        },
        defaultColor: false,
      })
      blocks.push({
        type: 'code',
        lang: rawLang || 'text',
        code,
        html,
      })
      continue
    }

    // 2. Standardized Security & Industry Profile Card table (7 or 8 rows)
    if (
      line.trim().startsWith('|') &&
      i + 2 < lines.length &&
      isTableSeparator(lines[i + 1]) &&
      /Attribute/i.test(line) &&
      (/Security Status/i.test(lines[i + 2]) ||
        (i + 3 < lines.length && /Security Status/i.test(lines[i + 3])))
    ) {
      await flushBuffer()
      const tableLines: string[] = []
      while (i < lines.length && lines[i].trim().startsWith('|')) {
        tableLines.push(lines[i])
        i++
      }
      const rows = new Map<string, string>()
      for (let r = 2; r < tableLines.length; r++) {
        const cols = splitMarkdownInlineTableRow(tableLines[r])
        if (cols.length >= 2) {
          const key = stripMarkdown(cols[0]).toLowerCase()
          rows.set(key, cols[1])
        }
      }

      const statusCell = rows.get('security status') || 'SECURE'
      const statusKind = classifyStatus(statusCell)
      const noteMatch = statusCell.match(/\*\((.+)\)\*/)
      const statusNote = noteMatch ? stripMarkdown(noteMatch[1]) : undefined
      const concreteRaw = rows.get('concrete security') || ''
      const { classicalSummary, quantumSummary, quantumStatus } = parseClassicalQuantum(
        concreteRaw,
        statusKind,
      )

      const renderCell = async (mdText: string, linkDiags = false) => {
        const rendered = await renderMarkdownFragment(mdText, normalizedRel, basePath)
        const unwrapped = rendered.replace(/^<p>([\s\S]*)<\/p>\s*$/, '$1')
        return linkDiags ? enhanceInlineLinks(unwrapped, basePath) : unwrapped
      }

      const candidateImplId = resolveHeadingImplId(lastHeadingText, normalizedRel)
      const implId =
        candidateImplId && Object.prototype.hasOwnProperty.call(stdlibImplementations, candidateImplId)
          ? candidateImplId
          : undefined

      const cardData: SecurityProfileData = {
        status: statusKind,
        statusRaw: stripMarkdown(statusCell),
        statusNote,
        assumptionsHtml: await renderCell(rows.get('required assumptions') || 'None'),
        concreteSecurityRaw: stripMarkdown(concreteRaw),
        concreteSecurityHtml: await renderCell(concreteRaw),
        classicalSummary,
        quantumSummary,
        quantumStatus,
        standardsHtml: await renderCell(rows.get('standards & industry use') || 'N/A'),
        attacksHtml: await renderCell(rows.get('known attacks & pitfalls') || 'N/A', true),
        detectionHtml: await renderCell(rows.get('proofoven detection') || 'N/A', true),
        replacementHtml: await renderCell(rows.get('recommended replacement') || 'N/A'),
        implId,
      }
      blocks.push({ type: 'security-profile', data: cardData })
      continue
    }

    // 3. Further Reading blocks (#### Further Reading or ## Further Reading...)
    const frMatch = line.match(/^(#{2,4})\s+(Further Reading.*)$/i)
    if (frMatch) {
      await flushBuffer()
      const level = frMatch[1].length
      const heading = frMatch[2].trim()
      i++
      const items: FurtherReadingItem[] = []
      while (i < lines.length) {
        const cur = lines[i]
        if (!cur.trim()) {
          i++
          continue
        }
        if (/^#{1,4}\s+/.test(cur) || /^---/.test(cur) || /^Next:/.test(cur) || /^See also/.test(cur)) {
          break
        }
        if (cur.trim().startsWith('- ')) {
          const linkMatches = [...cur.matchAll(/\[([^\]]+)\]\((https?:\/\/[^)]+)\)/g)]
          for (const lm of linkMatches) {
            const label = stripMarkdown(lm[1])
            const url = lm[2]
            items.push({
              label,
              url,
              badge: classifySourceBadge(url, label),
            })
          }
          i++
        } else {
          break
        }
      }
      if (items.length > 0) {
        if (level === 2) {
          const baseSlug = slugify(heading)
          const seen = headingSlugs.get(baseSlug) ?? 0
          headingSlugs.set(baseSlug, seen + 1)
          const id = seen === 0 ? baseSlug : `${baseSlug}-${seen}`
          headings.push({ id, text: heading, level: 2 })
        }
        blocks.push({ type: 'further-reading', heading, level, items })
      }
      continue
    }

    mdBuffer.push(line)
    i++
  }

  await flushBuffer()

  // Build search entries (page-level + per-H2 section)
  const searchEntries: SearchEntry[] = []
  const fullText = stripMarkdown(rawMd)
  searchEntries.push({
    id: `${route}#top`,
    route,
    track,
    title,
    snippet: description || fullText.slice(0, 180),
    text: `${title} ${description} ${fullText.slice(0, 600)}`,
  })

  // Also index each H2 section so searching for "MLKEM", "Frozen Heart", "BRK-19", "ElGamal", etc. jumps straight there!
  const h2Parts = rawMd.split(/\n(?=##\s+)/)
  for (let p = 1; p < h2Parts.length; p++) {
    const part = h2Parts[p]
    const firstLine = part.split('\n')[0] || ''
    const hm = firstLine.match(/^##\s+(.+)$/)
    if (!hm) continue
    const hText = stripMarkdown(hm[1])
    if (/^further reading/i.test(hText)) continue
    const matchHeading = headings.find((h) => h.level === 2 && h.text === hText)
    const anchor = matchHeading?.id || slugify(hText)
    const plain = stripMarkdown(part.slice(firstLine.length))
    searchEntries.push({
      id: `${route}#${anchor}`,
      route,
      track,
      title,
      heading: hText,
      anchor,
      snippet: plain.slice(0, 170),
      text: `${hText} ${plain.slice(0, 900)}`,
    })
  }

  return {
    title,
    description,
    headings,
    blocks,
    searchEntries,
    route,
    track,
    slug,
  }
}

function mapShikiLang(raw: string, highlighter: Highlighter): string {
  const loaded = new Set(highlighter.getLoadedLanguages())
  if (raw === 'proofoven' || raw === 'oven') return 'oven'
  if (raw === 'kitchen' || raw === 'toml') return raw === 'kitchen' ? 'kitchen' : 'toml'
  if (raw === 'sh' || raw === 'shell' || raw === 'zsh') return 'bash'
  if (raw === 'rs') return 'rust'
  if (raw === 'ts') return 'typescript'
  if (raw === 'js') return 'javascript'
  if (raw === 'tex') return 'latex'
  if (loaded.has(raw)) return raw
  return 'text'
}

async function parseSecurityMatrix(
  rawMd: string,
  basePath: string,
  stdlibImplementations: Record<string, StdlibImplementation>,
): Promise<SecurityMatrixRow[]> {
  const lines = rawMd.replace(/\r\n/g, '\n').split('\n')
  const rows: SecurityMatrixRow[] = []
  let inTable = false
  let idx = 0

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trim()
    if (!inTable && line.startsWith('| Primitive / Module')) {
      inTable = true
      i++ // skip separator
      continue
    }
    if (inTable) {
      if (!line.startsWith('|')) break
      const cols = splitMarkdownInlineTableRow(line)
      if (cols.length < 7) continue

      const [primCol, impCol, statusCol, bitsCol, assumpCol, stdCol, guideCol] = cols
      const guideMatch = guideCol.match(/\[([^\]]+)\]\(([^)]+)\)/)
      const guideFile = guideMatch ? guideMatch[2] : ''
      const guideRoute = '/stdlib/' + guideFile.replace(/\.md$/, '')
      const guideLabel = guideMatch ? guideMatch[1].replace(/\.md$/, '') : guideFile

      const status = classifyStatus(statusCol)
      const bitsClean = stripMarkdown(bitsCol)
      const statusClean = stripMarkdown(statusCol)
      const quantumBroken =
        /0\s*b\s*Q/i.test(bitsClean) ||
        /0\s*b\s*[—-]\s*broken/i.test(bitsClean) ||
        /Q-broken/i.test(statusClean) ||
        status === 'BROKEN' ||
        status === 'TOY' ||
        status === 'LEGACY'

      const primitiveHtml = (
        await renderMarkdownFragment(primCol, 'stdlib/README.md', basePath)
      ).replace(/^<p>([\s\S]*)<\/p>\s*$/, '$1')

      const primitiveClean = stripMarkdown(primCol)
      const importClean = stripMarkdown(impCol)
      const candidateImplId = resolveMatrixImplId(
        primCol.replace(/[`*]/g, '').trim(),
        impCol.replace(/[`*]/g, '').trim(),
      )
      const resolvedImpl = candidateImplId ? stdlibImplementations[candidateImplId] : undefined

      rows.push({
        id: `sec-${idx++}`,
        primitive: primitiveClean,
        primitiveHtml,
        importPath: importClean,
        status,
        statusRaw: statusClean,
        securityBits: bitsClean,
        quantumSafe: !quantumBroken,
        assumptions: stripMarkdown(assumpCol),
        standards: stripMarkdown(stdCol),
        guideRoute,
        guideLabel,
        implId: resolvedImpl?.id,
        implLayer: resolvedImpl?.layer,
      })
    }
  }
  return rows
}

async function parseDiagnostics(
  rawMd: string,
  basePath: string,
): Promise<DiagnosticRow[]> {
  const lines = rawMd.replace(/\r\n/g, '\n').split('\n')
  const rows: DiagnosticRow[] = []
  let currentCategory = 'General'
  let idx = 0

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trim()
    const h2 = line.match(/^##\s+\d+\.\s+(.+)$/)
    if (h2) {
      currentCategory = stripMarkdown(h2[1])
      continue
    }
    if (line.startsWith('|') && i + 1 < lines.length && isTableSeparator(lines[i + 1])) {
      i += 2
      while (i < lines.length && lines[i].trim().startsWith('|')) {
        const cols = splitMarkdownInlineTableRow(lines[i])
        if (cols.length >= 4) {
          const code = stripMarkdown(cols[0])
          const sev = stripMarkdown(cols[1])
          const meaningHtml = (
            await renderMarkdownFragment(cols[2], 'reference/diagnostics.md', basePath)
          ).replace(/^<p>([\s\S]*)<\/p>\s*$/, '$1')
          const fixHtml = (
            await renderMarkdownFragment(cols[3], 'reference/diagnostics.md', basePath)
          ).replace(/^<p>([\s\S]*)<\/p>\s*$/, '$1')

          const kind: DiagnosticRow['kind'] = code.startsWith('W_')
            ? 'warning'
            : code.startsWith('BRK-')
              ? 'break'
              : 'error'

          rows.push({
            id: `diag-${idx++}`,
            code,
            category: currentCategory,
            kind,
            severityOrPillar: sev,
            meaning: stripMarkdown(cols[2]),
            meaningHtml,
            fix: stripMarkdown(cols[3]),
            fixHtml,
          })
        }
        i++
      }
      i--
    }
  }
  return rows
}

function collectMarkdownFiles(dir: string, rootDir: string): string[] {
  const results: string[] = []
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name.startsWith('.')) continue
    const full = path.join(dir, entry.name)
    if (entry.isDirectory()) {
      results.push(...collectMarkdownFiles(full, rootDir))
    } else if (entry.name.endsWith('.md')) {
      results.push(path.relative(rootDir, full).replace(/\\/g, '/'))
    }
  }
  return results.sort()
}

const HOME_SNIPPETS_RAW: Record<string, { lang: string; code: string }> = {
  caesar: {
    lang: 'oven',
    code: `import std.text.Alpha26

fn caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  [ (c + k) % 26 | c in pt ]

test "Caesar round-trip":
  ct = caesar_enc(Alpha26("HELLO"), 3)
  assert(Alpha26.decode(ct) == "KHOOR")

// $ oven attack caesar.oven --pillar sym
// => 🔥 BURNT (BRK-19): 26-key exhaustive & frequency key-recovery witness`,
  },
  math: {
    lang: 'oven',
    code: `import std.math.{crt, egcd, mod_inv, is_prime}
import std.ec.P256

fn demo_math():
  assert(crt([2, 3, 2], [3, 5, 7]) == 23)
  assert((17 * mod_inv(17, 3120)) % 3120 == 1)
  assert(is_prime(65537))

  sk <-$ P256.Scalar
  pk = P256.G * sk
  print("pk =", pk)`,
  },
  protocol: {
    lang: 'oven',
    code: `level L2
import std.ec.Ristretto255, std.oracle.ROM, std.assump.DDH

protocol DH_PSI_CA
  parties: C, S
  realizes F_PSI_CA
  assuming DDH(G)
  threat   semi-honest (1-of-2, PPT)
  oracles  H: ROM("psica/h2g")
:
  round 1:
    C: a <-$ Z_q
       A_set = [ H(x)^a | x in X ]
    C -> S: A_set

  round 2:
    S: b <-$ Z_q
       B_set  = shuffle([ u^b | u in A_set ])
       S_tags = shuffle([ H(y)^b | y in Y ])
    S -> C: (B_set, S_tags)`,
  },
  workflow: {
    lang: 'bash',
    code: `oven roast psi_ca.oven --seed 0xC0FFEE       # Execute & inspect per-party views
oven attack psi_ca.oven --pillar proto       # Falsify replay / nonce / ZKP bugs
oven bake  psi_ca.oven --level L3            # Lean 4 certified proof (✓ BAKED)
oven cook  psi_ca.oven --to latex --out tex/ # Zero-drift Overleaf cryptocode LaTeX
oven cook  psi_ca.oven --to bin --out ./psi  # Standalone native Rust CLI binary`,
  },
}

export function proofOvenDocsPlugin(options: {
  docsDir: string
  syntaxesDir: string
  basePath: string
}): Plugin {
  let cachedBundle: ProofOvenDocsBundle | null = null
  let highlighterPromise: Promise<Highlighter> | null = null

  const getHighlighter = () => {
    if (!highlighterPromise) {
      const ovenGrammar = JSON.parse(
        fs.readFileSync(path.join(options.syntaxesDir, 'oven.tmLanguage.json'), 'utf8'),
      ) as LanguageRegistration
      ovenGrammar.name = 'oven'
      ;(ovenGrammar as any).aliases = ['proofoven']

      const kitchenGrammar = JSON.parse(
        fs.readFileSync(path.join(options.syntaxesDir, 'kitchen.tmLanguage.json'), 'utf8'),
      ) as LanguageRegistration
      kitchenGrammar.name = 'kitchen'

      highlighterPromise = createHighlighter({
        themes: ['github-light', 'github-dark-default'],
        langs: [
          'bash',
          'rust',
          'typescript',
          'javascript',
          'json',
          'toml',
          'latex',
          'lua',
          'yaml',
          'text',
          ovenGrammar,
          kitchenGrammar,
        ],
      })
    }
    return highlighterPromise
  }

  const buildBundle = async (): Promise<ProofOvenDocsBundle> => {
    const highlighter = await getHighlighter()
    const repoRoot = path.resolve(options.docsDir, '..')
    const stdlibImplementations = extractAllStdlibImplementations(repoRoot, highlighter)

    const files = collectMarkdownFiles(options.docsDir, options.docsDir)
    const docsByRoute: Record<string, CompiledDoc> = {}
    const allRoutes: string[] = []
    const searchEntries: SearchEntry[] = []

    let securityMatrix: SecurityMatrixRow[] = []
    let diagnostics: DiagnosticRow[] = []

    for (const relPath of files) {
      const fullPath = path.join(options.docsDir, relPath)
      const raw = fs.readFileSync(fullPath, 'utf8')
      const compiled = await compileMarkdownToBlocks(
        raw,
        relPath,
        options.basePath,
        highlighter,
        stdlibImplementations,
      )

      docsByRoute[compiled.route] = {
        route: compiled.route,
        sourcePath: relPath,
        track: compiled.track,
        slug: compiled.slug,
        title: compiled.title,
        description: compiled.description,
        headings: compiled.headings,
        blocks: compiled.blocks,
      }
      allRoutes.push(compiled.route)
      searchEntries.push(...compiled.searchEntries)

      if (relPath === 'stdlib/README.md') {
        securityMatrix = await parseSecurityMatrix(raw, options.basePath, stdlibImplementations)
      }
      if (relPath === 'reference/diagnostics.md') {
        diagnostics = await parseDiagnostics(raw, options.basePath)
      }
    }

    const homeSnippets: Record<string, { lang: string; code: string; html: string }> = {}
    for (const [key, item] of Object.entries(HOME_SNIPPETS_RAW)) {
      const shikiLang = mapShikiLang(item.lang, highlighter)
      homeSnippets[key] = {
        lang: item.lang,
        code: item.code,
        html: highlighter.codeToHtml(item.code, {
          lang: shikiLang,
          themes: {
            light: 'github-light',
            dark: 'github-dark-default',
          },
          defaultColor: false,
        }),
      }
    }

    return {
      docsByRoute,
      allRoutes,
      securityMatrix,
      diagnostics,
      searchEntries,
      homeSnippets,
      stdlibImplementations,
    }
  }

  return {
    name: 'proofoven-docs-content',
    resolveId(id) {
      if (id === VIRTUAL_MODULE_ID) return RESOLVED_VIRTUAL_ID
      return null
    },
    async load(id) {
      if (id !== RESOLVED_VIRTUAL_ID) return null
      if (!cachedBundle) {
        cachedBundle = await buildBundle()
      }
      return `export const docsBundle = ${JSON.stringify(cachedBundle)};\nexport default docsBundle;\n`
    },
    configureServer(server) {
      const repoRoot = path.resolve(options.docsDir, '..')
      const ovenStdlibDir = path.join(repoRoot, 'compiler/crates/proofoven-eval/stdlib')
      const rustStdlibDir = path.join(repoRoot, 'compiler/crates/proofoven-eval/src/stdlib')
      server.watcher.add(options.docsDir)
      if (fs.existsSync(ovenStdlibDir)) server.watcher.add(ovenStdlibDir)
      if (fs.existsSync(rustStdlibDir)) server.watcher.add(rustStdlibDir)
      server.watcher.on('change', (file) => {
        if (
          file.startsWith(options.docsDir) ||
          file.startsWith(ovenStdlibDir) ||
          file.startsWith(rustStdlibDir)
        ) {
          cachedBundle = null
          const mod = server.moduleGraph.getModuleById(RESOLVED_VIRTUAL_ID)
          if (mod) {
            server.moduleGraph.invalidateModule(mod)
            server.ws.send({ type: 'full-reload' })
          }
        }
      })
    },
  }
}
