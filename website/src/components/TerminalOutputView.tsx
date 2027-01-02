import { useMemo, useState } from 'react'
import { Check, Copy, Terminal } from 'lucide-react'
import {
  buildDisplayModel,
  type AttackWitness,
  type EpistemicHorizonReceipt,
} from './AttackReportCards'

export type TerminalTone =
  | 'plain'
  | 'dim'
  | 'bold'
  | 'gold'
  | 'cyan'
  | 'emerald'
  | 'amber'
  | 'orange'
  | 'crimson'
  | 'border'

interface SpanSeg {
  text: string
  tone?: TerminalTone
}

type StyledLine = SpanSeg[]

export interface TerminalOutputViewProps {
  cmd: 'roast' | 'attack' | 'bake_l2' | 'estimate' | 'cook_latex'
  elapsedMs: number
  ok: boolean
  result?: any
  error?: string
  presetName?: string
  seed?: string
  quantum?: boolean
  latexStyle?: string
}

const TONE_CLASS: Record<TerminalTone, string> = {
  plain: 'text-[#e6edf3]',
  dim: 'text-[#7d8590]',
  bold: 'font-semibold text-[#f0f6fc]',
  gold: 'font-semibold text-[#f5b441]',
  cyan: 'text-[#7dd3fc]',
  emerald: 'font-semibold text-[#34d399]',
  amber: 'font-semibold text-[#f5c242]',
  orange: 'font-semibold text-[#f97316]',
  crimson: 'font-semibold text-[#f87171]',
  border: 'text-[#6e7681]',
}

const ACCENT_BORDER_CLASS: Record<string, string> = {
  emerald: 'text-[#34d399]/75',
  crimson: 'text-[#f87171]/75',
  amber: 'text-[#f5c242]/75',
  orange: 'text-[#f97316]/75',
  sky: 'text-[#38bdf8]/75',
  neutral: 'text-[#6e7681]',
}

function seg(text: string, tone: TerminalTone = 'plain'): SpanSeg {
  return { text, tone }
}

function visibleWidth(s: string): number {
  let w = 0
  for (const ch of s) {
    const cp = ch.codePointAt(0) ?? 0
    if (cp >= 0x1f300 && cp <= 0x1faff) {
      w += 2
    } else if (cp === 0xfe0f || cp === 0x200d) {
      w += 0
    } else {
      w += 1
    }
  }
  return w
}

function lineWidth(line: StyledLine): number {
  return line.reduce((acc, s) => acc + visibleWidth(s.text), 0)
}

function wrapText(text: string, maxWidth: number): string[] {
  if (visibleWidth(text) <= maxWidth) return [text]
  const words = text.split(/\s+/).filter(Boolean)
  if (words.length === 0) return ['']
  const out: string[] = []
  let cur = ''
  for (const w of words) {
    if (!cur) {
      cur = w
    } else if (visibleWidth(cur) + 1 + visibleWidth(w) <= maxWidth) {
      cur += ` ${w}`
    } else {
      out.push(cur)
      cur = w
    }
  }
  if (cur) out.push(cur)
  return out
}

function pushWrappedField(
  lines: StyledLine[],
  label: string,
  value: string,
  maxContentWidth: number,
  valueTone: TerminalTone = 'plain',
) {
  const indent = ' '.repeat(visibleWidth(label))
  const avail = Math.max(20, maxContentWidth - visibleWidth(label))
  const wrapped = wrapText(value, avail)
  wrapped.forEach((chunk, idx) => {
    lines.push([
      seg(idx === 0 ? label : indent, 'dim'),
      seg(chunk, valueTone),
    ])
  })
}

function buildBoxCard(
  title: string,
  badgeText: string,
  badgeTone: TerminalTone,
  sections: StyledLine[][],
  accent: keyof typeof ACCENT_BORDER_CLASS = 'neutral',
): { rows: StyledLine[]; accent: keyof typeof ACCENT_BORDER_CLASS } {
  const nonEmptySections = sections.filter((s) => s.length > 0)
  const minInner = 74
  const maxInner = 86
  let inner = minInner
  const headerNeeded = visibleWidth(title) + visibleWidth(badgeText) + (badgeText ? 7 : 4)
  inner = Math.max(inner, headerNeeded)
  for (const sec of nonEmptySections) {
    for (const line of sec) {
      inner = Math.max(inner, lineWidth(line) + 2)
    }
  }
  inner = Math.min(inner, maxInner)

  const rows: StyledLine[] = []
  const fillCount = Math.max(
    1,
    inner - visibleWidth(title) - visibleWidth(badgeText) - (badgeText ? 4 : 2),
  )

  if (badgeText) {
    rows.push([
      seg('╭─ ', 'border'),
      seg(title, 'gold'),
      seg(` ${'─'.repeat(fillCount)} `, 'border'),
      seg(badgeText, badgeTone),
      seg(' ─╮', 'border'),
    ])
  } else {
    rows.push([
      seg('╭─ ', 'border'),
      seg(title, 'gold'),
      seg(` ${'─'.repeat(fillCount)}╮`, 'border'),
    ])
  }

  nonEmptySections.forEach((sec, sIdx) => {
    if (sIdx > 0) {
      rows.push([seg(`├${'─'.repeat(inner)}┤`, 'border')])
    }
    for (const line of sec) {
      const w = lineWidth(line)
      const pad = Math.max(0, inner - 2 - w)
      rows.push([
        seg('│ ', 'border'),
        ...line,
        seg(`${' '.repeat(pad)} │`, 'border'),
      ])
    }
  })

  rows.push([seg(`╰${'─'.repeat(inner)}╯`, 'border')])
  return { rows, accent }
}

function verdictStyle(verdict: string | undefined | null): {
  label: string
  tone: TerminalTone
  accent: keyof typeof ACCENT_BORDER_CLASS
} {
  const v = (verdict || '').toLowerCase()
  if (v.includes('burntweak') || v.includes('burnt_weak') || v.includes('weak')) {
    return { label: '⚠ BURNT (WEAK)', tone: 'orange', accent: 'orange' }
  }
  if (v.includes('burnt')) {
    return { label: '🔥 BURNT', tone: 'crimson', accent: 'crimson' }
  }
  if (v.includes('underbaked')) {
    return { label: '◔ UNDERBAKED', tone: 'cyan', accent: 'sky' }
  }
  if (v.includes('parbaked') || v.includes('par_baked') || v.includes('par-baked')) {
    return { label: '◐ PAR-BAKED', tone: 'amber', accent: 'amber' }
  }
  if (v.includes('raw') || v.includes('error') || v.includes('fail')) {
    return { label: '✗ RAW', tone: 'crimson', accent: 'crimson' }
  }
  if (v.includes('proofed')) {
    return { label: '◌ PROOFED', tone: 'amber', accent: 'neutral' }
  }
  // `✓ BAKED` is only for a certified bake verdict; generic success is `✓ OK`.
  if (v.includes('baked')) {
    return { label: '✓ BAKED', tone: 'emerald', accent: 'emerald' }
  }
  if (v.includes('clean') || v.includes('pass') || v.includes('ok') || v.includes('meetstarget')) {
    return { label: '✓ OK', tone: 'emerald', accent: 'emerald' }
  }
  return { label: verdict || 'DONE', tone: 'amber', accent: 'neutral' }
}

function buildCliCommandLine(props: TerminalOutputViewProps): string {
  const file = `${(props.presetName || 'spec').replace(/[^a-zA-Z0-9_-]/g, '_')}.oven`
  switch (props.cmd) {
    case 'roast':
      return `oven roast ${file}${props.seed ? ` --seed ${props.seed}` : ''}`
    case 'attack':
      return `oven attack ${file}`
    case 'bake_l2':
      return `oven bake ${file} --level L2`
    case 'estimate':
      return `oven estimate ${file} --target-bits 128${props.quantum ? ' --quantum' : ''}`
    case 'cook_latex':
      return `oven cook ${file} --to latex --style ${props.latexStyle || 'cryptocode'}`
  }
}

function buildTerminalCard(props: TerminalOutputViewProps): {
  rows: StyledLine[]
  accent: keyof typeof ACCENT_BORDER_CLASS
  exitCode: number
} {
  const { cmd, elapsedMs, ok, result: res, error } = props
  const targetFile = `${(props.presetName || 'spec').replace(/[^a-zA-Z0-9_-]/g, '_')}.oven`
  const maxW = 80

  if (error || !res) {
    const sec: StyledLine[] = [
      [seg('Target   ', 'dim'), seg(targetFile, 'bold')],
      [seg('Status   ', 'dim'), seg('✗ FAILED', 'crimson')],
    ]
    if (error) {
      pushWrappedField(sec, 'Error    ', error, maxW, 'crimson')
    }
    const card = buildBoxCard('ProofOven CLI', `✗ RAW [${elapsedMs}ms]`, 'crimson', [sec], 'crimson')
    return { ...card, exitCode: 1 }
  }

  // 1) ATTACK
  if (cmd === 'attack') {
    const witnesses: AttackWitness[] = Array.isArray(res.witnesses) ? res.witnesses : []
    const horizon: EpistemicHorizonReceipt | null = res.horizon ?? null
    const { cards, sharedRepairs, sharedRepairKeys, foldedCount } = buildDisplayModel(witnesses)
    const burnt = witnesses.length > 0 || String(res.verdict || '').toLowerCase().includes('burnt')
    const badge = burnt ? `🔥 BURNT [${elapsedMs}ms]` : `✓ CLEAN [${elapsedMs}ms]`
    const accent: keyof typeof ACCENT_BORDER_CLASS = burnt ? 'crimson' : 'emerald'

    const sections: StyledLine[][] = []
    const header: StyledLine[] = [
      [seg('Target   ', 'dim'), seg(targetFile, 'bold')],
      [
        seg('Verdict  ', 'dim'),
        seg(burnt ? '🔥 BURNT' : '✓ NO ATTACK FOUND', burnt ? 'crimson' : 'emerald'),
        seg(
          burnt
            ? `  (${cards.length} finding${cards.length === 1 ? '' : 's'}${foldedCount > 0 ? `, +${foldedCount} inverse helper${foldedCount === 1 ? '' : 's'} folded` : ''} · ${elapsedMs}ms)`
            : `  (0 verified witnesses · ${elapsedMs}ms)`,
          'dim',
        ),
      ],
    ]
    sections.push(header)

    cards.forEach((card, idx) => {
      const w = card.witness
      const block: StyledLine[] = []
      block.push([
        seg(`Defect #${idx + 1} · [${w.attack_id}]`, 'crimson'),
        seg(` ${w.attack_class} `, 'bold'),
        seg('target=', 'dim'),
        seg(`\`${w.target_name}\``, 'cyan'),
        seg(' · ', 'dim'),
        w.reexecuted_verified
          ? seg('✓ VERIFIED', 'emerald')
          : seg('⚠ HEURISTIC', 'amber'),
      ])
      pushWrappedField(block, '  Summary : ', w.summary, maxW, 'plain')

      const factSegs: SpanSeg[] = [seg('  Facts   : ', 'dim')]
      if (w.diagnostic?.code) {
        factSegs.push(seg(`Code=${w.diagnostic.code}`, 'cyan'))
      }
      if (w.recovered_secret) {
        if (factSegs.length > 1) factSegs.push(seg(' · ', 'dim'))
        factSegs.push(seg('Secret=', 'dim'), seg(w.recovered_secret, 'orange'))
      }
      if (typeof w.observed_advantage === 'number') {
        if (factSegs.length > 1) factSegs.push(seg(' · ', 'dim'))
        const advStr =
          typeof w.claimed_bound === 'number'
            ? `${w.observed_advantage.toFixed(4)} (bound <= ${w.claimed_bound.toFixed(4)})`
            : w.observed_advantage.toFixed(4)
        factSegs.push(seg('Adv=', 'dim'), seg(advStr, 'amber'))
      }
      if (w.diagnostic?.primary_span && w.diagnostic.primary_span.line > 0) {
        if (factSegs.length > 1) factSegs.push(seg(' · ', 'dim'))
        factSegs.push(
          seg(
            `L${w.diagnostic.primary_span.line}:${w.diagnostic.primary_span.col}`,
            'dim',
          ),
        )
      }
      if (factSegs.length > 1) block.push(factSegs)

      if (card.alsoAffected.length > 0) {
        block.push([
          seg('  Also    : ', 'dim'),
          seg(card.alsoAffected.map((n) => `\`${n}\``).join(', '), 'cyan'),
          seg(' (inverse/helper folded)', 'dim'),
        ])
      }

      if (w.trace_steps && w.trace_steps.length > 0) {
        block.push([seg('  Trace:', 'bold')])
        w.trace_steps.forEach((step, sIdx) => {
          const isVer = step.toUpperCase().includes('VERIFIED')
          pushWrappedField(
            block,
            `    ${sIdx + 1}. `,
            step,
            maxW,
            isVer ? 'emerald' : 'plain',
          )
        })
      }

      if (card.repairSteps.length > 0 && !sharedRepairKeys.has(card.repairKey)) {
        block.push([seg('  Repair Recipe:', 'gold')])
        card.repairSteps.forEach((tip, tIdx) => {
          pushWrappedField(block, `    ${tIdx + 1}. `, tip, maxW, 'plain')
        })
      }
      sections.push(block)
    })

    if (sharedRepairs.length > 0) {
      const repSec: StyledLine[] = [[seg('Grouped Repair Recipe', 'gold')]]
      for (const grp of sharedRepairs) {
        const applies = grp.refs.map((r) => `${r.attackId} (\`${r.targetName}\`)`).join(', ')
        pushWrappedField(repSec, '  Applies : ', applies, maxW, 'cyan')
        grp.steps.forEach((tip, tIdx) => {
          pushWrappedField(repSec, `    ${tIdx + 1}. `, tip, maxW, 'plain')
        })
      }
      sections.push(repSec)
    }

    if (horizon) {
      const hSec: StyledLine[] = [
        [seg('Epistemic Horizon Receipt', 'bold')],
        [
          seg('  Status  : ', 'dim'),
          seg(horizon.verdict_label, burnt ? 'amber' : 'emerald'),
        ],
      ]
      pushWrappedField(hSec, '  Bounds  : ', horizon.horizon_bounds, maxW, 'plain')
      hSec.push([
        seg('  Checked : ', 'dim'),
        seg(`${horizon.searched_attacks?.length ?? 0} attack class(es)`, 'cyan'),
      ])
      if (horizon.unmodeled_classes?.length > 0) {
        hSec.push([seg('  Unmodeled classes (NOT ruled out):', 'dim')])
        for (const cls of horizon.unmodeled_classes) {
          pushWrappedField(hSec, '    · ', cls, maxW, 'dim')
        }
      }
      sections.push(hSec)
    }

    const built = buildBoxCard('ProofOven Attack', badge, burnt ? 'crimson' : 'emerald', sections, accent)
    return { ...built, exitCode: burnt ? 5 : 0 }
  }

  // 2) ROAST
  if (cmd === 'roast') {
    const tests: any[] = Array.isArray(res.tests) ? res.tests : []
    const passedCount = tests.filter((t) => t.passed).length
    const allPassed = ok && passedCount === tests.length
    const sections: StyledLine[][] = []
    const header: StyledLine[] = [
      [
        seg('File    ', 'dim'),
        seg(targetFile, 'bold'),
        seg(`  (seed: ${props.seed || '0xC0FFEE'}, device: wasm-cpu)`, 'dim'),
      ],
      [
        seg('Stats   ', 'dim'),
        seg(`${elapsedMs}ms`, 'cyan'),
        seg(` · ${tests.length} test(s)`, 'dim'),
        seg(
          res.party_views?.length ? ` · ${res.party_views.length} party view(s)` : '',
          'dim',
        ),
      ],
    ]
    sections.push(header)

    if (res.expr_result !== undefined && res.expr_result !== null) {
      sections.push([
        [seg('Expression Result', 'bold')],
        [seg('  => ', 'gold'), seg(String(res.expr_result), 'emerald')],
      ])
    }

    if (tests.length > 0) {
      const tSec: StyledLine[] = [
        [
          seg(`Tests (${passedCount}/${tests.length} passed)`, 'bold'),
        ],
      ]
      for (const t of tests) {
        const dur = typeof t.duration_ms === 'number' ? ` (${t.duration_ms.toFixed(1)}ms)` : ''
        tSec.push([
          seg(t.passed ? '  ✓ ' : '  ✗ ', t.passed ? 'emerald' : 'crimson'),
          seg(String(t.name), 'bold'),
          seg(dur, 'dim'),
        ])
        if (t.error) {
          pushWrappedField(tSec, '      error: ', String(t.error), maxW, 'crimson')
        }
        const prints: string[] = Array.isArray(t.prints) ? t.prints : []
        const logs: string[] = Array.isArray(t.logs) ? t.logs : []
        for (const p of prints) {
          pushWrappedField(tSec, '      ', p, maxW, 'plain')
        }
        for (const l of logs) {
          pushWrappedField(tSec, '      [log] ', l, maxW, 'dim')
        }
      }
      sections.push(tSec)
    }

    if (Array.isArray(res.logs) && res.logs.length > 0) {
      const logSec: StyledLine[] = [[seg('Console Output', 'bold')]]
      for (const line of res.logs) {
        pushWrappedField(logSec, '  ', String(line), maxW, 'plain')
      }
      sections.push(logSec)
    }

    if (Array.isArray(res.party_views) && res.party_views.length > 0) {
      const pvSec: StyledLine[] = [[seg('Party Views', 'bold')]]
      for (const pv of res.party_views) {
        pvSec.push([
          seg(`  Party ${pv.party}`, 'cyan'),
          seg(
            `  sent=${pv.sent?.length ?? 0} · outputs=${pv.outputs?.length ?? 0}`,
            'dim',
          ),
          pv.aborted ? seg(` · ABORTED: ${pv.aborted}`, 'crimson') : seg('', 'plain'),
        ])
        if (Array.isArray(pv.outputs) && pv.outputs.length > 0) {
          pushWrappedField(pvSec, '    out: ', pv.outputs.join(', '), maxW, 'plain')
        }
      }
      sections.push(pvSec)
    }

    const built = buildBoxCard(
      'ProofOven Roast',
      allPassed ? `✓ OK [${elapsedMs}ms]` : `✗ FAIL [${elapsedMs}ms]`,
      allPassed ? 'emerald' : 'crimson',
      sections,
      allPassed ? 'emerald' : 'crimson',
    )
    return { ...built, exitCode: allPassed ? 0 : 1 }
  }

  // 3) BAKE L2
  if (cmd === 'bake_l2') {
    const vs = verdictStyle(res.verdict)
    const theorems: any[] = Array.isArray(res.report?.theorems) ? res.report.theorems : []
    const sections: StyledLine[][] = []
    sections.push([
      [seg('Target   ', 'dim'), seg(targetFile, 'bold'), seg('  ·  Level: L2 (Browser WASM)', 'dim')],
      [
        seg('Verdict  ', 'dim'),
        seg(vs.label, vs.tone),
        seg(`  (${theorems.length} theorem(s) · ${elapsedMs}ms)`, 'dim'),
      ],
    ])

    if (theorems.length > 0) {
      const thSec: StyledLine[] = [[seg('Proof & Bound Chain', 'bold')]]
      for (const th of theorems) {
        const tvs = verdictStyle(th.verdict)
        thSec.push([
          seg(`[${tvs.label}] `, tvs.tone),
          seg(String(th.theorem_name), 'cyan'),
          th.claimed_bound ? seg(`  bound=${th.claimed_bound}`, 'dim') : seg('', 'plain'),
        ])
        if (Array.isArray(th.hops)) {
          for (const hop of th.hops) {
            const statusRaw = String(hop.status || '').trim()
            const statusLower = statusRaw.toLowerCase()
            const isVerified =
              hop.verified === true ||
              statusLower.includes('verif') ||
              statusLower === 'proved'
            const isAdmitted =
              !isVerified &&
              (statusLower === 'admitted' ||
                statusLower === 'unchecked' ||
                statusLower === 'par_baked' ||
                statusLower === 'parbaked' ||
                statusLower === 'inconclusive')
            const iconText = isVerified ? '    ✓ ' : isAdmitted ? '    ◐ ' : '    ✗ '
            const iconTone: TerminalTone = isVerified
              ? 'emerald'
              : isAdmitted
                ? 'amber'
                : 'crimson'
            const statusTag = isAdmitted
              ? ` (${statusLower === 'par_baked' || statusLower === 'parbaked' ? 'admitted' : statusLower})`
              : ''
            const fromGame = hop.from_game ?? hop.from ?? 'H_i'
            const toGame = hop.to_game ?? hop.to ?? 'H_j'
            const tactic = hop.tactic ?? hop.strategy
            const lossExpr = hop.loss_expr ?? hop.loss
            thSec.push([
              seg(iconText, iconTone),
              seg(`${fromGame} ~> ${toGame}`, 'plain'),
              tactic ? seg(` by ${tactic}`, 'dim') : seg('', 'plain'),
              statusTag ? seg(statusTag, 'amber') : seg('', 'plain'),
              lossExpr ? seg(` | loss: ${lossExpr}`, 'amber') : seg('', 'plain'),
            ])
          }
        }
      }
      sections.push(thSec)
    }

    // Collect and deduplicate diagnostics across top-level WASM diags, report diags, and theorem diags
    type BakeDiag = {
      code: string
      severity: 'error' | 'warning' | 'info'
      message: string
      line?: number
      col?: number
      hint?: string
    }
    const diagList: BakeDiag[] = []
    const seenDiag = new Set<string>()
    const pushDiag = (d: any) => {
      if (!d || typeof d !== 'object') return
      const code = String(d.code || 'DIAG')
      const sevRaw = String(d.severity || 'warning').toLowerCase()
      const severity: 'error' | 'warning' | 'info' =
        sevRaw === 'error' ? 'error' : sevRaw === 'info' || sevRaw === 'note' ? 'info' : 'warning'
      const message = String(d.message || '')
      const line = typeof d.line === 'number' ? d.line : undefined
      const col = typeof d.col === 'number' ? d.col : undefined
      const hint =
        typeof d.hint === 'string' && d.hint.trim()
          ? d.hint.trim()
          : Array.isArray(d.repair_recipe) && d.repair_recipe.length > 0
            ? d.repair_recipe.join(' ')
            : undefined
      const key = `${code}|${severity}|${message}`
      if (seenDiag.has(key)) return
      seenDiag.add(key)
      diagList.push({ code, severity, message, line, col, hint })
    }
    if (Array.isArray(res.diagnostics)) {
      for (const d of res.diagnostics) pushDiag(d)
    }
    if (Array.isArray(res.report?.diagnostics)) {
      for (const d of res.report.diagnostics) pushDiag(d)
    }
    for (const th of theorems) {
      if (Array.isArray(th.diagnostics)) {
        for (const d of th.diagnostics) pushDiag(d)
      }
    }

    const errors = diagList.filter((d) => d.severity === 'error')
    const warnings = diagList.filter((d) => d.severity !== 'error')

    if (errors.length > 0) {
      const errSec: StyledLine[] = [[seg(`Diagnostics (${errors.length} error${errors.length === 1 ? '' : 's'})`, 'crimson')]]
      for (const d of errors) {
        const loc = d.line && d.line > 0 ? ` L${d.line}${d.col ? `:${d.col}` : ''}` : ''
        errSec.push([
          seg(`  [${d.code}]`, 'crimson'),
          loc ? seg(loc, 'dim') : seg('', 'plain'),
        ])
        pushWrappedField(errSec, '    ', d.message, maxW, 'plain')
        if (d.hint) {
          pushWrappedField(errSec, '    Repair: ', d.hint, maxW, 'dim')
        }
      }
      sections.push(errSec)
    }

    if (warnings.length > 0) {
      const warnSec: StyledLine[] = [[seg(`Warnings (${warnings.length})`, 'amber')]]
      for (const d of warnings) {
        const loc = d.line && d.line > 0 ? ` L${d.line}${d.col ? `:${d.col}` : ''}` : ''
        warnSec.push([
          seg(`  [${d.code}]`, 'amber'),
          loc ? seg(loc, 'dim') : seg('', 'plain'),
        ])
        pushWrappedField(warnSec, '    ', d.message, maxW, 'plain')
        if (d.hint) {
          pushWrappedField(warnSec, '    Repair: ', d.hint, maxW, 'dim')
        }
      }
      sections.push(warnSec)
    }

    if (res.lean_code) {
      const leanLines = String(res.lean_code).split('\n').length
      sections.push([
        [seg('Draft Lean 4 Output (unverified)', 'bold')],
        [
          seg('  → ', 'emerald'),
          seg(
            `ProofOvenCert.lean (${leanLines} lines — draft; Lean 4 not executed in browser)`,
            'cyan',
          ),
        ],
      ])
    }

    const built = buildBoxCard(
      'ProofOven Bake',
      `${vs.label} [${elapsedMs}ms]`,
      vs.tone,
      sections,
      vs.accent,
    )
    const vLower = String(res.verdict || '').toLowerCase()
    const exitCode = vLower.includes('burntweak') || vLower.includes('burnt_weak') || vLower.includes('weak')
      ? 4
      : vLower.includes('burnt')
        ? 5
        : vLower.includes('underbaked')
          ? 3
          : vLower.includes('raw') || vLower.includes('error') || vLower.includes('fail')
            ? 1
            : 0
    return { ...built, exitCode }
  }

  // 4) ESTIMATE
  if (cmd === 'estimate') {
    const estimates: any[] = Array.isArray(res.estimates) ? res.estimates : []
    const anyWeak = estimates.some(
      (e) =>
        typeof e.overall_provable_bits === 'number' &&
        typeof e.target_bits === 'number' &&
        e.overall_provable_bits < e.target_bits,
    )
    const sections: StyledLine[][] = []
    sections.push([
      [
        seg('Target   ', 'dim'),
        seg(targetFile, 'bold'),
        seg(`  ·  Mode: ${props.quantum ? 'Quantum' : 'Classical'}`, 'dim'),
      ],
      [
        seg('Summary  ', 'dim'),
        seg(`${estimates.length} theorem(s) evaluated`, 'cyan'),
        seg(` · ${elapsedMs}ms`, 'dim'),
      ],
    ])

    if (estimates.length === 0) {
      sections.push([
        [seg('No theorems or assumptions declared in this file.', 'dim')],
      ])
    } else {
      const estSec: StyledLine[] = [[seg('Concrete Bit-Security Breakdown', 'bold')]]
      for (const est of estimates) {
        const prov =
          typeof est.overall_provable_bits === 'number'
            ? est.overall_provable_bits
            : null
        const tgt = typeof est.target_bits === 'number' ? est.target_bits : 128
        const meets = prov !== null && prov >= tgt
        estSec.push([
          seg('  ', 'plain'),
          seg(String(est.target_name), 'cyan'),
          seg('  ·  ', 'dim'),
          seg(
            prov !== null ? `${prov.toFixed(1)} b` : 'n/a',
            meets ? 'emerald' : 'orange',
          ),
          seg(` / ${tgt} b target  `, 'dim'),
          seg(meets ? '✓ MEETS TARGET' : '⚠ BELOW TARGET', meets ? 'emerald' : 'orange'),
        ])
        if (est.bottleneck) {
          pushWrappedField(estSec, '    Bottleneck: ', String(est.bottleneck), maxW, 'dim')
        }
      }
      sections.push(estSec)
    }

    const built = buildBoxCard(
      'ProofOven Estimate',
      anyWeak ? `⚠ WEAK [${elapsedMs}ms]` : `✓ OK [${elapsedMs}ms]`,
      anyWeak ? 'orange' : 'emerald',
      sections,
      anyWeak ? 'orange' : 'emerald',
    )
    return { ...built, exitCode: anyWeak ? 4 : 0 }
  }

  // 5) COOK LATEX
  const tex = typeof res.tex === 'string' ? res.tex : ''
  const texLines = tex ? tex.split('\n') : []
  const preview = texLines.slice(0, 12)
  const sections: StyledLine[][] = [
    [
      [seg('Source   ', 'dim'), seg(targetFile, 'bold')],
      [
        seg('Style    ', 'dim'),
        seg(props.latexStyle || 'cryptocode', 'cyan'),
        seg(`  ·  ${texLines.length} lines (${tex.length} bytes)`, 'dim'),
      ],
    ],
  ]
  if (preview.length > 0) {
    const pSec: StyledLine[] = [[seg('Emitted LaTeX Preview', 'bold')]]
    for (const line of preview) {
      const clipped = line.length > maxW - 4 ? `${line.slice(0, maxW - 7)}...` : line
      pSec.push([seg(`  ${clipped}`, line.trimStart().startsWith('%') ? 'dim' : 'plain')])
    }
    if (texLines.length > preview.length) {
      pSec.push([
        seg(`  … (+${texLines.length - preview.length} more lines in LaTeX (.tex) tab)`, 'dim'),
      ])
    }
    sections.push(pSec)
  }
  const built = buildBoxCard(
    'ProofOven Cook',
    `✓ COOKED [${elapsedMs}ms]`,
    'emerald',
    sections,
    'emerald',
  )
  return { ...built, exitCode: 0 }
}

export function TerminalOutputView(props: TerminalOutputViewProps) {
  const [copied, setCopied] = useState(false)

  const cliCommand = useMemo(() => buildCliCommandLine(props), [props])
  const rendered = useMemo(() => buildTerminalCard(props), [props])

  const plainText = useMemo(() => {
    const header = `$ ${cliCommand}\n`
    const body = rendered.rows
      .map((line) => line.map((s) => s.text).join(''))
      .join('\n')
    return `${header}${body}\n`
  }, [cliCommand, rendered])

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(plainText)
      setCopied(true)
      setTimeout(() => setCopied(false), 1800)
    } catch {
      // ignore clipboard errors
    }
  }

  const borderClass = ACCENT_BORDER_CLASS[rendered.accent] ?? ACCENT_BORDER_CLASS.neutral

  return (
    <div className="overflow-hidden rounded-xl border border-[#30363d] bg-[#0d1117] shadow-sm">
      {/* Terminal Window Title Bar */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[#21262d] bg-[#161b22] px-3.5 py-2">
        <div className="flex items-center gap-2.5">
          <div className="flex items-center gap-1.5" aria-hidden="true">
            <span className="h-2.5 w-2.5 rounded-full bg-[#ff5f56]/85" />
            <span className="h-2.5 w-2.5 rounded-full bg-[#ffbd2e]/85" />
            <span className="h-2.5 w-2.5 rounded-full bg-[#27c93f]/85" />
          </div>
          <span className="inline-flex items-center gap-1.5 font-mono text-[11px] font-medium text-[#8b949e]">
            <Terminal className="h-3 w-3 text-[#f5b441]" />
            oven terminal preview
          </span>
        </div>

        <div className="flex items-center gap-2">
          <span
            className={`rounded px-1.5 py-0.5 font-mono text-[10px] font-semibold ${
              rendered.exitCode === 0
                ? 'bg-[#238636]/20 text-[#3fb950]'
                : rendered.exitCode === 4
                  ? 'bg-[#d29922]/20 text-[#f0883e]'
                  : 'bg-[#f85149]/20 text-[#f85149]'
            }`}
          >
            exit {rendered.exitCode}
          </span>
          <button
            type="button"
            onClick={handleCopy}
            className="inline-flex items-center gap-1 rounded border border-[#30363d] bg-[#21262d] px-2 py-0.5 font-mono text-[11px] text-[#c9d1d9] transition-colors hover:border-[#8b949e] hover:text-white"
          >
            {copied ? (
              <>
                <Check className="h-3 w-3 text-[#3fb950]" /> Copied
              </>
            ) : (
              <>
                <Copy className="h-3 w-3" /> Copy
              </>
            )}
          </button>
        </div>
      </div>

      {/* Terminal Body */}
      <div className="overflow-x-auto p-4 font-mono text-[12px] leading-[1.45] text-[#e6edf3]">
        {/* Command Prompt Line */}
        <div className="mb-2.5 flex items-center gap-1.5 whitespace-pre">
          <span className="font-semibold text-[#3fb950]">$</span>
          <span className="text-[#c9d1d9]">{cliCommand}</span>
        </div>

        {/* Rich Unicode Box Card */}
        <pre className="m-0 font-mono text-[12px] leading-[1.45]">
          {rendered.rows.map((row, rIdx) => (
            <div key={rIdx} className="whitespace-pre">
              {row.map((s, sIdx) => (
                <span
                  key={sIdx}
                  className={
                    s.tone === 'border'
                      ? borderClass
                      : TONE_CLASS[s.tone || 'plain']
                  }
                >
                  {s.text}
                </span>
              ))}
            </div>
          ))}
        </pre>
      </div>
    </div>
  )
}
