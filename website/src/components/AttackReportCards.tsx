import { useMemo, useState } from 'react'
import {
  AlertTriangle,
  CheckCircle2,
  ChevronDown,
  ChevronRight,
  Compass,
  EyeOff,
  FileWarning,
  Flame,
  Gauge,
  KeyRound,
  ListChecks,
  MapPin,
  ShieldCheck,
  Wrench,
} from 'lucide-react'

export interface AttackWitnessSpan {
  line: number
  col: number
  start: number
  end: number
}

export interface AttackWitnessDiagnostic {
  code: string
  severity?: string
  message: string
  primary_span?: AttackWitnessSpan | null
  burn_cause?: string | null
  failing_hop?: string | null
  repair_hints?: string[]
  repair_recipe?: string[]
}

export interface AttackWitness {
  attack_id: string
  attack_class: string
  target_name: string
  summary: string
  reexecuted_verified: boolean
  trace_steps: string[]
  recovered_secret?: string | null
  observed_advantage?: number | null
  claimed_bound?: number | null
  repair_recipe: string[]
  diagnostic?: AttackWitnessDiagnostic | null
}

export interface EpistemicHorizonReceipt {
  verdict_label: string
  searched_attacks: string[]
  horizon_bounds: string
  unmodeled_classes: string[]
}

export interface AttackReportCardsProps {
  witnesses?: AttackWitness[] | null
  horizon?: EpistemicHorizonReceipt | null
  summary?: string | null
  verdict?: string | null
}

export interface DisplayWitnessCard {
  key: string
  witness: AttackWitness
  alsoAffected: string[]
  repairSteps: string[]
  repairKey: string
}

export interface SharedRepairGroup {
  key: string
  steps: string[]
  refs: Array<{ attackId: string; targetName: string }>
}

function isInverseHelperTarget(targetName: string): boolean {
  return /(_dec$|^decrypt|_decrypt$|^inv_|_inv$)/i.test(targetName.trim())
}

function isTrivialSecret(secret?: string | null): boolean {
  if (!secret) return true
  const norm = secret.trim().toLowerCase()
  if (!norm) return true
  return /^(shift|k|key)\s*=\s*0$/.test(norm) || norm === '0'
}

function hasNonTrivialSecret(w: AttackWitness): boolean {
  return Boolean(w.recovered_secret && !isTrivialSecret(w.recovered_secret))
}

function targetStem(name: string): string {
  return name
    .trim()
    .toLowerCase()
    .replace(/^encrypt_?|^decrypt_?|^inv_?/, '')
    .replace(/_(enc|dec|encrypt|decrypt|inv)$/, '')
}

function extractRepairSteps(w: AttackWitness): string[] {
  const raw =
    Array.isArray(w.repair_recipe) && w.repair_recipe.length > 0
      ? w.repair_recipe
      : Array.isArray(w.diagnostic?.repair_hints) && w.diagnostic.repair_hints.length > 0
        ? w.diagnostic.repair_hints
        : Array.isArray(w.diagnostic?.repair_recipe)
          ? w.diagnostic.repair_recipe
          : []
  const seen = new Set<string>()
  const out: string[] = []
  for (const step of raw) {
    const cleaned = step.trim()
    if (cleaned && !seen.has(cleaned)) {
      seen.add(cleaned)
      out.push(cleaned)
    }
  }
  return out
}

export function buildDisplayModel(witnesses: AttackWitness[]): {
  cards: DisplayWitnessCard[]
  sharedRepairs: SharedRepairGroup[]
  sharedRepairKeys: Set<string>
  foldedCount: number
} {
  // Group witnesses by attack_id preserving first-seen order
  const groupOrder: string[] = []
  const groups = new Map<string, AttackWitness[]>()
  for (const w of witnesses) {
    const id = w.attack_id || 'UNKNOWN'
    if (!groups.has(id)) {
      groups.set(id, [])
      groupOrder.push(id)
    }
    groups.get(id)!.push(w)
  }

  const cards: DisplayWitnessCard[] = []
  let foldedCount = 0

  for (const attackId of groupOrder) {
    const members = groups.get(attackId)!
    const hasPrimaryWithSecret = members.some(
      (m) => !isInverseHelperTarget(m.target_name) && hasNonTrivialSecret(m),
    )

    const primaries: DisplayWitnessCard[] = []
    const helpersToFold: AttackWitness[] = []

    for (let i = 0; i < members.length; i++) {
      const m = members[i]
      if (
        hasPrimaryWithSecret &&
        isInverseHelperTarget(m.target_name) &&
        isTrivialSecret(m.recovered_secret)
      ) {
        helpersToFold.push(m)
      } else {
        const repairSteps = extractRepairSteps(m)
        primaries.push({
          key: `${attackId}-${m.target_name}-${i}`,
          witness: m,
          alsoAffected: [],
          repairSteps,
          repairKey: repairSteps.join('\n'),
        })
      }
    }

    // Attach folded inverse helpers to their closest matching primary card (or first primary)
    for (const helper of helpersToFold) {
      const helperStem = targetStem(helper.target_name)
      const targetPrimary =
        primaries.find(
          (p) =>
            hasNonTrivialSecret(p.witness) &&
            helperStem.length > 0 &&
            targetStem(p.witness.target_name) === helperStem,
        ) ??
        primaries.find((p) => hasNonTrivialSecret(p.witness)) ??
        primaries[0]

      if (targetPrimary) {
        if (
          helper.target_name !== targetPrimary.witness.target_name &&
          !targetPrimary.alsoAffected.includes(helper.target_name)
        ) {
          targetPrimary.alsoAffected.push(helper.target_name)
          foldedCount += 1
        }
      } else {
        const repairSteps = extractRepairSteps(helper)
        primaries.push({
          key: `${attackId}-${helper.target_name}-fallback`,
          witness: helper,
          alsoAffected: [],
          repairSteps,
          repairKey: repairSteps.join('\n'),
        })
      }
    }

    cards.push(...primaries)
  }

  // Deduplicate identical repair_recipe arrays across 2+ rendered cards
  const repairUsage = new Map<
    string,
    { steps: string[]; refs: Array<{ attackId: string; targetName: string }> }
  >()
  for (const card of cards) {
    if (!card.repairKey) continue
    const entry = repairUsage.get(card.repairKey)
    const ref = {
      attackId: card.witness.attack_id,
      targetName: card.witness.target_name,
    }
    if (entry) {
      entry.refs.push(ref)
    } else {
      repairUsage.set(card.repairKey, {
        steps: card.repairSteps,
        refs: [ref],
      })
    }
  }

  const sharedRepairs: SharedRepairGroup[] = []
  const sharedRepairKeys = new Set<string>()
  for (const [key, entry] of repairUsage.entries()) {
    if (entry.refs.length >= 2) {
      sharedRepairKeys.add(key)
      sharedRepairs.push({
        key,
        steps: entry.steps,
        refs: entry.refs,
      })
    }
  }

  return { cards, sharedRepairs, sharedRepairKeys, foldedCount }
}

function splitAttackLabel(entry: string): { code?: string; desc: string } {
  const match = entry.match(/^([A-Z][A-Z0-9-]+)\s+(.+)$/)
  if (!match) return { desc: entry }
  return { code: match[1], desc: match[2] }
}

function formatNumber(n: number): string {
  if (!Number.isFinite(n)) return String(n)
  return n.toFixed(4)
}

export function AttackReportCards({
  witnesses,
  horizon,
  summary,
  verdict,
}: AttackReportCardsProps) {
  const hasWitnessArray = Array.isArray(witnesses)
  const safeWitnesses = hasWitnessArray ? witnesses : []
  const hasStructuredData = safeWitnesses.length > 0 || Boolean(horizon)

  const { cards, sharedRepairs, sharedRepairKeys, foldedCount } = useMemo(
    () => buildDisplayModel(safeWitnesses),
    [safeWitnesses],
  )

  // Fallback to raw preformatted summary only when neither witnesses nor horizon is available
  if (!hasStructuredData) {
    if (!summary) return null
    return (
      <div>
        <div className="mb-1.5 text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
          Cryptanalysis Report
        </div>
        <pre className="m-0 overflow-x-auto rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] p-3.5 font-mono text-xs leading-relaxed whitespace-pre-wrap text-[var(--po-text-1)]">
          {summary}
        </pre>
      </div>
    )
  }

  const totalRawWitnesses = safeWitnesses.length
  const defaultTraceOpen = cards.length === 1

  return (
    <div className="space-y-3.5">
      {/* Section Header */}
      <div className="flex flex-wrap items-center justify-between gap-2">
        <div className="flex items-center gap-2">
          <span className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Cryptanalysis Report
          </span>
          {cards.length > 0 && (
            <span className="rounded-full bg-red-500/12 px-2 py-0.5 font-mono text-[10px] font-bold text-red-700 dark:text-red-300">
              {cards.length} {cards.length === 1 ? 'witness' : 'witnesses'}
            </span>
          )}
          {foldedCount > 0 && (
            <span
              className="rounded-full border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2 py-0.5 text-[10px] text-[var(--po-text-3)]"
              title={`${totalRawWitnesses} raw findings deduplicated by folding inverse helper functions`}
            >
              +{foldedCount} helper{foldedCount === 1 ? '' : 's'} folded
            </span>
          )}
        </div>
        {verdict && cards.length > 0 && (
          <span className="font-mono text-[10px] text-[var(--po-text-3)]">
            Zero False-Positive Contract
          </span>
        )}
      </div>

      {/* Structured Witness Cards */}
      {cards.length > 0 && (
        <div className="space-y-3">
          {cards.map((card) => (
            <WitnessCard
              key={card.key}
              card={card}
              defaultTraceOpen={defaultTraceOpen}
              hideInlineRepair={sharedRepairKeys.has(card.repairKey)}
            />
          ))}
        </div>
      )}

      {/* Deduplicated Shared Suggested Fix Callout(s) */}
      {sharedRepairs.map((group) => (
        <SuggestedFixBox
          key={group.key}
          steps={group.steps}
          sharedRefs={group.refs}
        />
      ))}

      {/* Epistemic Horizon Footer (always rendered when horizon is present) */}
      {horizon && (
        <EpistemicHorizonCard
          key={cards.length === 0 ? 'horizon-clean' : 'horizon-witnesses'}
          horizon={horizon}
          cleanPass={cards.length === 0}
        />
      )}
    </div>
  )
}

function WitnessCard({
  card,
  defaultTraceOpen,
  hideInlineRepair,
}: {
  card: DisplayWitnessCard
  defaultTraceOpen: boolean
  hideInlineRepair: boolean
}) {
  const { witness: w, alsoAffected, repairSteps } = card
  const [traceOpen, setTraceOpen] = useState<boolean>(defaultTraceOpen)

  const verified = Boolean(w.reexecuted_verified)
  const diag = w.diagnostic ?? undefined
  const span = diag?.primary_span ?? undefined
  const hasSpan = Boolean(span && span.line > 0)
  const hasAdvantage = typeof w.observed_advantage === 'number'
  const hasBound = typeof w.claimed_bound === 'number'
  const hasSecret = Boolean(w.recovered_secret && w.recovered_secret.trim().length > 0)
  const hasDiagCode = Boolean(diag?.code)
  const hasFacts = hasSecret || hasAdvantage || hasDiagCode || hasSpan

  return (
    <div
      className={`overflow-hidden rounded-xl border bg-[var(--po-bg-soft)] ${
        verified
          ? 'border-red-500/30 dark:border-red-500/25'
          : 'border-amber-500/35 dark:border-amber-500/30'
      }`}
    >
      {/* Card Header */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[var(--po-border-subtle)] bg-[var(--po-bg)]/70 px-3.5 py-2.5">
        <div className="flex flex-wrap items-center gap-2">
          <span className="inline-flex items-center gap-1.5 rounded-md border border-[var(--po-border)] bg-[var(--po-code-inline-bg)] px-2 py-0.5 font-mono text-xs font-bold text-[var(--po-code-inline-text)]">
            <Flame className="h-3.5 w-3.5 shrink-0 text-[var(--po-brand-1)]" />
            <code>{w.target_name}</code>
          </span>

          <span
            className={`inline-flex items-center rounded-md border px-2 py-0.5 font-mono text-[11px] font-semibold ${
              verified
                ? 'border-red-500/25 bg-red-500/10 text-red-700 dark:text-red-300'
                : 'border-amber-500/30 bg-amber-500/12 text-amber-800 dark:text-amber-300'
            }`}
          >
            {w.attack_id}
            {w.attack_class ? ` · ${w.attack_class}` : ''}
          </span>

          {alsoAffected.length > 0 && (
            <div className="flex flex-wrap items-center gap-1 text-[11px] text-[var(--po-text-3)]">
              <span>Also affected:</span>
              {alsoAffected.map((fn) => (
                <code
                  key={fn}
                  className="rounded border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-1.5 py-0.5 font-mono text-[10px] font-medium text-[var(--po-text-2)]"
                >
                  {fn}
                </code>
              ))}
            </div>
          )}
        </div>

        {/* Verification Status Pill */}
        {verified ? (
          <span
            className="inline-flex items-center gap-1 rounded-full border border-emerald-500/30 bg-emerald-500/12 px-2.5 py-0.5 text-[11px] font-semibold text-emerald-700 dark:text-emerald-300"
            title="Witness was independently re-executed and verified against the target"
          >
            <CheckCircle2 className="h-3.5 w-3.5" />
            Verified
          </span>
        ) : (
          <span
            className="inline-flex items-center gap-1 rounded-full border border-amber-500/35 bg-amber-500/12 px-2.5 py-0.5 text-[11px] font-semibold text-amber-800 dark:text-amber-300"
            title="Static structural/protocol heuristic (not dynamically re-executed)"
          >
            <AlertTriangle className="h-3.5 w-3.5" />
            Static Heuristic
          </span>
        )}
      </div>

      {/* Card Body */}
      <div className="space-y-3 p-3.5">
        {/* Human-readable Summary */}
        <p className="m-0 text-xs leading-relaxed text-[var(--po-text-1)]">{w.summary}</p>

        {/* Key Facts Row */}
        {hasFacts && (
          <div className="flex flex-wrap gap-2">
            {hasSecret && (
              <FactPill
                icon={KeyRound}
                label="Recovered secret"
                highlight
                value={w.recovered_secret!}
              />
            )}

            {hasAdvantage && (
              <FactPill
                icon={Gauge}
                label="Advantage"
                value={
                  hasBound
                    ? `${formatNumber(w.observed_advantage!)} (bound ≤ ${formatNumber(w.claimed_bound!)})`
                    : formatNumber(w.observed_advantage!)
                }
              />
            )}

            {hasDiagCode && (
              <FactPill icon={FileWarning} label="Diagnostic" value={diag!.code} />
            )}

            {hasSpan && (
              <FactPill
                icon={MapPin}
                label="Span"
                value={`L${span!.line}:${span!.col}`}
              />
            )}
          </div>
        )}

        {/* Collapsible Attack Trace Steps */}
        {Array.isArray(w.trace_steps) && w.trace_steps.length > 0 && (
          <div className="overflow-hidden rounded-lg border border-[var(--po-border-subtle)] bg-[var(--po-code-bg)]">
            <button
              type="button"
              onClick={() => setTraceOpen((v) => !v)}
              className="flex w-full items-center justify-between gap-2 px-3 py-2 text-left text-[11px] font-semibold text-[var(--po-text-2)] transition-colors hover:text-[var(--po-text-1)]"
              aria-expanded={traceOpen}
            >
              <span className="inline-flex items-center gap-1.5">
                {traceOpen ? (
                  <ChevronDown className="h-3.5 w-3.5 text-[var(--po-brand-1)]" />
                ) : (
                  <ChevronRight className="h-3.5 w-3.5 text-[var(--po-text-3)]" />
                )}
                <span>Attack trace</span>
                <span className="rounded bg-[var(--po-bg-mute)] px-1.5 py-0.5 font-mono text-[10px] text-[var(--po-text-3)]">
                  {w.trace_steps.length} {w.trace_steps.length === 1 ? 'step' : 'steps'}
                </span>
              </span>
              {!traceOpen && (
                <span className="hidden truncate font-mono text-[10px] font-normal text-[var(--po-text-3)] sm:inline">
                  Click to inspect steps
                </span>
              )}
            </button>

            {traceOpen && (
              <ol className="m-0 list-none space-y-1.5 border-t border-[var(--po-border-subtle)] px-3 py-2.5">
                {w.trace_steps.map((step, idx) => {
                  const isVerifiedStep = /\bVERIFIED\b/i.test(step)
                  return (
                    <li
                      key={idx}
                      className="flex items-start gap-2 font-mono text-[11px] leading-relaxed"
                    >
                      <span
                        className={`mt-0.5 inline-flex h-4 min-w-4 shrink-0 items-center justify-center rounded text-[10px] font-bold ${
                          isVerifiedStep
                            ? 'bg-emerald-500/18 text-emerald-700 dark:text-emerald-300'
                            : 'bg-[var(--po-bg-mute)] text-[var(--po-text-3)]'
                        }`}
                      >
                        {idx + 1}
                      </span>
                      <span
                        className={
                          isVerifiedStep
                            ? 'font-semibold text-emerald-700 dark:text-emerald-300'
                            : 'text-[var(--po-text-1)]'
                        }
                      >
                        {step}
                      </span>
                    </li>
                  )
                })}
              </ol>
            )}
          </div>
        )}

        {/* Per-card Suggested Fix (when not deduplicated into a shared callout) */}
        {!hideInlineRepair && repairSteps.length > 0 && (
          <SuggestedFixBox steps={repairSteps} inline />
        )}
      </div>
    </div>
  )
}

function FactPill({
  icon: Icon,
  label,
  value,
  highlight = false,
}: {
  icon: typeof KeyRound
  label: string
  value: string
  highlight?: boolean
}) {
  return (
    <div
      className={`inline-flex items-center gap-1.5 rounded-lg border px-2.5 py-1 text-[11px] ${
        highlight
          ? 'border-[var(--po-brand-1)]/35 bg-[var(--po-brand-soft)]'
          : 'border-[var(--po-border-subtle)] bg-[var(--po-bg)]'
      }`}
    >
      <Icon
        className={`h-3 w-3 shrink-0 ${
          highlight ? 'text-[var(--po-brand-1)]' : 'text-[var(--po-text-3)]'
        }`}
      />
      <span className="text-[var(--po-text-3)]">{label}:</span>
      <code
        className={`font-mono font-semibold ${
          highlight ? 'text-[var(--po-brand-1)]' : 'text-[var(--po-text-1)]'
        }`}
      >
        {value}
      </code>
    </div>
  )
}

function SuggestedFixBox({
  steps,
  inline = false,
  sharedRefs,
}: {
  steps: string[]
  inline?: boolean
  sharedRefs?: Array<{ attackId: string; targetName: string }>
}) {
  if (steps.length === 0) return null

  return (
    <div
      className={`rounded-xl border border-emerald-500/30 bg-emerald-500/8 px-3.5 py-2.5 text-xs ${
        inline ? 'rounded-lg' : ''
      }`}
    >
      <div className="flex flex-wrap items-center justify-between gap-2">
        <div className="inline-flex items-center gap-1.5 text-[11px] font-bold tracking-wide text-emerald-800 uppercase dark:text-emerald-300">
          <Wrench className="h-3.5 w-3.5" />
          <span>Suggested Fix</span>
        </div>

        {sharedRefs && sharedRefs.length > 0 && (
          <div className="flex flex-wrap items-center gap-1">
            {sharedRefs.map((ref, idx) => (
              <span
                key={`${ref.attackId}-${ref.targetName}-${idx}`}
                className="rounded border border-emerald-500/30 bg-[var(--po-bg)]/70 px-1.5 py-0.5 font-mono text-[10px] font-semibold text-emerald-800 dark:text-emerald-300"
              >
                {ref.attackId} · {ref.targetName}
              </span>
            ))}
          </div>
        )}
      </div>

      <ol className="mt-1.5 mb-0 list-none space-y-1 pl-0">
        {steps.map((tip, idx) => (
          <li
            key={idx}
            className="flex items-start gap-2 text-[12px] leading-relaxed text-[var(--po-text-1)]"
          >
            <span className="mt-0.5 font-mono text-[10px] font-bold text-emerald-700 dark:text-emerald-400">
              {idx + 1}.
            </span>
            <span>{tip}</span>
          </li>
        ))}
      </ol>
    </div>
  )
}

function EpistemicHorizonCard({
  horizon,
  cleanPass,
}: {
  horizon: EpistemicHorizonReceipt
  cleanPass: boolean
}) {
  const [checkedOpen, setCheckedOpen] = useState<boolean>(false)
  const [unmodeledOpen, setUnmodeledOpen] = useState<boolean>(cleanPass)

  const searched = Array.isArray(horizon.searched_attacks) ? horizon.searched_attacks : []
  const unmodeled = Array.isArray(horizon.unmodeled_classes) ? horizon.unmodeled_classes : []

  return (
    <div
      className={`overflow-hidden rounded-xl border ${
        cleanPass
          ? 'border-emerald-500/35 bg-emerald-500/8'
          : 'border-[var(--po-border)] bg-[var(--po-bg-soft)]'
      }`}
    >
      {/* Horizon Header */}
      <div
        className={`flex flex-wrap items-center justify-between gap-2 px-3.5 py-2.5 ${
          cleanPass
            ? 'border-b border-emerald-500/20 bg-emerald-500/10'
            : 'border-b border-[var(--po-border-subtle)] bg-[var(--po-bg)]/60'
        }`}
      >
        <div className="flex items-center gap-2">
          {cleanPass ? (
            <ShieldCheck className="h-4 w-4 shrink-0 text-emerald-600 dark:text-emerald-400" />
          ) : (
            <Compass className="h-4 w-4 shrink-0 text-[var(--po-text-3)]" />
          )}
          <span
            className={`text-xs font-bold ${
              cleanPass
                ? 'text-emerald-800 dark:text-emerald-300'
                : 'text-[var(--po-text-2)]'
            }`}
          >
            {cleanPass ? 'No Attack Found Within Model' : 'Epistemic Horizon'}
          </span>
        </div>

        <span
          className={`rounded-full px-2 py-0.5 font-mono text-[10px] font-bold ${
            cleanPass
              ? 'bg-emerald-500/18 text-emerald-800 dark:text-emerald-300'
              : 'bg-[var(--po-bg-mute)] text-[var(--po-text-2)]'
          }`}
        >
          {horizon.verdict_label}
        </span>
      </div>

      {/* Horizon Bounds & Collapsible Lists */}
      <div className="space-y-2.5 px-3.5 py-3 text-xs">
        {horizon.horizon_bounds && (
          <p className="m-0 leading-relaxed text-[var(--po-text-2)]">
            {horizon.horizon_bounds}
          </p>
        )}

        <div className="flex flex-wrap gap-2">
          {searched.length > 0 && (
            <button
              type="button"
              onClick={() => setCheckedOpen((v) => !v)}
              aria-expanded={checkedOpen}
              className="inline-flex items-center gap-1.5 rounded-lg border border-[var(--po-border)] bg-[var(--po-bg)] px-2.5 py-1 text-[11px] font-semibold text-[var(--po-text-2)] transition-colors hover:border-[var(--po-brand-1)]/50 hover:text-[var(--po-text-1)]"
            >
              {checkedOpen ? (
                <ChevronDown className="h-3.5 w-3.5 text-[var(--po-brand-1)]" />
              ) : (
                <ChevronRight className="h-3.5 w-3.5 text-[var(--po-text-3)]" />
              )}
              <ListChecks className="h-3.5 w-3.5 text-emerald-600 dark:text-emerald-400" />
              <span>Checked attack classes ({searched.length})</span>
            </button>
          )}

          {unmodeled.length > 0 && (
            <button
              type="button"
              onClick={() => setUnmodeledOpen((v) => !v)}
              aria-expanded={unmodeledOpen}
              className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/30 bg-amber-500/8 px-2.5 py-1 text-[11px] font-semibold text-amber-800 transition-colors hover:bg-amber-500/15 dark:text-amber-300"
            >
              {unmodeledOpen ? (
                <ChevronDown className="h-3.5 w-3.5" />
              ) : (
                <ChevronRight className="h-3.5 w-3.5" />
              )}
              <EyeOff className="h-3.5 w-3.5" />
              <span>Unmodeled classes (not ruled out · {unmodeled.length})</span>
            </button>
          )}
        </div>

        {/* Checked Attack Classes Pills */}
        {checkedOpen && searched.length > 0 && (
          <div className="rounded-lg border border-[var(--po-border-subtle)] bg-[var(--po-bg)] p-2.5">
            <div className="mb-1.5 text-[10px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
              Checked within L1 horizon
            </div>
            <div className="flex flex-wrap gap-1.5">
              {searched.map((item, idx) => {
                const parsed = splitAttackLabel(item)
                return (
                  <span
                    key={idx}
                    className="inline-flex items-center gap-1 rounded-md border border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] px-2 py-0.5 text-[11px] text-[var(--po-text-2)]"
                  >
                    {parsed.code && (
                      <code className="font-mono text-[10px] font-bold text-[var(--po-brand-1)]">
                        {parsed.code}
                      </code>
                    )}
                    <span>{parsed.desc}</span>
                  </span>
                )
              })}
            </div>
          </div>
        )}

        {/* Unmodeled Classes List */}
        {unmodeledOpen && unmodeled.length > 0 && (
          <div className="rounded-lg border border-amber-500/25 bg-amber-500/6 p-2.5">
            <div className="mb-1.5 text-[10px] font-bold tracking-wider text-amber-800 uppercase dark:text-amber-300">
              Unmodeled classes (not ruled out by bounded L1 falsification)
            </div>
            <ul className="m-0 list-none space-y-1 pl-0">
              {unmodeled.map((cls, idx) => (
                <li
                  key={idx}
                  className="flex items-start gap-2 text-[11px] leading-relaxed text-[var(--po-text-2)]"
                >
                  <span className="mt-1.5 h-1.5 w-1.5 shrink-0 rounded-full bg-amber-500/70" />
                  <span>{cls}</span>
                </li>
              ))}
            </ul>
          </div>
        )}
      </div>
    </div>
  )
}
