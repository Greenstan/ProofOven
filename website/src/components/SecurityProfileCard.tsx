import { useState } from 'react'
import {
  AlertOctagon,
  ArrowRightCircle,
  Code2,
  Cpu,
  KeyRound,
  Landmark,
  Radar,
  ShieldAlert,
  ShieldCheck,
} from 'lucide-react'
import { docsBundle } from 'virtual:proofoven-docs'
import type { SecurityProfileData } from '~/lib/docs-types'
import { SecurityBadge } from './SecurityBadge'
import { StdlibImplModal } from './StdlibImplModal'

const BORDER_ACCENT: Record<SecurityProfileData['status'], string> = {
  SECURE: 'border-emerald-500/25',
  'STANDARDIZED PQC': 'border-teal-500/30',
  LEGACY: 'border-amber-500/35',
  BROKEN: 'border-red-500/35',
  TOY: 'border-rose-500/30',
  THEORETICAL: 'border-violet-500/25',
}

export function SecurityProfileCard({ data }: { data: SecurityProfileData }) {
  const [showImpl, setShowImpl] = useState(false)
  const impl = data.implId ? docsBundle.stdlibImplementations[data.implId] : undefined
  const isOven = impl?.layer === 'oven-l1'

  return (
    <>
      <div
        className={`my-5 overflow-hidden rounded-xl border bg-[var(--po-bg-soft)] shadow-xs ${BORDER_ACCENT[data.status]}`}
      >
        {/* Top Status & Bit-Security Banner */}
        <div className="flex flex-wrap items-center justify-between gap-2.5 border-b border-[var(--po-border)] bg-[var(--po-bg)]/80 px-4 py-3">
          <div className="flex flex-wrap items-center gap-2">
            <SecurityBadge status={data.status} />
            {data.statusNote && (
              <span className="text-xs text-[var(--po-text-2)]">
                {data.statusNote}
              </span>
            )}
          </div>

          <div className="flex flex-wrap items-center gap-1.5">
            {data.quantumStatus === 'vulnerable' ? (
              <span className="inline-flex items-center gap-1 rounded-md border border-red-500/30 bg-red-500/10 px-2 py-0.5 text-[11px] font-medium text-red-700 dark:text-red-300">
                <ShieldAlert className="h-3 w-3" />
                Quantum-Vulnerable
              </span>
            ) : data.quantumStatus === 'hybrid' ? (
              <span className="inline-flex items-center gap-1 rounded-md border border-amber-500/35 bg-amber-500/12 px-2 py-0.5 text-[11px] font-medium text-amber-800 dark:text-amber-300">
                <ShieldCheck className="h-3 w-3" />
                PQ Option Available
              </span>
            ) : data.quantumStatus === 'safe' ? (
              <span className="inline-flex items-center gap-1 rounded-md border border-teal-500/30 bg-teal-500/10 px-2 py-0.5 text-[11px] font-medium text-teal-700 dark:text-teal-300">
                <ShieldCheck className="h-3 w-3" />
                Post-Quantum Resistant
              </span>
            ) : null}

            {impl && (
              <button
                type="button"
                onClick={() => setShowImpl(true)}
                className={`inline-flex cursor-pointer items-center gap-1.5 rounded-md border px-2.5 py-0.5 text-[11px] font-semibold transition-colors ${
                  isOven
                    ? 'border-emerald-500/40 bg-emerald-500/10 text-emerald-700 hover:border-emerald-500/65 hover:bg-emerald-500/20 dark:text-emerald-300'
                    : 'border-amber-500/40 bg-amber-500/10 text-amber-800 hover:border-amber-500/65 hover:bg-amber-500/20 dark:text-amber-300'
                }`}
                title={`View ${impl.layerLabel} source (${impl.repoPath})`}
              >
                <Code2 className="h-3 w-3" />
                <span>View Implementation ({isOven ? '.oven' : 'Rust'})</span>
              </button>
            )}
          </div>
        </div>

      {/* Concrete Security Highlight Strip */}
      <div className="flex items-start gap-2.5 border-b border-[var(--po-border-subtle)] bg-[var(--po-bg-mute)]/55 px-4 py-2.5 text-[0.86rem]">
        <Cpu className="mt-0.5 h-4 w-4 shrink-0 text-[var(--po-brand-1)]" />
        <div>
          <span className="mr-1.5 text-xs font-semibold tracking-wider text-[var(--po-text-3)] uppercase">
            Concrete Security:
          </span>
          <span
            className="text-[var(--po-text-1)] [&_code]:rounded [&_code]:bg-[var(--po-code-inline-bg)] [&_code]:px-1 [&_code]:py-0.5 [&_code]:text-[0.82em] [&_code]:text-[var(--po-code-inline-text)]"
            dangerouslySetInnerHTML={{ __html: data.concreteSecurityHtml }}
          />
        </div>
      </div>

      {/* Structured 2-Column Metadata Grid */}
      <div className="grid grid-cols-1 gap-px bg-[var(--po-border-subtle)] md:grid-cols-2">
        <ProfileCell
          icon={KeyRound}
          label="Required Assumptions"
          html={data.assumptionsHtml}
        />
        <ProfileCell
          icon={Landmark}
          label="Standards & Industry Use"
          html={data.standardsHtml}
        />
        <ProfileCell
          icon={AlertOctagon}
          label="Known Attacks & Pitfalls"
          html={data.attacksHtml}
          tone={data.status === 'BROKEN' || data.status === 'LEGACY' ? 'warn' : 'default'}
        />
        <ProfileCell
          icon={Radar}
          label="ProofOven Detection"
          html={data.detectionHtml}
        />
      </div>

      {/* Recommended Replacement Footer */}
      <div className="flex items-start gap-2.5 border-t border-[var(--po-border-subtle)] bg-[var(--po-bg)]/60 px-4 py-2.5 text-[0.86rem]">
        <ArrowRightCircle className="mt-0.5 h-4 w-4 shrink-0 text-[var(--po-brand-1)]" />
        <div>
          <span className="mr-1.5 text-xs font-semibold tracking-wider text-[var(--po-text-3)] uppercase">
            Guidance / Replacement:
          </span>
          <span
            className="text-[var(--po-text-2)] [&_a]:text-[var(--po-brand-1)] [&_code]:rounded [&_code]:bg-[var(--po-code-inline-bg)] [&_code]:px-1 [&_code]:py-0.5 [&_code]:text-[0.82em] [&_code]:text-[var(--po-code-inline-text)]"
            dangerouslySetInnerHTML={{ __html: data.replacementHtml }}
          />
        </div>
      </div>
      </div>

      <StdlibImplModal
        impl={showImpl && impl ? impl : null}
        onClose={() => setShowImpl(false)}
      />
    </>
  )
}

function ProfileCell({
  icon: Icon,
  label,
  html,
  tone = 'default',
}: {
  icon: typeof KeyRound
  label: string
  html: string
  tone?: 'default' | 'warn'
}) {
  return (
    <div className="bg-[var(--po-bg-soft)] px-4 py-3">
      <div className="mb-1 flex items-center gap-1.5 text-[11px] font-semibold tracking-wider text-[var(--po-text-3)] uppercase">
        <Icon
          className={`h-3.5 w-3.5 ${
            tone === 'warn' ? 'text-amber-600 dark:text-amber-400' : 'text-[var(--po-brand-1)]'
          }`}
        />
        {label}
      </div>
      <div
        className="text-[0.855rem] leading-relaxed text-[var(--po-text-2)] [&_a]:font-medium [&_a]:text-[var(--po-brand-1)] [&_code]:rounded [&_code]:bg-[var(--po-code-inline-bg)] [&_code]:px-1 [&_code]:py-0.5 [&_code]:text-[0.82em] [&_code]:text-[var(--po-code-inline-text)] [&_strong]:text-[var(--po-text-1)]"
        dangerouslySetInnerHTML={{ __html: html }}
      />
    </div>
  )
}
