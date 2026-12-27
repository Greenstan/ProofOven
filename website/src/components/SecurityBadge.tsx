import {
  AlertTriangle,
  Atom,
  BookOpen,
  Flame,
  ShieldCheck,
  Sparkles,
} from 'lucide-react'
import type { SecurityStatusKind } from '~/lib/docs-types'

const STATUS_STYLES: Record<
  SecurityStatusKind,
  {
    label: string
    classes: string
    Icon: typeof ShieldCheck
  }
> = {
  SECURE: {
    label: 'SECURE',
    classes:
      'bg-emerald-500/12 text-emerald-700 dark:text-emerald-300 border-emerald-500/30',
    Icon: ShieldCheck,
  },
  'STANDARDIZED PQC': {
    label: 'STANDARDIZED PQC',
    classes:
      'bg-teal-500/12 text-teal-700 dark:text-teal-300 border-teal-500/30',
    Icon: Sparkles,
  },
  LEGACY: {
    label: 'LEGACY (DEPRECATED)',
    classes:
      'bg-amber-500/14 text-amber-800 dark:text-amber-300 border-amber-500/35',
    Icon: AlertTriangle,
  },
  BROKEN: {
    label: 'BROKEN',
    classes:
      'bg-red-500/12 text-red-700 dark:text-red-300 border-red-500/35',
    Icon: Flame,
  },
  TOY: {
    label: 'TOY (EDUCATIONAL)',
    classes:
      'bg-rose-500/12 text-rose-700 dark:text-rose-300 border-rose-500/30',
    Icon: BookOpen,
  },
  THEORETICAL: {
    label: 'THEORETICAL (INTERFACE)',
    classes:
      'bg-violet-500/12 text-violet-700 dark:text-violet-300 border-violet-500/30',
    Icon: Atom,
  },
}

export function SecurityBadge({
  status,
  compact = false,
}: {
  status: SecurityStatusKind
  compact?: boolean
}) {
  const cfg = STATUS_STYLES[status]
  const Icon = cfg.Icon
  return (
    <span
      className={`inline-flex items-center gap-1.5 rounded-full border font-semibold tracking-wide whitespace-nowrap ${
        compact ? 'px-2 py-0.5 text-[11px]' : 'px-2.5 py-1 text-xs'
      } ${cfg.classes}`}
    >
      <Icon className={compact ? 'h-3 w-3 shrink-0' : 'h-3.5 w-3.5 shrink-0'} />
      {cfg.label}
    </span>
  )
}
