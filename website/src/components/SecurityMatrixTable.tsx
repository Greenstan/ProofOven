import { useMemo, useState } from 'react'
import { Link } from '@tanstack/react-router'
import {
  createColumnHelper,
  flexRender,
  getCoreRowModel,
  getSortedRowModel,
  type SortingState,
  useReactTable,
} from '@tanstack/react-table'
import { ArrowUpDown, Code2, Search, ShieldCheck, ShieldOff } from 'lucide-react'
import { docsBundle } from 'virtual:proofoven-docs'
import type {
  ImplLayer,
  SecurityMatrixRow,
  SecurityStatusKind,
  StdlibImplementation,
} from '~/lib/docs-types'
import { SecurityBadge } from './SecurityBadge'
import { StdlibImplModal } from './StdlibImplModal'

const STATUS_FILTERS: Array<{ label: string; value: SecurityStatusKind | 'ALL' }> = [
  { label: 'All', value: 'ALL' },
  { label: 'Secure', value: 'SECURE' },
  { label: 'Standardized PQC', value: 'STANDARDIZED PQC' },
  { label: 'Legacy', value: 'LEGACY' },
  { label: 'Broken', value: 'BROKEN' },
  { label: 'Toy', value: 'TOY' },
  { label: 'Theoretical', value: 'THEORETICAL' },
]

const columnHelper = createColumnHelper<SecurityMatrixRow>()

export function SecurityMatrixTable({ rows }: { rows: SecurityMatrixRow[] }) {
  const [query, setQuery] = useState('')
  const [statusFilter, setStatusFilter] = useState<SecurityStatusKind | 'ALL'>('ALL')
  const [layerFilter, setLayerFilter] = useState<ImplLayer | 'ALL'>('ALL')
  const [quantumSafeOnly, setQuantumSafeOnly] = useState(false)
  const [sorting, setSorting] = useState<SortingState>([])
  const [activeImpl, setActiveImpl] = useState<StdlibImplementation | null>(null)

  const implementations = docsBundle.stdlibImplementations

  const layerCounts = useMemo(() => {
    let ovenL1 = 0
    let rustL0 = 0
    for (const r of rows) {
      if (r.implLayer === 'oven-l1') ovenL1++
      else if (r.implLayer === 'rust-l0') rustL0++
    }
    return { ovenL1, rustL0 }
  }, [rows])

  const filteredData = useMemo(() => {
    const q = query.trim().toLowerCase()
    return rows.filter((row) => {
      if (statusFilter !== 'ALL' && row.status !== statusFilter) return false
      if (layerFilter !== 'ALL' && row.implLayer !== layerFilter) return false
      if (quantumSafeOnly && !row.quantumSafe) return false
      if (!q) return true
      return (
        row.primitive.toLowerCase().includes(q) ||
        row.importPath.toLowerCase().includes(q) ||
        row.assumptions.toLowerCase().includes(q) ||
        row.standards.toLowerCase().includes(q) ||
        row.securityBits.toLowerCase().includes(q)
      )
    })
  }, [rows, query, statusFilter, layerFilter, quantumSafeOnly])

  const columns = useMemo(
    () => [
      columnHelper.accessor('primitive', {
        header: 'Primitive / Module',
        cell: (info) => {
          const row = info.row.original
          return (
            <div className="min-w-[175px]">
              <Link
                to={row.guideRoute as any}
                className="font-semibold text-[var(--po-text-1)] no-underline hover:text-[var(--po-brand-1)]"
              >
                {row.primitive}
              </Link>
              <div className="mt-0.5 font-mono text-[11px] text-[var(--po-text-3)]">
                {row.importPath}
              </div>
            </div>
          )
        },
      }),
      columnHelper.accessor('status', {
        header: 'Status',
        cell: (info) => <SecurityBadge status={info.getValue()} compact />,
      }),
      columnHelper.accessor('securityBits', {
        header: 'Classical / Quantum',
        cell: (info) => {
          const row = info.row.original
          return (
            <div className="min-w-[165px] text-xs leading-snug text-[var(--po-text-2)]">
              <div>{info.getValue()}</div>
              <div className="mt-1">
                {row.quantumSafe ? (
                  <span className="inline-flex items-center gap-1 text-[11px] font-medium text-teal-700 dark:text-teal-300">
                    <ShieldCheck className="h-3 w-3" /> Quantum-safe
                  </span>
                ) : (
                  <span className="inline-flex items-center gap-1 text-[11px] font-medium text-red-600 dark:text-red-400">
                    <ShieldOff className="h-3 w-3" /> Not quantum-safe
                  </span>
                )}
              </div>
            </div>
          )
        },
      }),
      columnHelper.accessor('assumptions', {
        header: 'Assumptions',
        cell: (info) => (
          <span className="text-xs leading-snug text-[var(--po-text-2)]">
            {info.getValue()}
          </span>
        ),
      }),
      columnHelper.accessor('standards', {
        header: 'Standards / Use',
        cell: (info) => (
          <span className="text-xs leading-snug text-[var(--po-text-2)]">
            {info.getValue()}
          </span>
        ),
      }),
      columnHelper.accessor('implLayer', {
        header: 'Implementation',
        cell: (info) => {
          const row = info.row.original
          const impl = row.implId ? implementations[row.implId] : undefined
          if (!impl) {
            return (
              <span className="font-mono text-[11px] text-[var(--po-text-3)]">
                Spec / Model
              </span>
            )
          }
          const isOven = impl.layer === 'oven-l1'
          return (
            <button
              type="button"
              onClick={() => setActiveImpl(impl)}
              className={`inline-flex cursor-pointer items-center gap-1 rounded-md border px-2 py-1 font-mono text-[11px] font-semibold whitespace-nowrap transition-colors ${
                isOven
                  ? 'border-emerald-500/35 bg-emerald-500/10 text-emerald-700 hover:border-emerald-500/60 hover:bg-emerald-500/20 dark:text-emerald-300'
                  : 'border-amber-500/35 bg-amber-500/10 text-amber-800 hover:border-amber-500/60 hover:bg-amber-500/20 dark:text-amber-300'
              }`}
              title={`Inspect ${impl.title} (${impl.repoPath})`}
            >
              <Code2 className="h-3 w-3 shrink-0" />
              <span>{isOven ? '.oven' : 'Rust'}</span>
            </button>
          )
        },
      }),
      columnHelper.accessor('guideRoute', {
        header: 'Guide',
        enableSorting: false,
        cell: (info) => (
          <Link
            to={info.getValue() as any}
            className="inline-flex items-center rounded-md border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2.5 py-1 text-xs font-medium whitespace-nowrap text-[var(--po-brand-1)] no-underline transition-colors hover:border-[var(--po-brand-1)]/50 hover:bg-[var(--po-brand-soft)]"
          >
            Docs →
          </Link>
        ),
      }),
    ],
    [implementations],
  )

  const table = useReactTable({
    data: filteredData,
    columns,
    state: { sorting },
    onSortingChange: setSorting,
    getCoreRowModel: getCoreRowModel(),
    getSortedRowModel: getSortedRowModel(),
  })

  return (
    <div className="my-6 space-y-4">
      {/* Controls Bar */}
      <div className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-3.5">
        <div className="flex flex-col gap-3 sm:flex-row sm:items-center sm:justify-between">
          <div className="relative flex-1">
            <Search className="pointer-events-none absolute top-1/2 left-3 h-4 w-4 -translate-y-1/2 text-[var(--po-text-3)]" />
            <input
              type="text"
              value={query}
              onChange={(e) => setQuery(e.target.value)}
              placeholder="Filter primitives, assumptions (DDH, MLWE), standards (FIPS 203, RFC 8439)..."
              className="w-full rounded-lg border border-[var(--po-border)] bg-[var(--po-bg)] py-2 pr-3 pl-9 text-sm text-[var(--po-text-1)] placeholder:text-[var(--po-text-3)] focus:border-[var(--po-brand-1)] focus:outline-none"
            />
          </div>

          <div className="flex flex-wrap items-center gap-1.5">
            <button
              type="button"
              onClick={() =>
                setLayerFilter((prev) => (prev === 'oven-l1' ? 'ALL' : 'oven-l1'))
              }
              className={`inline-flex shrink-0 cursor-pointer items-center gap-1.5 rounded-lg border px-2.5 py-2 text-xs font-semibold transition-colors ${
                layerFilter === 'oven-l1'
                  ? 'border-emerald-500/45 bg-emerald-500/15 text-emerald-700 dark:text-emerald-300'
                  : 'border-[var(--po-border)] bg-[var(--po-bg)] text-[var(--po-text-2)] hover:border-emerald-500/40'
              }`}
              title="Filter to Layer-1 self-hosted .oven implementations"
            >
              <Code2 className="h-3.5 w-3.5" />
              <span>.oven L1</span>
              <span className="rounded-full bg-[var(--po-bg-mute)] px-1.5 text-[10px] text-[var(--po-text-3)]">
                {layerCounts.ovenL1}
              </span>
            </button>

            <button
              type="button"
              onClick={() =>
                setLayerFilter((prev) => (prev === 'rust-l0' ? 'ALL' : 'rust-l0'))
              }
              className={`inline-flex shrink-0 cursor-pointer items-center gap-1.5 rounded-lg border px-2.5 py-2 text-xs font-semibold transition-colors ${
                layerFilter === 'rust-l0'
                  ? 'border-amber-500/45 bg-amber-500/15 text-amber-800 dark:text-amber-300'
                  : 'border-[var(--po-border)] bg-[var(--po-bg)] text-[var(--po-text-2)] hover:border-amber-500/40'
              }`}
              title="Filter to Layer-0 safe Rust kernel implementations"
            >
              <Code2 className="h-3.5 w-3.5" />
              <span>Rust L0</span>
              <span className="rounded-full bg-[var(--po-bg-mute)] px-1.5 text-[10px] text-[var(--po-text-3)]">
                {layerCounts.rustL0}
              </span>
            </button>

            <button
              type="button"
              onClick={() => setQuantumSafeOnly((v) => !v)}
              className={`inline-flex shrink-0 cursor-pointer items-center gap-1.5 rounded-lg border px-3 py-2 text-xs font-semibold transition-colors ${
                quantumSafeOnly
                  ? 'border-teal-500/40 bg-teal-500/15 text-teal-700 dark:text-teal-300'
                  : 'border-[var(--po-border)] bg-[var(--po-bg)] text-[var(--po-text-2)] hover:border-[var(--po-brand-1)]/40'
              }`}
            >
              <ShieldCheck className="h-3.5 w-3.5" />
              Quantum-Safe Only
            </button>
          </div>
        </div>

        {/* Status Filter Pills */}
        <div className="mt-3 flex flex-wrap items-center gap-1.5">
          {STATUS_FILTERS.map((f) => {
            const active = statusFilter === f.value
            const count =
              f.value === 'ALL'
                ? rows.length
                : rows.filter((r) => r.status === f.value).length
            return (
              <button
                key={f.value}
                type="button"
                onClick={() => setStatusFilter(f.value)}
                className={`inline-flex items-center gap-1.5 rounded-full border px-2.5 py-1 text-xs font-medium transition-colors ${
                  active
                    ? 'border-[var(--po-brand-1)] bg-[var(--po-brand-1)] text-white dark:text-[#1b1b1f]'
                    : 'border-[var(--po-border)] bg-[var(--po-bg)] text-[var(--po-text-2)] hover:border-[var(--po-brand-1)]/40 hover:text-[var(--po-text-1)]'
                }`}
              >
                <span>{f.label}</span>
                <span
                  className={`rounded-full px-1.5 text-[10px] ${
                    active ? 'bg-black/15' : 'bg-[var(--po-bg-mute)] text-[var(--po-text-3)]'
                  }`}
                >
                  {count}
                </span>
              </button>
            )
          })}
          <span className="ml-auto text-xs text-[var(--po-text-3)]">
            Showing <strong className="text-[var(--po-text-1)]">{filteredData.length}</strong> of{' '}
            {rows.length} primitives
          </span>
        </div>
      </div>

      {/* TanStack Table */}
      <div className="overflow-x-auto rounded-xl border border-[var(--po-border)] bg-[var(--po-bg)]">
        <table className="w-full border-collapse text-left text-sm">
          <thead>
            {table.getHeaderGroups().map((hg) => (
              <tr
                key={hg.id}
                className="border-b border-[var(--po-border)] bg-[var(--po-bg-soft)]"
              >
                {hg.headers.map((header) => (
                  <th
                    key={header.id}
                    className="px-3.5 py-2.5 text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase"
                  >
                    {header.column.getCanSort() ? (
                      <button
                        type="button"
                        onClick={header.column.getToggleSortingHandler()}
                        className="inline-flex items-center gap-1 text-left font-bold tracking-wider uppercase hover:text-[var(--po-text-1)]"
                      >
                        {flexRender(header.column.columnDef.header, header.getContext())}
                        <ArrowUpDown className="h-3 w-3 opacity-60" />
                      </button>
                    ) : (
                      flexRender(header.column.columnDef.header, header.getContext())
                    )}
                  </th>
                ))}
              </tr>
            ))}
          </thead>
          <tbody>
            {table.getRowModel().rows.length === 0 ? (
              <tr>
                <td
                  colSpan={columns.length}
                  className="px-4 py-8 text-center text-sm text-[var(--po-text-3)]"
                >
                  No primitives match your current filters.
                </td>
              </tr>
            ) : (
              table.getRowModel().rows.map((row) => (
                <tr
                  key={row.id}
                  className="border-b border-[var(--po-border-subtle)] transition-colors last:border-b-0 hover:bg-[var(--po-bg-soft)]"
                >
                  {row.getVisibleCells().map((cell) => (
                    <td key={cell.id} className="px-3.5 py-3 align-top">
                      {flexRender(cell.column.columnDef.cell, cell.getContext())}
                    </td>
                  ))}
                </tr>
              ))
            )}
          </tbody>
        </table>
      </div>

      <StdlibImplModal impl={activeImpl} onClose={() => setActiveImpl(null)} />
    </div>
  )
}
