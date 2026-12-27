import { useEffect, useMemo, useState } from 'react'
import {
  createColumnHelper,
  flexRender,
  getCoreRowModel,
  getSortedRowModel,
  type SortingState,
  useReactTable,
} from '@tanstack/react-table'
import { AlertTriangle, ArrowUpDown, Flame, Search, XCircle } from 'lucide-react'
import type { DiagnosticRow } from '~/lib/docs-types'

const columnHelper = createColumnHelper<DiagnosticRow>()

export function DiagnosticsTable({
  rows,
  initialQuery = '',
}: {
  rows: DiagnosticRow[]
  initialQuery?: string
}) {
  const [query, setQuery] = useState(initialQuery)
  const [kindFilter, setKindFilter] = useState<'all' | 'error' | 'warning' | 'break'>('all')
  const [sorting, setSorting] = useState<SortingState>([])

  useEffect(() => {
    if (initialQuery) setQuery(initialQuery)
  }, [initialQuery])

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase()
    return rows.filter((r) => {
      if (kindFilter !== 'all' && r.kind !== kindFilter) return false
      if (!q) return true
      return (
        r.code.toLowerCase().includes(q) ||
        r.category.toLowerCase().includes(q) ||
        r.severityOrPillar.toLowerCase().includes(q) ||
        r.meaning.toLowerCase().includes(q) ||
        r.fix.toLowerCase().includes(q)
      )
    })
  }, [rows, query, kindFilter])

  const columns = useMemo(
    () => [
      columnHelper.accessor('code', {
        header: 'Code',
        cell: (info) => {
          const row = info.row.original
          const pillStyle =
            row.kind === 'warning'
              ? 'border-amber-500/35 bg-amber-500/12 text-amber-800 dark:text-amber-300'
              : row.kind === 'break'
                ? 'border-red-500/40 bg-red-500/14 text-red-700 dark:text-red-300'
                : 'border-rose-500/30 bg-rose-500/10 text-rose-700 dark:text-rose-300'
          const Icon =
            row.kind === 'warning'
              ? AlertTriangle
              : row.kind === 'break'
                ? Flame
                : XCircle
          return (
            <div className="min-w-[190px]">
              <span
                className={`inline-flex items-center gap-1.5 rounded-md border px-2 py-0.5 font-mono text-xs font-semibold ${pillStyle}`}
              >
                <Icon className="h-3 w-3 shrink-0" />
                {info.getValue()}
              </span>
              <div className="mt-1 text-[11px] text-[var(--po-text-3)]">
                {row.severityOrPillar}
              </div>
            </div>
          )
        },
      }),
      columnHelper.accessor('meaning', {
        header: 'Meaning & Typical Trigger',
        cell: (info) => (
          <div
            className="text-xs leading-relaxed text-[var(--po-text-2)] [&_code]:rounded [&_code]:bg-[var(--po-code-inline-bg)] [&_code]:px-1 [&_code]:py-0.5 [&_code]:text-[0.88em] [&_code]:text-[var(--po-code-inline-text)] [&_strong]:text-[var(--po-text-1)]"
            dangerouslySetInnerHTML={{ __html: info.row.original.meaningHtml }}
          />
        ),
      }),
      columnHelper.accessor('fix', {
        header: 'Recommended Fix',
        cell: (info) => (
          <div
            className="text-xs leading-relaxed text-[var(--po-text-2)] [&_a]:text-[var(--po-brand-1)] [&_code]:rounded [&_code]:bg-[var(--po-code-inline-bg)] [&_code]:px-1 [&_code]:py-0.5 [&_code]:text-[0.88em] [&_code]:text-[var(--po-code-inline-text)]"
            dangerouslySetInnerHTML={{ __html: info.row.original.fixHtml }}
          />
        ),
      }),
    ],
    [],
  )

  const table = useReactTable({
    data: filtered,
    columns,
    state: { sorting },
    onSortingChange: setSorting,
    getCoreRowModel: getCoreRowModel(),
    getSortedRowModel: getSortedRowModel(),
  })

  return (
    <div className="my-6 space-y-4">
      <div className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-3.5">
        <div className="flex flex-col gap-3 sm:flex-row sm:items-center sm:justify-between">
          <div className="relative flex-1">
            <Search className="pointer-events-none absolute top-1/2 left-3 h-4 w-4 -translate-y-1/2 text-[var(--po-text-3)]" />
            <input
              type="text"
              value={query}
              onChange={(e) => setQuery(e.target.value)}
              placeholder="Search diagnostic codes (E_ADEQ_*, W_BROKEN_PRIMITIVE, BRK-19, Frozen Heart)..."
              className="w-full rounded-lg border border-[var(--po-border)] bg-[var(--po-bg)] py-2 pr-3 pl-9 text-sm text-[var(--po-text-1)] placeholder:text-[var(--po-text-3)] focus:border-[var(--po-brand-1)] focus:outline-none"
            />
          </div>

          <div className="flex flex-wrap items-center gap-1.5">
            {(
              [
                { id: 'all', label: 'All' },
                { id: 'error', label: 'Errors (E_*)' },
                { id: 'warning', label: 'Warnings (W_*)' },
                { id: 'break', label: 'Breaks (BRK-*)' },
              ] as const
            ).map((opt) => (
              <button
                key={opt.id}
                type="button"
                onClick={() => setKindFilter(opt.id)}
                className={`rounded-full border px-2.5 py-1 text-xs font-medium transition-colors ${
                  kindFilter === opt.id
                    ? 'border-[var(--po-brand-1)] bg-[var(--po-brand-1)] text-white dark:text-[#1b1b1f]'
                    : 'border-[var(--po-border)] bg-[var(--po-bg)] text-[var(--po-text-2)] hover:border-[var(--po-brand-1)]/40'
                }`}
              >
                {opt.label}
              </button>
            ))}
          </div>
        </div>
      </div>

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
                    <button
                      type="button"
                      onClick={header.column.getToggleSortingHandler()}
                      className="inline-flex items-center gap-1 font-bold tracking-wider uppercase hover:text-[var(--po-text-1)]"
                    >
                      {flexRender(header.column.columnDef.header, header.getContext())}
                      <ArrowUpDown className="h-3 w-3 opacity-60" />
                    </button>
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
                  No diagnostics match &ldquo;{query}&rdquo;.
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
    </div>
  )
}
