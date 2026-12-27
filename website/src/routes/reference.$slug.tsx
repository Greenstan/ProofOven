import { createFileRoute, notFound } from '@tanstack/react-router'
import { docsBundle } from 'virtual:proofoven-docs'
import { DiagnosticsTable } from '~/components/DiagnosticsTable'
import { DocRenderer } from '~/components/DocRenderer'
import { DocsLayout } from '~/components/DocsLayout'

export const Route = createFileRoute('/reference/$slug')({
  validateSearch: (search: Record<string, unknown>): { q?: string } => ({
    q: typeof search.q === 'string' && search.q ? search.q : undefined,
  }),
  loader: ({ params }) => {
    const doc = docsBundle.docsByRoute[`/reference/${params.slug}`]
    if (!doc) throw notFound()
    return doc
  },
  head: ({ loaderData }) => ({
    meta: [
      {
        title: loaderData
          ? `${loaderData.title} — ProofOven Reference`
          : 'Reference — ProofOven Docs',
      },
    ],
  }),
  component: ReferenceDocPage,
})

function ReferenceDocPage() {
  const doc = Route.useLoaderData()
  const { q } = Route.useSearch()
  const isDiagnostics = doc.slug === 'diagnostics'

  if (isDiagnostics) {
    const furtherReadingBlocks = doc.blocks.filter(
      (b) => b.type === 'further-reading',
    )
    return (
      <DocsLayout doc={doc} wide>
        <p className="mb-2 text-[0.98rem] text-[var(--po-text-2)]">
          ProofOven emits structured, machine-readable diagnostics across CLI cards,{' '}
          <code>--format json</code>, <code>--format sarif</code>, and{' '}
          <code>oven lsp</code>. Filter or sort every error (<code>E_*</code>),
          warning (<code>W_*</code>), and verified cryptanalysis break (
          <code>BRK-*</code>) below.
        </p>
        <DiagnosticsTable rows={docsBundle.diagnostics} initialQuery={q} />
        <DocRenderer blocks={furtherReadingBlocks} />
      </DocsLayout>
    )
  }

  return (
    <DocsLayout doc={doc}>
      <DocRenderer blocks={doc.blocks} />
    </DocsLayout>
  )
}
