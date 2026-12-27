import { createFileRoute } from '@tanstack/react-router'
import { docsBundle } from 'virtual:proofoven-docs'
import { DocRenderer } from '~/components/DocRenderer'
import { DocsLayout } from '~/components/DocsLayout'

export const Route = createFileRoute('/quickstart')({
  head: () => ({
    meta: [{ title: '5-Minute Quickstart | ProofOven Docs' }],
  }),
  component: QuickstartPage,
})

function QuickstartPage() {
  const doc = docsBundle.docsByRoute['/quickstart']
  return (
    <DocsLayout doc={doc}>
      <DocRenderer blocks={doc.blocks} />
    </DocsLayout>
  )
}
