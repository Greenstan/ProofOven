import { createFileRoute } from '@tanstack/react-router'
import { docsBundle } from 'virtual:proofoven-docs'
import { DocRenderer } from '~/components/DocRenderer'
import { DocsLayout } from '~/components/DocsLayout'
import { SecurityMatrixTable } from '~/components/SecurityMatrixTable'

export const Route = createFileRoute('/stdlib/')({
  head: () => ({
    meta: [{ title: 'Standard Library & Master Security Matrix | ProofOven Docs' }],
  }),
  component: StdlibIndexPage,
})

function StdlibIndexPage() {
  const doc = docsBundle.docsByRoute['/stdlib']
  // Keep intro paragraph + legend + import map, replacing the raw markdown matrix table with TanStack Table
  const blocksWithoutStaticMatrix = doc.blocks.map((block) => {
    if (block.type !== 'html') return block
    const cleaned = block.html.replace(
      /<div class="po-table-wrap"><table class="po-md-table">[\s\S]*?<\/table><\/div>/,
      '',
    )
    return { ...block, html: cleaned }
  })

  return (
    <DocsLayout doc={doc} wide>
      <p className="mb-2 text-[0.98rem] text-[var(--po-text-2)]">
        Every primitive, utility, and protocol in ProofOven&apos;s standard library
        carries a <strong>Security &amp; Industry Profile Card</strong>{' '}
        (status, hardness assumptions, classical and quantum bit-security,
        industry standards, known attacks, ProofOven diagnostics, and replacements) plus{' '}
        <strong>Further Reading</strong> links.
      </p>

      <SecurityMatrixTable rows={docsBundle.securityMatrix} />

      <DocRenderer blocks={blocksWithoutStaticMatrix.slice(1)} />
    </DocsLayout>
  )
}
