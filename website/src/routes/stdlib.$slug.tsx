import { createFileRoute, notFound } from '@tanstack/react-router'
import { docsBundle } from 'virtual:proofoven-docs'
import { DocRenderer } from '~/components/DocRenderer'
import { DocsLayout } from '~/components/DocsLayout'

export const Route = createFileRoute('/stdlib/$slug')({
  loader: ({ params }) => {
    const doc = docsBundle.docsByRoute[`/stdlib/${params.slug}`]
    if (!doc) throw notFound()
    return doc
  },
  head: ({ loaderData }) => ({
    meta: [
      {
        title: loaderData
          ? `${loaderData.title} | ProofOven Stdlib`
          : 'Standard Library | ProofOven Docs',
      },
    ],
  }),
  component: StdlibDocPage,
})

function StdlibDocPage() {
  const doc = Route.useLoaderData()
  return (
    <DocsLayout doc={doc}>
      <DocRenderer blocks={doc.blocks} />
    </DocsLayout>
  )
}
