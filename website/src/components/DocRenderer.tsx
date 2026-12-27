import type { DocBlock } from '~/lib/docs-types'
import { CodeBlock } from './CodeBlock'
import { FurtherReading } from './FurtherReading'
import { SecurityProfileCard } from './SecurityProfileCard'

export function DocRenderer({ blocks }: { blocks: DocBlock[] }) {
  return (
    <div className="po-doc-blocks">
      {blocks.map((block, idx) => {
        switch (block.type) {
          case 'html':
            return (
              <div
                key={idx}
                className="po-prose"
                dangerouslySetInnerHTML={{ __html: block.html }}
              />
            )
          case 'code':
            return (
              <CodeBlock
                key={idx}
                lang={block.lang}
                code={block.code}
                html={block.html}
              />
            )
          case 'security-profile':
            return <SecurityProfileCard key={idx} data={block.data} />
          case 'further-reading':
            return (
              <FurtherReading
                key={idx}
                heading={block.heading}
                level={block.level}
                items={block.items}
              />
            )
        }
      })}
    </div>
  )
}
