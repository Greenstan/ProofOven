import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { defineConfig } from 'vite'
import { tanstackStart } from '@tanstack/react-start/plugin/vite'
import viteReact from '@vitejs/plugin-react'
import tailwindcss from '@tailwindcss/vite'
import { proofOvenDocsPlugin } from './src/lib/content-plugin.ts'

const __dirname = path.dirname(fileURLToPath(import.meta.url))
const docsDir = path.resolve(__dirname, '../docs')
const syntaxesDir = path.resolve(__dirname, '../editors/vscode/syntaxes')

// Default to '/' locally; CI sets DOCS_BASE_PATH=/ProofOven/ for GitHub Pages
const rawBase = process.env.DOCS_BASE_PATH || '/'
const basePath = rawBase.endsWith('/') ? rawBase : `${rawBase}/`
const routerBasepath = basePath === '/' ? '/' : basePath.replace(/\/$/, '')

function discoverAllDocRoutes(dir: string, root: string): string[] {
  const routes = new Set<string>(['/', '/quickstart', '/stdlib', '/playground'])
  const walk = (d: string) => {
    for (const entry of fs.readdirSync(d, { withFileTypes: true })) {
      if (entry.name.startsWith('.')) continue
      const full = path.join(d, entry.name)
      if (entry.isDirectory()) {
        walk(full)
      } else if (entry.name.endsWith('.md')) {
        const rel = path.relative(root, full).replace(/\\/g, '/')
        if (rel === 'README.md') {
          routes.add('/quickstart')
        } else if (rel === 'stdlib/README.md') {
          routes.add('/stdlib')
        } else {
          routes.add('/' + rel.replace(/\.md$/, ''))
        }
      }
    }
  }
  walk(dir)
  return Array.from(routes).sort()
}

const prerenderPages = discoverAllDocRoutes(docsDir, docsDir).map((p) => ({
  path: p,
  prerender: { enabled: true },
}))

export default defineConfig({
  base: basePath,
  resolve: {
    alias: {
      '~': path.resolve(__dirname, './src'),
    },
  },
  plugins: [
    tailwindcss(),
    proofOvenDocsPlugin({
      docsDir,
      syntaxesDir,
      basePath,
    }),
    tanstackStart({
      router: {
        basepath: routerBasepath,
      },
      pages: prerenderPages,
      prerender: {
        enabled: true,
        autoSubfolderIndex: true,
        crawlLinks: false,
      },
    }),
    viteReact(),
  ],
})
