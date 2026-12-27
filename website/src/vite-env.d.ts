/// <reference types="vite/client" />

declare module 'virtual:proofoven-docs' {
  export const docsBundle: import('./lib/docs-types').ProofOvenDocsBundle
  export default docsBundle
}
