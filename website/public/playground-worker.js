// Dedicated Web Worker for ProofOven WASM execution.
// Keeps the browser UI responsive and lets the user terminate long/infinite loops cleanly.

let wasmModule = null
let initPromise = null

async function ensureWasm(baseUrl) {
  if (wasmModule) return wasmModule
  if (!initPromise) {
    const normalizedBase = baseUrl.endsWith('/') ? baseUrl : `${baseUrl}/`
    const origin = self.location?.origin && self.location.origin !== 'null'
      ? self.location.origin
      : ''
    const baseHref = /^https?:\/\//.test(normalizedBase)
      ? normalizedBase
      : `${origin}${normalizedBase}`
    const jsUrl = `${baseHref}wasm/proofoven_wasm.js`
    const wasmUrl = `${baseHref}wasm/proofoven_wasm_bg.wasm`

    initPromise = (async () => {
      let mod
      try {
        mod = await import(/* @vite-ignore */ jsUrl)
      } catch {
        // Fallback for dev servers / strict MIME setups where dynamic import() of public/ assets fails
        const res = await fetch(jsUrl)
        if (!res.ok) {
          throw new Error(
            `Failed to load ${jsUrl} (HTTP ${res.status}). Run \`bun run build:wasm\` in website/ if developing locally.`,
          )
        }
        const jsSource = await res.text()
        const blobUrl = URL.createObjectURL(
          new Blob([jsSource], { type: 'text/javascript' }),
        )
        try {
          mod = await import(/* @vite-ignore */ blobUrl)
        } finally {
          URL.revokeObjectURL(blobUrl)
        }
      }

      const wasmRes = await fetch(wasmUrl)
      if (!wasmRes.ok) {
        throw new Error(
          `Failed to load ${wasmUrl} (HTTP ${wasmRes.status}). Run \`bun run build:wasm\` in website/ if developing locally.`,
        )
      }
      const wasmBytes = await wasmRes.arrayBuffer()
      await mod.default({ module_or_path: wasmBytes })
      wasmModule = mod
      return mod
    })().catch((err) => {
      initPromise = null
      throw err
    })
  }
  return initPromise
}

self.onmessage = async (event) => {
  const { id, baseUrl, cmd, source, seed, expr, targetBits, quantum, style } = event.data || {}
  const t0 = performance.now()
  try {
    const wasm = await ensureWasm(baseUrl || '/')
    let rawJson = '{}'
    switch (cmd) {
      case 'check':
        rawJson = wasm.check(source || '')
        break
      case 'roast':
        rawJson = wasm.roast(source || '', seed || '0xC0FFEE', expr || '')
        break
      case 'bake_l2':
        rawJson = wasm.bake_l2(source || '', Number(targetBits) || 128, Boolean(quantum))
        break
      case 'attack':
        rawJson = wasm.attack(source || '')
        break
      case 'estimate':
        rawJson = wasm.estimate(source || '', Number(targetBits) || 128, Boolean(quantum))
        break
      case 'cook_latex':
        rawJson = wasm.cook_latex(source || '', style || 'cryptocode')
        break
      default:
        throw new Error(`Unknown playground command: ${cmd}`)
    }
    const elapsedMs = Math.round((performance.now() - t0) * 10) / 10
    self.postMessage({
      id,
      ok: true,
      cmd,
      elapsedMs,
      result: JSON.parse(rawJson),
    })
  } catch (err) {
    const elapsedMs = Math.round((performance.now() - t0) * 10) / 10
    self.postMessage({
      id,
      ok: false,
      cmd,
      elapsedMs,
      error: err instanceof Error ? err.message : String(err),
    })
  }
}
