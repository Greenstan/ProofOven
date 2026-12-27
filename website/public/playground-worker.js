// Dedicated Web Worker for ProofOven WASM execution.
// Keeps the browser UI responsive and lets the user terminate long/infinite loops cleanly.

let wasmModule = null
let initPromise = null

async function ensureWasm(baseUrl) {
  if (wasmModule) return wasmModule
  if (!initPromise) {
    const normalizedBase = baseUrl.endsWith('/') ? baseUrl : `${baseUrl}/`
    initPromise = (async () => {
      const mod = await import(`${normalizedBase}wasm/proofoven_wasm.js`)
      await mod.default({ module_or_path: `${normalizedBase}wasm/proofoven_wasm_bg.wasm` })
      wasmModule = mod
      return mod
    })()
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
