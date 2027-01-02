// WASM playground preset doctests (Spec 13 Step 9 / Spec 14 §K.3-7).
// Runs every preset in lib/playground-presets.ts through the built
// website/public/wasm/proofoven_wasm.js module: `check` every program, then
// exercise the preset's default playground command.
//
// Build the module first with `bun run build:wasm` (CI does this before tests).
import { beforeAll, describe, expect, test } from 'bun:test'
import { existsSync, readFileSync } from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { PLAYGROUND_PRESETS } from '../src/lib/playground-presets'

const WASM_DIR = fileURLToPath(new URL('../public/wasm/', import.meta.url))
const WASM_JS = path.join(WASM_DIR, 'proofoven_wasm.js')
const WASM_BG = path.join(WASM_DIR, 'proofoven_wasm_bg.wasm')

// Minimal shape of the wasm-bindgen exports used by the worker.
interface WasmExports {
  default: (input: { module_or_path: Uint8Array }) => Promise<unknown>
  check: (source: string) => string
  roast: (source: string, seed: string, expr: string) => string
  bake_l2: (source: string, targetBits: number, quantum: boolean) => string
  attack: (source: string) => string
  estimate: (source: string, targetBits: number, quantum: boolean) => string
  cook_latex: (source: string, style: string) => string
}

let wasm: WasmExports

function parseJson<T = Record<string, any>>(label: string, raw: string): T {
  try {
    return JSON.parse(raw) as T
  } catch (err) {
    throw new Error(`${label}: invalid JSON from WASM: ${String(err)}\n${raw.slice(0, 500)}`)
  }
}

beforeAll(async () => {
  if (!existsSync(WASM_JS) || !existsSync(WASM_BG)) {
    throw new Error(
      `WASM playground module missing at ${WASM_DIR}. Run \`bun run build:wasm\` in website/ before tests.`,
    )
  }
  const mod = (await import(WASM_JS)) as WasmExports
  await mod.default({ module_or_path: new Uint8Array(readFileSync(WASM_BG)) })
  wasm = mod
})

describe('WASM playground presets', () => {
  test('includes the Phase 11 scheme preset', () => {
    const schemePreset = PLAYGROUND_PRESETS.find((p) => p.id === 'scheme-contract')
    expect(schemePreset).toBeDefined()
    expect(schemePreset!.code).toContain('scheme ShiftCipher is SymEnc:')
  })

  test('every preset passes check and its default command on WASM', () => {
    for (const preset of PLAYGROUND_PRESETS) {
      const check = parseJson(`check:${preset.id}`, wasm.check(preset.code))
      expect({ id: preset.id, ok: check.ok }).toEqual({ id: preset.id, ok: true })

      let raw: string
      let label: string
      switch (preset.defaultCmd) {
        case 'roast':
          label = 'roast'
          raw = wasm.roast(preset.code, '0xC0FFEE', '')
          break
        case 'bake_l2':
          label = 'bake_l2'
          raw = wasm.bake_l2(preset.code, 128, false)
          break
        case 'attack':
          label = 'attack'
          raw = wasm.attack(preset.code)
          break
        case 'estimate':
          label = 'estimate'
          raw = wasm.estimate(preset.code, 128, false)
          break
        case 'cook_latex':
          label = 'cook_latex'
          raw = wasm.cook_latex(preset.code, 'cryptocode')
          break
        default:
          throw new Error(`unknown defaultCmd for ${preset.id}: ${String(preset.defaultCmd)}`)
      }
      const result = parseJson<Record<string, any>>(`${label}:${preset.id}`, raw)
      if (label === 'attack' && preset.id === 'zk-underconstrained') {
        // Post-Spec-17 fail-closed JSON invariant: `attack` finding BURNT witnesses sets ok=false.
        expect({ id: preset.id, cmd: label, ok: result.ok, verdict: result.verdict }).toEqual({
          id: preset.id,
          cmd: label,
          ok: false,
          verdict: 'Burnt',
        })
        expect(Array.isArray(result.witnesses) && result.witnesses.length >= 1).toBe(true)
      } else {
        expect({ id: preset.id, cmd: label, ok: result.ok }).toEqual({
          id: preset.id,
          cmd: label,
          ok: true,
        })
      }
      if (label === 'roast' && Array.isArray(result.tests)) {
        const failed = result.tests.filter((t: { passed?: boolean }) => t.passed === false)
        expect({ id: preset.id, failedTests: failed.map((t: { name?: string }) => t.name) }).toEqual({
          id: preset.id,
          failedTests: [],
        })
      }
      if (label === 'cook_latex') {
        expect(typeof result.tex).toBe('string')
        expect(result.tex.length).toBeGreaterThan(0)
      }
    }
  })
})
