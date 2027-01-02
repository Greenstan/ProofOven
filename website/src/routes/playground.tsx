import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { createFileRoute } from '@tanstack/react-router'
import {
  AlertTriangle,
  Check,
  CheckCircle2,
  Copy,
  Download,
  FileCode2,
  FileText,
  Flame,
  Gauge,
  Loader2,
  Play,
  Share2,
  ShieldCheck,
  Square,
  Terminal,
  XCircle,
} from 'lucide-react'
import { AttackReportCards } from '~/components/AttackReportCards'
import { Navbar } from '~/components/Navbar'
import { OvenEditor } from '~/components/OvenEditor'
import { TerminalOutputView } from '~/components/TerminalOutputView'
import { tokenizeLatex, tokenizeLean } from '~/lib/artifact-highlight'
import {
  decodeCodeFromHash,
  encodeCodeToHash,
  PLAYGROUND_PRESETS,
} from '~/lib/playground-presets'
import { useThemeAndSearch } from './__root'

export const Route = createFileRoute('/playground')({
  head: () => ({
    meta: [
      { title: 'Playground | ProofOven Docs' },
      {
        name: 'description',
        content:
          'Run ProofOven (.oven) in your browser via WebAssembly: roast, test, attack, bake (L0–L2), estimate security bits, and export LaTeX.',
      },
    ],
  }),
  component: PlaygroundPage,
})

type PlaygroundCmd = 'roast' | 'attack' | 'bake_l2' | 'estimate' | 'cook_latex'

interface WasmDiag {
  code: string
  severity: string
  message: string
  line: number
  col: number
  hint?: string | null
}

interface CheckResult {
  ok: boolean
  blake3?: string | null
  level?: string | null
  diagnostics: WasmDiag[]
  protocols: number
  theorems: number
  functions: number
}

interface RunState {
  cmd: PlaygroundCmd
  elapsedMs: number
  ok: boolean
  result?: any
  error?: string
}

function PlaygroundPage() {
  const { dark, toggleTheme, openSearch } = useThemeAndSearch()
  const baseUrl = import.meta.env.BASE_URL || '/'

  const [code, setCode] = useState<string>(PLAYGROUND_PRESETS[0].code)
  const [presetId, setPresetId] = useState<string>(PLAYGROUND_PRESETS[0].id)
  const [seed, setSeed] = useState<string>('0xC0FFEE')
  const [evalExpr, setEvalExpr] = useState<string>('')
  const [quantum, setQuantum] = useState<boolean>(false)
  const [latexStyle, setLatexStyle] = useState<string>('cryptocode')

  const [running, setRunning] = useState<boolean>(false)
  const [activeCmd, setActiveCmd] = useState<PlaygroundCmd>('roast')
  const [checkInfo, setCheckInfo] = useState<CheckResult | null>(null)
  const [runState, setRunState] = useState<RunState | null>(null)
  const [outputTab, setOutputTab] = useState<'main' | 'terminal' | 'lean_tex' | 'raw'>('main')
  const [sharedCopied, setSharedCopied] = useState(false)
  const [artifactCopied, setArtifactCopied] = useState(false)
  const [pdfMode, setPdfMode] = useState<'source' | 'pdf'>('source')
  const [pdfLoading, setPdfLoading] = useState(false)
  const pdfFormRef = useRef<HTMLFormElement | null>(null)

  const workerRef = useRef<Worker | null>(null)
  const reqIdRef = useRef<number>(1)
  const pendingRef = useRef<
    Map<number, { resolve: (v: any) => void; reject: (e: Error) => void }>
  >(new Map())

  const ensureWorker = useCallback(() => {
    if (workerRef.current) return workerRef.current
    const w = new Worker(`${baseUrl}playground-worker.js`, { type: 'module' })
    w.onmessage = (ev) => {
      const msg = ev.data
      const entry = pendingRef.current.get(msg.id)
      if (!entry) return
      pendingRef.current.delete(msg.id)
      entry.resolve(msg)
    }
    w.onerror = (ev) => {
      for (const [, p] of pendingRef.current) {
        p.reject(new Error(ev.message || 'WASM Worker error'))
      }
      pendingRef.current.clear()
    }
    workerRef.current = w
    return w
  }, [baseUrl])

  const callWorker = useCallback(
    (payload: Record<string, unknown>) => {
      const w = ensureWorker()
      const id = reqIdRef.current++
      return new Promise<any>((resolve, reject) => {
        pendingRef.current.set(id, { resolve, reject })
        w.postMessage({ id, baseUrl, ...payload })
      })
    },
    [baseUrl, ensureWorker],
  )

  const stopWorker = useCallback(() => {
    if (workerRef.current) {
      workerRef.current.terminate()
      workerRef.current = null
    }
    for (const [, p] of pendingRef.current) {
      p.reject(new Error('Execution stopped by user'))
    }
    pendingRef.current.clear()
    setRunning(false)
  }, [])

  // Cleanup worker on unmount
  useEffect(() => {
    return () => {
      workerRef.current?.terminate()
      workerRef.current = null
    }
  }, [])

  // Load code from sessionStorage handoff (e.g. Stdlib Implementation Viewer) or URL hash (#code=...) on mount
  useEffect(() => {
    if (typeof window === 'undefined') return
    try {
      const imported = sessionStorage.getItem('po_playground_import')
      if (imported) {
        sessionStorage.removeItem('po_playground_import')
        setCode(imported)
        setPresetId('custom')
        return
      }
    } catch {
      // ignore storage errors
    }
    const decoded = decodeCodeFromHash(window.location.hash)
    if (decoded) {
      setCode(decoded)
      setPresetId('custom')
    }
  }, [])

  // Debounced live `check()` for diagnostics & IR digest
  useEffect(() => {
    if (typeof window === 'undefined') return
    const handle = window.setTimeout(async () => {
      try {
        const resp = await callWorker({ cmd: 'check', source: code })
        if (resp?.ok && resp.result) {
          setCheckInfo(resp.result as CheckResult)
        }
      } catch {
        // ignore cancelled checks
      }
    }, 280)
    return () => window.clearTimeout(handle)
  }, [code, callWorker])

  const runCommand = useCallback(
    async (cmd: PlaygroundCmd) => {
      setActiveCmd(cmd)
      setRunning(true)
      setOutputTab(cmd === 'cook_latex' ? 'lean_tex' : 'main')
      if (cmd !== 'cook_latex') {
        setPdfMode('source')
      }
      try {
        const resp = await callWorker({
          cmd,
          source: code,
          seed,
          expr: evalExpr,
          targetBits: 128,
          quantum,
          style: latexStyle,
        })
        if (!resp.ok) {
          setRunState({
            cmd,
            elapsedMs: resp.elapsedMs ?? 0,
            ok: false,
            error: resp.error || 'Unknown WASM error',
          })
        } else {
          setRunState({
            cmd,
            elapsedMs: resp.elapsedMs ?? 0,
            ok: Boolean(resp.result?.ok),
            result: resp.result,
            error: resp.result?.error || undefined,
          })
        }
      } catch (err) {
        setRunState({
          cmd,
          elapsedMs: 0,
          ok: false,
          error: err instanceof Error ? err.message : String(err),
        })
      } finally {
        setRunning(false)
      }
    },
    [callWorker, code, seed, evalExpr, quantum, latexStyle],
  )

  const handlePresetChange = (id: string) => {
    const found = PLAYGROUND_PRESETS.find((p) => p.id === id)
    if (!found) return
    setPresetId(found.id)
    setCode(found.code)
    setRunState(null)
    if (typeof window !== 'undefined' && window.location.hash) {
      window.history.replaceState(null, '', window.location.pathname)
    }
  }

  const handleShare = async () => {
    if (typeof window === 'undefined') return
    const encoded = encodeCodeToHash(code)
    const url = `${window.location.origin}${window.location.pathname}#code=${encoded}`
    window.history.replaceState(null, '', `#code=${encoded}`)
    try {
      await navigator.clipboard.writeText(url)
      setSharedCopied(true)
      setTimeout(() => setSharedCopied(false), 1800)
    } catch {
      // ignore clipboard errors
    }
  }

  const generatedArtifact = useMemo(() => {
    if (!runState?.result) return null
    if (runState.cmd === 'cook_latex' && runState.result.tex) {
      return {
        kind: 'latex' as const,
        filename: 'proofoven_export.tex',
        label: 'Generated LaTeX (.tex)',
        content: String(runState.result.tex),
      }
    }
    if (runState.cmd === 'bake_l2' && runState.result.lean_code) {
      return {
        kind: 'lean' as const,
        filename: 'ProofOvenCert.lean',
        label: 'Draft Lean 4 (.lean, unverified — Lean 4 not executed)',
        content: String(runState.result.lean_code),
      }
    }
    return null
  }, [runState])

  const artifactTokens = useMemo(() => {
    if (!generatedArtifact) return []
    return generatedArtifact.kind === 'lean'
      ? tokenizeLean(generatedArtifact.content)
      : tokenizeLatex(generatedArtifact.content)
  }, [generatedArtifact])

  const hasLatexBody = useMemo(() => {
    if (!generatedArtifact || generatedArtifact.kind !== 'latex') return false
    return generatedArtifact.content
      .split('\n')
      .some((line) => {
        const trimmed = line.trim()
        return trimmed.length > 0 && !trimmed.startsWith('%')
      })
  }, [generatedArtifact])

  const standaloneLatex = useMemo(() => {
    if (!generatedArtifact || generatedArtifact.kind !== 'latex') return ''
    return wrapStandaloneLatex(generatedArtifact.content, latexStyle)
  }, [generatedArtifact, latexStyle])

  const handleCompileInlinePdf = () => {
    if (!generatedArtifact || generatedArtifact.kind !== 'latex' || !hasLatexBody) return
    setPdfMode('pdf')
    setPdfLoading(true)
    // Wait for the iframe to mount before submitting the multipart form into it
    requestAnimationFrame(() => {
      pdfFormRef.current?.submit()
    })
  }

  const handleDownloadArtifact = () => {
    if (!generatedArtifact) return
    const blob = new Blob([generatedArtifact.content], { type: 'text/plain;charset=utf-8' })
    const url = URL.createObjectURL(blob)
    const a = document.createElement('a')
    a.href = url
    a.download = generatedArtifact.filename
    a.click()
    URL.revokeObjectURL(url)
  }

  const handleCopyArtifact = async () => {
    if (!generatedArtifact) return
    try {
      await navigator.clipboard.writeText(generatedArtifact.content)
      setArtifactCopied(true)
      setTimeout(() => setArtifactCopied(false), 1800)
    } catch {
      // ignore
    }
  }

  const diagnostics = checkInfo?.diagnostics ?? []
  const errorCount = diagnostics.filter((d) => d.severity === 'error').length
  const warnCount = diagnostics.filter((d) => d.severity === 'warning').length

  return (
    <div className="flex min-h-screen flex-col bg-[var(--po-bg)] text-[var(--po-text-1)]">
      <Navbar dark={dark} onToggleTheme={toggleTheme} onOpenSearch={openSearch} />

      {/* Top Playground Toolbar */}
      <div className="border-b border-[var(--po-border)] bg-[var(--po-bg-soft)] px-4 py-2.5 sm:px-6">
        <div className="mx-auto flex max-w-[1440px] flex-wrap items-center justify-between gap-3">
          {/* Left: Preset selector */}
          <div className="flex flex-wrap items-center gap-2.5">
            <label className="text-xs font-bold tracking-wider text-[var(--po-text-3)] uppercase">
              Example
            </label>
            <select
              value={presetId}
              onChange={(e) => handlePresetChange(e.target.value)}
              className="rounded-lg border border-[var(--po-border)] bg-[var(--po-bg)] px-3 py-1.5 text-xs font-semibold text-[var(--po-text-1)] focus:border-[var(--po-brand-1)] focus:outline-none"
            >
              {presetId === 'custom' && <option value="custom">Custom / Shared Snippet</option>}
              {PLAYGROUND_PRESETS.map((p) => (
                <option key={p.id} value={p.id}>
                  {p.name}
                </option>
              ))}
            </select>

            <div className="hidden items-center gap-1.5 text-xs text-[var(--po-text-3)] xl:flex">
              <span>Seed:</span>
              <input
                type="text"
                value={seed}
                onChange={(e) => setSeed(e.target.value)}
                className="w-24 rounded-md border border-[var(--po-border)] bg-[var(--po-bg)] px-2 py-1 font-mono text-xs text-[var(--po-text-1)] focus:border-[var(--po-brand-1)] focus:outline-none"
                title="Hex seed (e.g. 0xC0FFEE) or 'os' for Web Crypto randomness"
              />
            </div>

            <label className="inline-flex cursor-pointer items-center gap-1.5 text-xs text-[var(--po-text-2)] select-none">
              <input
                type="checkbox"
                checked={quantum}
                onChange={(e) => setQuantum(e.target.checked)}
                className="accent-[var(--po-brand-1)]"
              />
              <span>--quantum</span>
            </label>
          </div>

          {/* Right: Action buttons */}
          <div className="flex flex-wrap items-center gap-1.5">
            <ActionBtn
              icon={Play}
              label="Roast"
              active={activeCmd === 'roast'}
              primary
              disabled={running}
              onClick={() => runCommand('roast')}
            />
            <ActionBtn
              icon={Flame}
              label="Attack"
              active={activeCmd === 'attack'}
              disabled={running}
              onClick={() => runCommand('attack')}
            />
            <ActionBtn
              icon={ShieldCheck}
              label="Bake L2"
              active={activeCmd === 'bake_l2'}
              disabled={running}
              onClick={() => runCommand('bake_l2')}
            />
            <ActionBtn
              icon={Gauge}
              label="Estimate"
              active={activeCmd === 'estimate'}
              disabled={running}
              onClick={() => runCommand('estimate')}
            />
            <ActionBtn
              icon={FileCode2}
              label="Cook LaTeX"
              active={activeCmd === 'cook_latex'}
              disabled={running}
              onClick={() => runCommand('cook_latex')}
            />

            {running && (
              <button
                type="button"
                onClick={stopWorker}
                className="inline-flex items-center gap-1.5 rounded-lg border border-red-500/40 bg-red-500/15 px-3 py-1.5 text-xs font-bold text-red-700 hover:bg-red-500/25 dark:text-red-300"
              >
                <Square className="h-3.5 w-3.5 fill-current" />
                Stop
              </button>
            )}

            <button
              type="button"
              onClick={handleShare}
              className="inline-flex items-center gap-1.5 rounded-lg border border-[var(--po-border)] bg-[var(--po-bg)] px-2.5 py-1.5 text-xs font-semibold text-[var(--po-text-2)] hover:border-[var(--po-brand-1)]/50 hover:text-[var(--po-text-1)]"
              title="Copy shareable playground URL"
            >
              {sharedCopied ? (
                <>
                  <Check className="h-3.5 w-3.5 text-emerald-500" />
                  <span className="text-emerald-600 dark:text-emerald-400">Copied</span>
                </>
              ) : (
                <>
                  <Share2 className="h-3.5 w-3.5" />
                  <span className="hidden sm:inline">Share</span>
                </>
              )}
            </button>
          </div>
        </div>
      </div>

      {/* Main Split-Pane Editor & Output */}
      <div className="mx-auto grid w-full max-w-[1440px] flex-1 grid-cols-1 lg:grid-cols-12">
        {/* Left Pane: .oven Editor + Live Diagnostics */}
        <div className="flex flex-col border-b border-[var(--po-border)] lg:col-span-6 lg:border-r lg:border-b-0">
          <div className="flex items-center justify-between border-b border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/60 px-4 py-2 text-xs">
            <div className="flex items-center gap-2">
              <span className="font-mono font-bold text-[var(--po-text-1)]">main.oven</span>
              {checkInfo?.level && (
                <span className="rounded bg-[var(--po-bg-mute)] px-1.5 py-0.5 font-mono text-[10px] font-semibold text-[var(--po-text-3)]">
                  {checkInfo.level}
                </span>
              )}
              {checkInfo?.blake3 && (
                <span
                  className="hidden font-mono text-[10px] text-[var(--po-text-3)] sm:inline"
                  title={`BLAKE3 TypedIR digest: ${checkInfo.blake3}`}
                >
                  blake3:{checkInfo.blake3.slice(0, 10)}
                </span>
              )}
            </div>
            <div className="flex items-center gap-2 text-[11px]">
              {errorCount > 0 ? (
                <span className="inline-flex items-center gap-1 font-semibold text-red-600 dark:text-red-400">
                  <XCircle className="h-3.5 w-3.5" />
                  {errorCount} error{errorCount === 1 ? '' : 's'}
                </span>
              ) : (
                <span className="inline-flex items-center gap-1 font-semibold text-emerald-600 dark:text-emerald-400">
                  <CheckCircle2 className="h-3.5 w-3.5" />
                  OK
                </span>
              )}
              {warnCount > 0 && (
                <span className="inline-flex items-center gap-1 font-semibold text-amber-600 dark:text-amber-400">
                  <AlertTriangle className="h-3.5 w-3.5" />
                  {warnCount} warn
                </span>
              )}
            </div>
          </div>

          {/* Syntax-highlighted .oven Editor with Line Numbers */}
          <OvenEditor
            value={code}
            onChange={(next) => {
              setCode(next)
              setPresetId('custom')
            }}
            onRunShortcut={() => runCommand(activeCmd)}
            diagnostics={diagnostics}
          />

          {/* Optional one-liner eval bar */}
          <div className="flex items-center gap-2 border-t border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] px-3 py-2">
            <Terminal className="h-3.5 w-3.5 shrink-0 text-[var(--po-brand-1)]" />
            <input
              type="text"
              value={evalExpr}
              onChange={(e) => setEvalExpr(e.target.value)}
              onKeyDown={(e) => {
                if (e.key === 'Enter') runCommand('roast')
              }}
              placeholder="Optional `oven eval` expression (e.g. Alpha26.decode(caesar_enc(Alpha26(&quot;HELLO&quot;), 3)))"
              className="flex-1 bg-transparent font-mono text-xs text-[var(--po-text-1)] placeholder:text-[var(--po-text-3)] focus:outline-none"
            />
            <span className="hidden text-[10px] text-[var(--po-text-3)] sm:inline">
              ⌘/Ctrl+Enter to run
            </span>
          </div>

          {/* Live Diagnostics Drawer */}
          {diagnostics.length > 0 && (
            <div className="max-h-44 overflow-y-auto border-t border-[var(--po-border)] bg-[var(--po-bg)] p-2.5">
              <div className="space-y-1.5">
                {diagnostics.map((d, i) => (
                  <div
                    key={`${d.code}-${d.line}-${i}`}
                    className={`rounded-lg border px-3 py-2 text-xs ${
                      d.severity === 'error'
                        ? 'border-red-500/30 bg-red-500/8 text-red-700 dark:text-red-300'
                        : 'border-amber-500/30 bg-amber-500/8 text-amber-800 dark:text-amber-300'
                    }`}
                  >
                    <div className="flex items-center gap-2 font-mono text-[11px] font-bold">
                      <span>{d.code}</span>
                      <span className="opacity-70">
                        line {d.line}:{d.col}
                      </span>
                    </div>
                    <div className="mt-0.5 text-[var(--po-text-1)]">{d.message}</div>
                    {d.hint && (
                      <div className="mt-0.5 text-[11px] text-[var(--po-text-2)]">
                        Hint: {d.hint}
                      </div>
                    )}
                  </div>
                ))}
              </div>
            </div>
          )}
        </div>

        {/* Right Pane: Structured WASM Output */}
        <div className="flex flex-col lg:col-span-6">
          <div className="flex items-center justify-between border-b border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/60 px-4 py-2">
            <div className="flex items-center gap-1.5">
              <TabBtn
                active={outputTab === 'main'}
                onClick={() => setOutputTab('main')}
                label="Output"
              />
              <TabBtn
                active={outputTab === 'terminal'}
                onClick={() => setOutputTab('terminal')}
                label="Terminal"
              />
              <TabBtn
                active={outputTab === 'lean_tex'}
                onClick={() => setOutputTab('lean_tex')}
                label={
                  activeCmd === 'cook_latex'
                    ? 'LaTeX (.tex)'
                    : 'Draft Lean 4 (.lean)'
                }
              />
              <TabBtn
                active={outputTab === 'raw'}
                onClick={() => setOutputTab('raw')}
                label="JSON"
              />
            </div>

            <div className="flex items-center gap-2 text-xs text-[var(--po-text-3)]">
              {activeCmd === 'cook_latex' && (
                <select
                  value={latexStyle}
                  onChange={(e) => setLatexStyle(e.target.value)}
                  className="rounded border border-[var(--po-border)] bg-[var(--po-bg)] px-2 py-0.5 text-[11px] text-[var(--po-text-1)]"
                >
                  <option value="cryptocode">cryptocode</option>
                  <option value="algorithm2e">algorithm2e</option>
                  <option value="tikz">tikz</option>
                </select>
              )}
              {running ? (
                <span className="font-semibold text-[var(--po-brand-1)]">
                  Running in Web Worker…
                </span>
              ) : runState ? (
                <span className="font-mono text-[11px]">{runState.elapsedMs} ms</span>
              ) : (
                <span>WASM ready (client-side)</span>
              )}
            </div>
          </div>

          <div className="flex-1 overflow-y-auto p-4 sm:p-5">
            {!runState ? (
              <div className="flex h-full min-h-[300px] flex-col items-center justify-center text-center text-sm text-[var(--po-text-3)]">
                <p className="max-w-md leading-relaxed">
                  Click <strong className="text-[var(--po-text-1)]">Roast</strong>,{' '}
                  <strong className="text-[var(--po-text-1)]">Attack</strong>,{' '}
                  <strong className="text-[var(--po-text-1)]">Bake L2</strong>,{' '}
                  <strong className="text-[var(--po-text-1)]">Estimate</strong>, or{' '}
                  <strong className="text-[var(--po-text-1)]">Cook LaTeX</strong> to execute
                  ProofOven&apos;s Rust engine directly in your browser via WebAssembly.
                </p>
                <p className="mt-2 text-xs">
                  Runs inside an isolated Web Worker. Press <strong>Stop</strong> anytime to
                  terminate long-running code.
                </p>
              </div>
            ) : outputTab === 'terminal' ? (
              <TerminalOutputView
                cmd={runState.cmd}
                elapsedMs={runState.elapsedMs}
                ok={runState.ok}
                result={runState.result}
                error={runState.error}
                presetName={presetId}
                seed={seed}
                quantum={quantum}
                latexStyle={latexStyle}
              />
            ) : outputTab === 'raw' ? (
              <pre className="m-0 overflow-x-auto rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] p-4 font-mono text-xs text-[var(--po-text-2)]">
                {JSON.stringify(runState.result ?? { error: runState.error }, null, 2)}
              </pre>
            ) : outputTab === 'lean_tex' ? (
              generatedArtifact ? (
                <div className="space-y-3">
                  <div className="flex flex-wrap items-center justify-between gap-2">
                    <div className="flex items-center gap-2">
                      <span className="text-xs font-bold text-[var(--po-text-2)]">
                        {generatedArtifact.label}
                      </span>
                      {generatedArtifact.kind === 'latex' && pdfMode === 'pdf' && (
                        <button
                          type="button"
                          onClick={() => setPdfMode('source')}
                          className="inline-flex items-center gap-1 rounded-md border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2 py-1 text-[11px] font-semibold text-[var(--po-text-2)] hover:text-[var(--po-text-1)]"
                        >
                          <FileCode2 className="h-3 w-3" /> Source
                        </button>
                      )}
                    </div>
                    <div className="flex items-center gap-2">
                      {generatedArtifact.kind === 'latex' && (
                        <button
                          type="button"
                          onClick={handleCompileInlinePdf}
                          disabled={!hasLatexBody}
                          className="inline-flex items-center gap-1.5 rounded-md border border-[var(--po-brand-1)]/45 bg-[var(--po-brand-soft)] px-2.5 py-1 text-xs font-semibold text-[var(--po-brand-1)] hover:bg-[var(--po-brand-soft-hover)] disabled:cursor-not-allowed disabled:opacity-45"
                          title={
                            hasLatexBody
                              ? 'Compile LaTeX to PDF inline via TeX Live (texlive.net)'
                              : 'No LaTeX body emitted for this spec yet (only header comments)'
                          }
                        >
                          {pdfLoading ? (
                            <Loader2 className="h-3.5 w-3.5 animate-spin" />
                          ) : (
                            <FileText className="h-3.5 w-3.5" />
                          )}
                          {pdfMode === 'pdf' ? 'Recompile PDF' : 'Compile PDF'}
                        </button>
                      )}
                      <button
                        type="button"
                        onClick={handleCopyArtifact}
                        className="inline-flex items-center gap-1 rounded-md border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2.5 py-1 text-xs font-medium text-[var(--po-text-2)] hover:text-[var(--po-text-1)]"
                      >
                        {artifactCopied ? (
                          <>
                            <Check className="h-3.5 w-3.5 text-emerald-500" /> Copied
                          </>
                        ) : (
                          <>
                            <Copy className="h-3.5 w-3.5" /> Copy
                          </>
                        )}
                      </button>
                      <button
                        type="button"
                        onClick={handleDownloadArtifact}
                        className="inline-flex items-center gap-1 rounded-md border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-2.5 py-1 text-xs font-medium text-[var(--po-text-2)] hover:text-[var(--po-text-1)]"
                      >
                        <Download className="h-3.5 w-3.5" /> Download
                      </button>
                    </div>
                  </div>

                  {/* Hidden multipart form targeting the inline PDF preview iframe (zero CORS) */}
                  {generatedArtifact.kind === 'latex' && (
                    <form
                      ref={pdfFormRef}
                      method="POST"
                      action="https://texlive.net/cgi-bin/latexcgi"
                      encType="multipart/form-data"
                      target="po-pdf-preview"
                      className="hidden"
                    >
                      <input type="hidden" name="engine" value="pdflatex" />
                      <input type="hidden" name="return" value="pdf" />
                      <input type="hidden" name="filename[]" value="document.tex" />
                      <textarea name="filecontents[]" readOnly value={standaloneLatex} />
                    </form>
                  )}

                  {generatedArtifact.kind === 'latex' && !hasLatexBody && (
                    <div className="rounded-lg border border-amber-500/30 bg-amber-500/10 px-3.5 py-2.5 text-xs text-amber-800 dark:text-amber-300">
                      This spec only emitted header comments (no <code>fn</code> or{' '}
                      <code>protocol</code> LaTeX procedures yet), so compiling it to PDF would
                      produce 0 pages. Try <strong>Caesar Cipher</strong> or{' '}
                      <strong>Schnorr Protocol</strong> to preview a compiled PDF.
                    </div>
                  )}

                  {generatedArtifact.kind === 'latex' && pdfMode === 'pdf' && hasLatexBody ? (
                    <div className="relative overflow-hidden rounded-xl border border-[var(--po-border)] bg-white">
                      {pdfLoading && (
                        <div className="absolute inset-0 z-10 flex flex-col items-center justify-center gap-2 bg-[var(--po-bg)]/90 text-xs text-[var(--po-text-2)]">
                          <Loader2 className="h-5 w-5 animate-spin text-[var(--po-brand-1)]" />
                          <span>Compiling LaTeX via TeX Live (pdflatex)…</span>
                        </div>
                      )}
                      <iframe
                        name="po-pdf-preview"
                        title="Compiled LaTeX PDF preview"
                        onLoad={() => setPdfLoading(false)}
                        className="h-[520px] w-full border-0 bg-white"
                      />
                    </div>
                  ) : (
                    <pre className="m-0 overflow-x-auto rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] p-4 font-mono text-xs leading-relaxed">
                      {artifactTokens.map((tok, i) =>
                        tok.kind === 'plain' ? (
                          <span key={i} className="text-[var(--po-text-1)]">
                            {tok.text}
                          </span>
                        ) : (
                          <span key={i} className={`po-tok-${tok.kind}`}>
                            {tok.text}
                          </span>
                        ),
                      )}
                    </pre>
                  )}
                </div>
              ) : (
                <p className="text-sm text-[var(--po-text-3)]">
                  Run <strong>Bake L2</strong> to generate a <code>.lean</code> certificate, or{' '}
                  <strong>Cook LaTeX</strong> to generate Overleaf-ready <code>.tex</code>.
                </p>
              )
            ) : (
              <StructuredOutput runState={runState} />
            )}
          </div>

          <div className="border-t border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)]/70 px-4 py-2 text-[11px] text-[var(--po-text-3)]">
            100% client-side Rust WASM (check, roast, bake L0–L2, attack, estimate, cook --to
            latex). Live L3 Lean 4 kernel checking, Z3, and <code>cook --to bin</code> require the
            local <code>oven</code> CLI.
          </div>
        </div>
      </div>
    </div>
  )
}

function StructuredOutput({ runState }: { runState: RunState }) {
  const res = runState.result || {}

  return (
    <div className="space-y-4">
      {runState.error && (
        <div className="rounded-xl border border-red-500/35 bg-red-500/10 p-3.5 text-xs text-red-700 dark:text-red-300">
          <div className="font-bold">Error</div>
          <div className="mt-1 font-mono whitespace-pre-wrap">{runState.error}</div>
        </div>
      )}

      {/* Verdict banner for Bake / Attack */}
      {res.verdict && (
        <div className="flex flex-wrap items-center justify-between gap-2 rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] px-4 py-3">
          <span className="text-xs font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Verdict
          </span>
          <span
            className={`rounded-full px-3 py-1 font-mono text-xs font-bold ${(() => {
              const v = String(res.verdict).toLowerCase().trim()
              if (v.includes('burnt')) {
                return 'bg-red-500/15 text-red-700 dark:text-red-300'
              }
              if (v === 'baked' || v === '✓ baked') {
                return 'bg-emerald-500/15 text-emerald-700 dark:text-emerald-300'
              }
              return 'bg-amber-500/15 text-amber-800 dark:text-amber-300'
            })()}`}
          >
            {res.verdict}
          </span>
        </div>
      )}

      {/* One-liner eval result */}
      {res.expr_result && (
        <div className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-3.5">
          <div className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Eval Result
          </div>
          <pre className="mt-1.5 mb-0 font-mono text-sm font-semibold text-[var(--po-brand-1)]">
            {res.expr_result}
          </pre>
        </div>
      )}

      {/* Inline Test Outcomes */}
      {Array.isArray(res.tests) && res.tests.length > 0 && (
        <div className="space-y-2">
          <div className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Tests ({res.tests.filter((t: any) => t.passed).length}/{res.tests.length} passed)
          </div>
          {res.tests.map((t: any, idx: number) => {
            const testOutput: string[] = [
              ...(Array.isArray(t.prints) ? t.prints : []),
              ...(Array.isArray(t.logs) ? t.logs : []),
            ]
            return (
              <div
                key={idx}
                className="overflow-hidden rounded-lg border border-[var(--po-border-subtle)] bg-[var(--po-bg-soft)] text-xs"
              >
                <div className="flex items-center justify-between px-3.5 py-2">
                  <div className="flex items-center gap-2">
                    {t.passed ? (
                      <CheckCircle2 className="h-4 w-4 text-emerald-500" />
                    ) : (
                      <XCircle className="h-4 w-4 text-red-500" />
                    )}
                    <span className="font-semibold text-[var(--po-text-1)]">{t.name}</span>
                    {t.error && (
                      <span className="font-mono text-red-600 dark:text-red-400">
                        : {t.error}
                      </span>
                    )}
                  </div>
                  <span className="font-mono text-[11px] text-[var(--po-text-3)]">
                    {typeof t.duration_ms === 'number' ? `${t.duration_ms.toFixed(1)} ms` : ''}
                  </span>
                </div>
                {testOutput.length > 0 && (
                  <pre className="m-0 overflow-x-auto border-t border-[var(--po-border-subtle)] bg-[var(--po-code-bg)] px-3.5 py-2 font-mono text-[12px] leading-relaxed text-[var(--po-text-1)]">
                    {testOutput.join('\n')}
                  </pre>
                )}
              </div>
            )
          })}
        </div>
      )}

      {/* Console Logs */}
      {Array.isArray(res.logs) && res.logs.length > 0 && (
        <div>
          <div className="mb-1.5 text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Console Output
          </div>
          <pre className="m-0 overflow-x-auto rounded-xl border border-[var(--po-border)] bg-[var(--po-code-bg)] p-3.5 font-mono text-xs leading-relaxed text-[var(--po-text-1)]">
            {res.logs.join('\n')}
          </pre>
        </div>
      )}

      {/* Attack Summary, Structured Witnesses & Epistemic Horizon */}
      {(runState.cmd === 'attack' ||
        Array.isArray(res.witnesses) ||
        Boolean(res.horizon) ||
        Boolean(res.summary)) && (
        <AttackReportCards
          witnesses={Array.isArray(res.witnesses) ? res.witnesses : undefined}
          horizon={res.horizon ?? null}
          summary={typeof res.summary === 'string' ? res.summary : null}
          verdict={typeof res.verdict === 'string' ? res.verdict : null}
        />
      )}

      {/* Party Views */}
      {Array.isArray(res.party_views) && res.party_views.length > 0 && (
        <div className="space-y-2">
          <div className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Party Views
          </div>
          <div className="grid grid-cols-1 gap-2.5 sm:grid-cols-2">
            {res.party_views.map((pv: any, idx: number) => (
              <div
                key={idx}
                className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-3 text-xs"
              >
                <div className="font-mono font-bold text-[var(--po-brand-1)]">
                  Party {pv.party}
                </div>
                {pv.outputs?.length > 0 && (
                  <div className="mt-1 text-[var(--po-text-2)]">
                    <strong>Outputs:</strong> {pv.outputs.join(', ')}
                  </div>
                )}
                {pv.sent?.length > 0 && (
                  <div className="mt-1 text-[var(--po-text-2)]">
                    <strong>Sent:</strong> {pv.sent.length} message(s)
                  </div>
                )}
                {pv.aborted && (
                  <div className="mt-1 font-mono text-red-600 dark:text-red-400">
                    Aborted: {pv.aborted}
                  </div>
                )}
              </div>
            ))}
          </div>
        </div>
      )}

      {/* Security Estimates */}
      {Array.isArray(res.estimates) && (
        <div className="space-y-2">
          <div className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Concrete Bit-Security Estimates
          </div>
          {res.estimates.length === 0 ? (
            <p className="text-xs text-[var(--po-text-3)]">
              No theorems/assumptions declared in this file. Try the{' '}
              <strong>ElGamal DDH Proof</strong> preset to see concrete bit-security estimation.
            </p>
          ) : (
            res.estimates.map((est: any, idx: number) => (
              <div
                key={idx}
                className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-3.5 text-xs"
              >
                <div className="flex items-center justify-between">
                  <span className="font-mono font-bold text-[var(--po-text-1)]">
                    {est.target_name}
                  </span>
                  <span className="font-mono font-bold text-[var(--po-brand-1)]">
                    {typeof est.overall_provable_bits === 'number'
                      ? `${est.overall_provable_bits.toFixed(1)} bits`
                      : ''}
                  </span>
                </div>
                <div className="mt-1 text-[var(--po-text-2)]">
                  Bottleneck: <code>{est.bottleneck}</code> · Target: {est.target_bits} bits
                </div>
              </div>
            ))
          )}
        </div>
      )}

      {/* Bake Theorem Reports */}
      {res.report?.theorems && Array.isArray(res.report.theorems) && res.report.theorems.length > 0 && (
        <div className="space-y-2">
          <div className="text-[11px] font-bold tracking-wider text-[var(--po-text-3)] uppercase">
            Theorems
          </div>
          {res.report.theorems.map((th: any, idx: number) => (
            <div
              key={idx}
              className="rounded-xl border border-[var(--po-border)] bg-[var(--po-bg-soft)] p-3.5 text-xs"
            >
              <div className="flex items-center justify-between">
                <span className="font-mono font-bold text-[var(--po-text-1)]">
                  {th.theorem_name}
                </span>
                <span className="font-mono font-semibold text-[var(--po-brand-1)]">
                  {th.verdict}
                </span>
              </div>
              {th.claimed_bound && (
                <div className="mt-1 font-mono text-[11px] text-[var(--po-text-2)]">
                  bound: {th.claimed_bound}
                </div>
              )}
            </div>
          ))}
        </div>
      )}
    </div>
  )
}

function ActionBtn({
  icon: Icon,
  label,
  active,
  primary,
  disabled,
  onClick,
}: {
  icon: typeof Play
  label: string
  active?: boolean
  primary?: boolean
  disabled?: boolean
  onClick: () => void
}) {
  return (
    <button
      type="button"
      disabled={disabled}
      onClick={onClick}
      className={`inline-flex items-center gap-1.5 rounded-lg px-3 py-1.5 text-xs font-semibold transition-colors disabled:opacity-50 ${
        primary
          ? 'bg-[var(--po-brand-1)] text-white hover:bg-[var(--po-brand-2)] dark:text-[#1b1b1f]'
          : active
            ? 'border border-[var(--po-brand-1)] bg-[var(--po-brand-soft)] text-[var(--po-brand-1)]'
            : 'border border-[var(--po-border)] bg-[var(--po-bg)] text-[var(--po-text-2)] hover:border-[var(--po-brand-1)]/50 hover:text-[var(--po-text-1)]'
      }`}
    >
      <Icon className="h-3.5 w-3.5" />
      <span>{label}</span>
    </button>
  )
}

function TabBtn({
  active,
  label,
  onClick,
}: {
  active: boolean
  label: string
  onClick: () => void
}) {
  return (
    <button
      type="button"
      onClick={onClick}
      className={`rounded-md px-2.5 py-1 text-xs font-semibold transition-colors ${
        active
          ? 'bg-[var(--po-brand-soft)] text-[var(--po-brand-1)]'
          : 'text-[var(--po-text-3)] hover:text-[var(--po-text-1)]'
      }`}
    >
      {label}
    </button>
  )
}

function wrapStandaloneLatex(snippet: string, style: string): string {
  if (/\\documentclass\b/.test(snippet)) {
    return snippet
  }
  const reqMatch = snippet.match(/^%\s*Required:\s*(.+)$/m)
  const requiredPkg =
    reqMatch?.[1]?.trim() ||
    (style === 'algorithm2e'
      ? '\\usepackage[ruled,vlined,linesnumbered]{algorithm2e}'
      : style === 'tikz'
        ? '\\usepackage{tikz}'
        : '\\usepackage[advantage,operators,keys,sets,adversary,primitives,events,lambda,ff,mm,probability,notions,logic,complexity,asymptotics]{cryptocode}')

  return [
    '\\documentclass[11pt]{article}',
    '\\usepackage[margin=0.8in]{geometry}',
    '\\usepackage{amsmath,amssymb}',
    requiredPkg,
    '\\pagestyle{empty}',
    '\\setlength{\\parskip}{1em}',
    '\\begin{document}',
    snippet,
    '\\end{document}',
    '',
  ].join('\n')
}
