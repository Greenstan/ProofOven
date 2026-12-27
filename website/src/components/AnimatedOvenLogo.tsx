import { useEffect, useId, useRef, useState } from 'react'

interface Spark {
  x: number
  y: number
  vx: number
  vy: number
  life: number
  maxLife: number
  r: number
}

interface ChimneyPuff {
  id: number
  x: number
  y: number
  vx: number
  vy: number
  r: number
  alpha: number
  age: number
  maxAge: number
}

interface RenderFrame {
  outerFlamePath: string
  innerFlamePath: string
  haloOpacity: number
  haloScale: number
  sparks: Spark[]
  // Smoke key formation state
  keyOpacity: number
  keyTranslateX: number
  keyTranslateY: number
  keyScale: number
  keyRotate: number
  keyClipWidth: number
  curlDashOffset: number
  tailOpacity: number
  tailX: number
  tailY: number
  tailR: number
  chimneyPuffs: ChimneyPuff[]
  isInteracting: boolean
}

// Hearth fire geometry in <g transform="translate(18, 56)"> local coordinates:
// Hearth mouth: x in [68..136], y in [107..186], center ~(102, 154)
// Chimney top opening: center (132, 34)
const G_OFFSET_X = 20
const G_OFFSET_Y = 64
const FIRE_CX = 102
const FIRE_BASE_Y = 183
const FIRE_MID_Y = 152

function buildFlamePaths(
  t: number,
  windX: number,
  heat: number,
  cursorLocalX: number | null,
  cursorLocalY: number | null,
): { outer: string; inner: string } {
  // Subtle organic flicker harmonics
  const f1 = Math.sin(t * 5.2) * 2.2 + Math.sin(t * 9.7) * 1.1
  const f2 = Math.cos(t * 6.4 + 0.8) * 2.0 + Math.sin(t * 11.3) * 0.9
  const f3 = Math.sin(t * 4.1 + 1.9) * 1.8

  // Cursor parting/deflection if pointer is right over the hearth
  let deflect = 0
  if (cursorLocalX !== null && cursorLocalY !== null) {
    const dx = cursorLocalX - FIRE_CX
    const dy = cursorLocalY - FIRE_MID_Y
    const dist = Math.hypot(dx, dy)
    if (dist < 46) {
      const strength = (1 - dist / 46) * 10
      deflect = dx >= 0 ? -strength : strength
    }
  }

  const bend = Math.max(-22, Math.min(22, windX * 1.15 + deflect * 0.7))
  const stretch = 1 + heat * 0.22 + Math.sin(t * 7.8) * (0.03 + heat * 0.03)

  // Center main tongue tip
  const mainTipX = 104 + bend * 1.05 + f1 * (1 + heat * 0.45)
  const mainTipY = FIRE_BASE_Y - 68 * stretch + f2 * 1.4

  // Left secondary tongue tip
  const leftTipX = 87 + bend * 0.65 + f2 * 0.9
  const leftTipY = FIRE_BASE_Y - 49 * (0.95 + heat * 0.18) + f3 * 1.4

  // Right secondary tongue tip
  const rightTipX = 120 + bend * 0.75 - f3 * 0.9
  const rightTipY = FIRE_BASE_Y - 52 * (0.95 + heat * 0.2) - f1 * 1.2

  // Valley points between tongues
  const leftValleyX = 93 + bend * 0.4 + f3 * 0.5
  const leftValleyY = FIRE_BASE_Y - 42 * (0.96 + heat * 0.1)
  const rightValleyX = 115 + bend * 0.45 + f2 * 0.5
  const rightValleyY = FIRE_BASE_Y - 45 * (0.96 + heat * 0.1)

  const outer = [
    `M 102 ${FIRE_BASE_Y}`,
    `C 84 ${FIRE_BASE_Y}, 75 171, 78 156`,
    `C 79.5 146, ${leftTipX - 2} ${leftTipY + 8}, ${leftTipX} ${leftTipY}`,
    `C ${leftTipX + 2} ${leftTipY + 7}, ${leftValleyX - 2} ${leftValleyY + 2}, ${leftValleyX} ${leftValleyY}`,
    `C ${leftValleyX + 2} ${mainTipY + 18}, ${mainTipX - 7} ${mainTipY + 7}, ${mainTipX} ${mainTipY}`,
    `C ${mainTipX + 2} ${mainTipY + 11}, ${rightValleyX - 3} ${rightValleyY - 4}, ${rightValleyX} ${rightValleyY}`,
    `C ${rightValleyX + 2} ${rightTipY + 6}, ${rightTipX - 2} ${rightTipY + 4}, ${rightTipX} ${rightTipY}`,
    `C ${rightTipX + 4} ${rightTipY + 9}, 128 148, 126 159`,
    `C 125 173, 116 ${FIRE_BASE_Y}, 102 ${FIRE_BASE_Y} Z`,
  ].join(' ')

  const innerTipX = 103 + bend * 0.56 + f2 * 0.85 - windX * 0.14
  const innerTipY = FIRE_BASE_Y - 41 * (1 + heat * 0.26) + f1 * 1.15
  const inner = [
    `M 102 182`,
    `C 91.5 182, 87.5 174, 89.5 164`,
    `C 91 156, ${innerTipX - 6} ${innerTipY + 10}, ${innerTipX} ${innerTipY}`,
    `C ${innerTipX + 4} ${innerTipY + 10}, 112.5 156, 114.5 164`,
    `C 116 174, 111.5 182, 102 182 Z`,
  ].join(' ')

  return { outer, inner }
}

function easeOutCubic(x: number): number {
  return 1 - Math.pow(1 - Math.max(0, Math.min(1, x)), 3)
}

function easeInOutSine(x: number): number {
  const c = Math.max(0, Math.min(1, x))
  return -(Math.cos(Math.PI * c) - 1) / 2
}

export function AnimatedOvenLogo({
  dark = false,
  className = 'h-64 w-64 sm:h-80 sm:w-80',
}: {
  dark?: boolean
  className?: string
}) {
  const uid = useId().replace(/:/g, '')
  const svgRef = useRef<SVGSVGElement>(null)
  const strokeInk = dark ? '#181310' : '#261C17'

  // Mutable physics state (never triggers extra subscriptions)
  const phys = useRef({
    windX: 0,
    windVel: 0,
    heat: 0,
    targetHeat: 0,
    cursorX: null as number | null,
    cursorY: null as number | null,
    lastCursorX: null as number | null,
    lastCursorY: null as number | null,
    lastMoveTime: 0,
    sparks: [] as Spark[],
    puffs: [] as ChimneyPuff[],
    nextPuffId: 1,
    sparkAccum: 0,
    puffAccum: 0,
    cycleStart: 0,
    reducedMotion: false,
  })

  const [frame, setFrame] = useState<RenderFrame>(() => {
    const initial = buildFlamePaths(0, 0, 0, null, null)
    return {
      outerFlamePath: initial.outer,
      innerFlamePath: initial.inner,
      haloOpacity: 0.7,
      haloScale: 1,
      sparks: [],
      keyOpacity: 1,
      keyTranslateX: 114,
      keyTranslateY: -44,
      keyScale: 1,
      keyRotate: -8,
      keyClipWidth: 115,
      curlDashOffset: 0,
      tailOpacity: 1,
      tailX: 222,
      tailY: -24,
      tailR: 5,
      chimneyPuffs: [{ id: 0, x: 132, y: 18, vx: 0, vy: 0, r: 7.5, alpha: 1, age: 0, maxAge: 1 }],
      isInteracting: false,
    }
  })

  useEffect(() => {
    const mq = window.matchMedia('(prefers-reduced-motion: reduce)')
    phys.current.reducedMotion = mq.matches
    if (mq.matches) return

    let rafId = 0
    let lastTs = performance.now()
    // Start slightly into the chimney plume so visitors immediately see smoke rise & form the key
    phys.current.cycleStart = lastTs / 1000 - 0.35

    const spawnSpark = (x: number, y: number, boostVx = 0, boostVy = 0) => {
      if (phys.current.sparks.length >= 16) return
      phys.current.sparks.push({
        x,
        y,
        vx: (Math.random() - 0.5) * 14 + boostVx,
        vy: -(24 + Math.random() * 34) + boostVy,
        life: 0,
        maxLife: 0.55 + Math.random() * 0.55,
        r: 1.3 + Math.random() * 1.9,
      })
    }

    const spawnChimneyPuff = (r = 6.5, extraSpeed = 0) => {
      if (phys.current.puffs.length >= 10) return
      phys.current.puffs.push({
        id: phys.current.nextPuffId++,
        x: 132 + (Math.random() - 0.5) * 5,
        y: 30,
        vx: (Math.random() - 0.35) * 5,
        vy: -(26 + Math.random() * 10 + extraSpeed),
        r,
        alpha: 0.95,
        age: 0,
        maxAge: 1.45 + Math.random() * 0.35,
      })
    }

    const tick = (now: number) => {
      const dt = Math.min(0.05, (now - lastTs) / 1000)
      lastTs = now
      const t = now / 1000
      const p = phys.current

      // Decay targetHeat smoothly when cursor stops moving or leaves
      const sinceMove = t - p.lastMoveTime
      if (p.cursorX === null || sinceMove > 0.35) {
        p.targetHeat = Math.max(0, p.targetHeat - dt * 1.6)
      }

      // Spring-damper for windX (gives real flame recoil!)
      const stiffness = 36
      const damping = 5.4
      const accel = -stiffness * p.windX - damping * p.windVel
      p.windVel += accel * dt
      p.windX += p.windVel * dt

      // Smooth heat response
      p.heat += (p.targetHeat - p.heat) * Math.min(1, dt * 8)

      // Ambient + stoked embers rising inside hearth
      p.sparkAccum += dt * (2.6 + p.heat * 14)
      while (p.sparkAccum >= 1) {
        p.sparkAccum -= 1
        spawnSpark(
          FIRE_CX + (Math.random() - 0.5) * 26 + p.windX * 0.3,
          FIRE_BASE_Y - 10 - Math.random() * 24,
          p.windX * 0.8,
          -p.heat * 16,
        )
      }

      // Update sparks
      for (let i = p.sparks.length - 1; i >= 0; i--) {
        const s = p.sparks[i]
        s.life += dt
        if (s.life >= s.maxLife) {
          p.sparks.splice(i, 1)
          continue
        }
        s.vx += (p.windX * 1.4 + Math.sin(t * 8 + i) * 12) * dt
        s.x += s.vx * dt
        s.y += s.vy * dt
      }

      // Smoke key lifecycle: 9.5s seamless loop
      // 0.0 -> 1.6s: smoke puffs climb from chimney into key bow position
      // 1.1 -> 2.7s: key cloud emerges & unrolls from bow -> blade -> teeth
      // 2.7 -> 7.6s: sculpted key floats, gently breathing with rising chimney wisps
      // 7.6 -> 9.5s: key drifts up-right and softly dissipates as new plume rises
      const CYCLE = 9.5
      const ct = (t - p.cycleStart) % CYCLE

      // Spawn steady chimney puffs feeding the key
      const puffRate = ct < 2.2 ? 3.2 : ct > 7.8 ? 2.4 : 1.15 + p.heat * 1.4
      p.puffAccum += dt * puffRate
      while (p.puffAccum >= 1) {
        p.puffAccum -= 1
        spawnChimneyPuff(ct < 2.0 ? 7.2 : 5.8, p.heat * 10)
      }

      for (let i = p.puffs.length - 1; i >= 0; i--) {
        const pf = p.puffs[i]
        pf.age += dt
        if (pf.age >= pf.maxAge) {
          p.puffs.splice(i, 1)
          continue
        }
        const prog = pf.age / pf.maxAge
        pf.x += (pf.vx + Math.sin(t * 3 + pf.id) * 6 + p.windX * 0.25) * dt
        pf.y += pf.vy * (1 - prog * 0.35) * dt
        pf.r += dt * (ct < 2.2 ? 5.5 : 3.2)
        // Fade puffs seamlessly as they merge into the key bow around y = -12
        pf.alpha = prog < 0.2 ? prog / 0.2 : Math.max(0, 1 - (prog - 0.35) / 0.65)
      }

      let keyOpacity = 1
      let keyScale = 1
      let keyTranslateX = 114
      let keyTranslateY = -44
      let keyRotate = -8
      let keyClipWidth = 115
      let curlDashOffset = 0
      let tailOpacity = 1
      let tailX = 222
      let tailY = -24
      let tailR = 5

      if (ct < 1.0) {
        // Rising smoke before key begins forming
        keyOpacity = 0
        keyClipWidth = 0
        tailOpacity = 0
      } else if (ct < 2.75) {
        // Forming & sculpting from bow -> blade -> teeth
        const u = (ct - 1.0) / 1.75
        const e = easeOutCubic(u)
        keyOpacity = Math.min(1, u * 1.65)
        keyScale = 0.58 + 0.42 * e
        keyTranslateX = 119 - 5 * e
        keyTranslateY = -12 - 32 * e
        keyRotate = -2 - 6 * e
        keyClipWidth = 18 + 98 * easeInOutSine(u)
        curlDashOffset = (1 - e) * 28
        const tailU = Math.max(0, (u - 0.68) / 0.32)
        tailOpacity = easeOutCubic(tailU)
        tailX = 208 + 14 * easeOutCubic(tailU)
        tailY = -21 - 3 * easeOutCubic(tailU)
        tailR = 2.5 + 2.5 * easeOutCubic(tailU)
      } else if (ct < 7.6) {
        // Formed key gently bobbing & breathing above the chimney
        const bob = Math.sin(t * 1.7)
        const sway = Math.cos(t * 1.25)
        keyOpacity = 1
        keyScale = 1 + Math.sin(t * 2.1) * 0.015 + p.heat * 0.025
        keyTranslateX = 114 + sway * 2.2 + p.windX * 0.18
        keyTranslateY = -44 + bob * 2.8 - p.heat * 3
        keyRotate = -8 + sway * 1.6 + p.windX * 0.12
        keyClipWidth = 116
        curlDashOffset = 0
        tailOpacity = 0.85 + Math.sin(t * 2.4) * 0.15
        tailX = 222 + sway * 3.5 + p.windX * 0.25
        tailY = -24 + bob * 3.2 - p.heat * 2
        tailR = 4.6 + Math.sin(t * 2.6) * 0.6
      } else {
        // Drifting up & softly dispersing before next cycle
        const u = (ct - 7.6) / (CYCLE - 7.6)
        const e = easeInOutSine(u)
        keyOpacity = Math.max(0, 1 - Math.pow(u, 1.35))
        keyScale = 1 + 0.1 * e
        keyTranslateX = 114 + 18 * e
        keyTranslateY = -44 - 16 * e
        keyRotate = -8 - 5 * e
        keyClipWidth = 116
        curlDashOffset = e * 14
        tailOpacity = Math.max(0, 1 - u * 1.3)
        tailX = 222 + 24 * e
        tailY = -24 - 16 * e
        tailR = 5 + 1.5 * e
      }

      const flames = buildFlamePaths(t, p.windX, p.heat, p.cursorX, p.cursorY)

      setFrame({
        outerFlamePath: flames.outer,
        innerFlamePath: flames.inner,
        haloOpacity: 0.62 + Math.sin(t * 6.5) * 0.08 + p.heat * 0.28,
        haloScale: 1 + p.heat * 0.14 + Math.sin(t * 5.2) * 0.03,
        sparks: p.sparks.map((s) => ({ ...s })),
        keyOpacity,
        keyTranslateX,
        keyTranslateY,
        keyScale,
        keyRotate,
        keyClipWidth,
        curlDashOffset,
        tailOpacity,
        tailX,
        tailY,
        tailR,
        chimneyPuffs: p.puffs.map((pf) => ({ ...pf })),
        isInteracting: p.heat > 0.08,
      })

      rafId = requestAnimationFrame(tick)
    }

    rafId = requestAnimationFrame(tick)
    return () => cancelAnimationFrame(rafId)
  }, [])

  const toLocalSvgCoords = (clientX: number, clientY: number) => {
    const svg = svgRef.current
    if (!svg) return null
    const rect = svg.getBoundingClientRect()
    if (!rect.width || !rect.height) return null
    // Match viewBox="0 -14 272 296"
    const vx = ((clientX - rect.left) / rect.width) * 272
    const vy = -14 + ((clientY - rect.top) / rect.height) * 296
    return { x: vx - G_OFFSET_X, y: vy - G_OFFSET_Y }
  }

  const handlePointerMove = (e: React.PointerEvent<SVGSVGElement>) => {
    const pt = toLocalSvgCoords(e.clientX, e.clientY)
    if (!pt) return
    const p = phys.current
    const now = performance.now() / 1000

    if (p.lastCursorX !== null && p.lastCursorY !== null) {
      const dx = pt.x - p.lastCursorX
      const dy = pt.y - p.lastCursorY
      const distToFire = Math.hypot(pt.x - FIRE_CX, pt.y - FIRE_MID_Y)

      if (distToFire < 72) {
        const proximity = 1 - distToFire / 72
        // Push the flame wind spring in the direction of pointer motion!
        p.windVel += Math.max(-90, Math.min(90, dx * 4.5 * proximity))
        const speed = Math.hypot(dx, dy)
        p.targetHeat = Math.min(1, Math.max(p.targetHeat, proximity * 0.75 + Math.min(0.45, speed * 0.04)))
        p.lastMoveTime = now

        // Spawn crisp interactive sparks right where the mouse slices through the fire
        if (distToFire < 46 && speed > 1.8 && p.sparks.length < 18) {
          p.sparks.push({
            x: Math.max(74, Math.min(130, pt.x)),
            y: Math.max(122, Math.min(180, pt.y)),
            vx: dx * 2.2 + (Math.random() - 0.5) * 18,
            vy: -32 - Math.random() * 30 + dy * 0.8,
            life: 0,
            maxLife: 0.45 + Math.random() * 0.45,
            r: 1.5 + Math.random() * 2.1,
          })
        }
      }
    }

    p.cursorX = pt.x
    p.cursorY = pt.y
    p.lastCursorX = pt.x
    p.lastCursorY = pt.y
  }

  const handlePointerLeave = () => {
    phys.current.cursorX = null
    phys.current.cursorY = null
    phys.current.lastCursorX = null
    phys.current.lastCursorY = null
  }

  const handleClick = (e: React.MouseEvent<SVGSVGElement>) => {
    const pt = toLocalSvgCoords(e.clientX, e.clientY)
    const p = phys.current
    // Stoking click flares the fire & bursts embers + chimney puff
    p.targetHeat = 1
    p.lastMoveTime = performance.now() / 1000
    const cx = pt && Math.hypot(pt.x - FIRE_CX, pt.y - FIRE_MID_Y) < 60 ? pt.x : FIRE_CX
    const cy = pt && Math.hypot(pt.x - FIRE_CX, pt.y - FIRE_MID_Y) < 60 ? pt.y : FIRE_MID_Y
    for (let i = 0; i < 6; i++) {
      if (p.sparks.length < 22) {
        p.sparks.push({
          x: Math.max(75, Math.min(129, cx + (Math.random() - 0.5) * 14)),
          y: Math.max(126, Math.min(180, cy + (Math.random() - 0.5) * 10)),
          vx: (Math.random() - 0.5) * 40,
          vy: -(38 + Math.random() * 35),
          life: 0,
          maxLife: 0.5 + Math.random() * 0.5,
          r: 1.6 + Math.random() * 2,
        })
      }
    }
    if (p.puffs.length < 12) {
      p.puffs.push({
        id: p.nextPuffId++,
        x: 132,
        y: 30,
        vx: (Math.random() - 0.3) * 8,
        vy: -38,
        r: 8,
        alpha: 0.95,
        age: 0,
        maxAge: 1.4,
      })
    }
  }

  return (
    <div className="relative flex items-center justify-center select-none">
      {/* Subtle reactive hearth warmth behind the oven */}
      <div
        className="po-hero-glow pointer-events-none absolute inset-6 rounded-full transition-opacity duration-200"
        style={{
          opacity: 0.55 + (frame.haloOpacity - 0.62) * 1.1,
          transform: `scale(${frame.haloScale})`,
        }}
      />

      <svg
        ref={svgRef}
        xmlns="http://www.w3.org/2000/svg"
        viewBox="0 -14 272 296"
        role="img"
        aria-label="ProofOven animated hearth logo"
        onPointerMove={handlePointerMove}
        onPointerLeave={handlePointerLeave}
        onClick={handleClick}
        className={`relative z-10 cursor-pointer overflow-visible ${className}`}
      >
        <defs>
          <linearGradient id={`${uid}-dome`} x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stopColor="#FFFBF2" />
            <stop offset="65%" stopColor="#F7E5C5" />
            <stop offset="100%" stopColor="#EAC28C" />
          </linearGradient>
          <linearGradient id={`${uid}-crust`} x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stopColor="#EA9F53" />
            <stop offset="100%" stopColor="#C8722E" />
          </linearGradient>
          <linearGradient id={`${uid}-hearth`} x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stopColor="#241813" />
            <stop offset="58%" stopColor="#3E1E12" />
            <stop offset="100%" stopColor="#6B2B11" />
          </linearGradient>
          <radialGradient id={`${uid}-fire-halo`} cx="50%" cy="72%" r="54%">
            <stop offset="0%" stopColor="#FF9D2E" stopOpacity={frame.haloOpacity} />
            <stop offset="100%" stopColor="#FF9D2E" stopOpacity="0" />
          </radialGradient>
          <linearGradient id={`${uid}-flame-outer`} x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stopColor="#FFB933" />
            <stop offset="55%" stopColor="#FF781F" />
            <stop offset="100%" stopColor="#E84A14" />
          </linearGradient>
          <linearGradient id={`${uid}-flame-inner`} x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stopColor="#FFF6B8" />
            <stop offset="100%" stopColor="#FFCC38" />
          </linearGradient>
          <linearGradient id={`${uid}-smoke`} x1="0%" y1="0%" x2="100%" y2="100%">
            <stop offset="0%" stopColor={dark ? '#8B919C' : '#7B808A'} />
            <stop offset="55%" stopColor={dark ? '#646A75' : '#555A64'} />
            <stop offset="100%" stopColor={dark ? '#484D56' : '#3A3E46'} />
          </linearGradient>
          <linearGradient id={`${uid}-smoke-puff`} x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stopColor={dark ? '#7A808B' : '#696E78'} />
            <stop offset="100%" stopColor={dark ? '#50555F' : '#42464F'} />
          </linearGradient>

          {/* Clip embers & fire cleanly inside the hearth mouth */}
          <clipPath id={`${uid}-hearth-clip`}>
            <path d="M68 186 L68 146 C68 123, 83 107, 102 107 C121 107, 136 123, 136 146 L136 186 Z" />
          </clipPath>

          {/* Progressive billowy cloud reveal for the key-shaped smoke */}
          <clipPath id={`${uid}-key-clip`}>
            <path
              d={`M -16 -16 L ${frame.keyClipWidth - 10} -16 C ${frame.keyClipWidth + 8} -4, ${frame.keyClipWidth - 4} 10, ${frame.keyClipWidth + 10} 24 C ${frame.keyClipWidth - 2} 38, ${frame.keyClipWidth + 8} 54, ${frame.keyClipWidth - 10} 72 L -16 72 Z`}
            />
          </clipPath>
        </defs>

        <g transform={`translate(${G_OFFSET_X}, ${G_OFFSET_Y})`}>
          {/* Animated chimney smoke puffs rising up into the key */}
          {frame.chimneyPuffs.map((pf) => (
            <circle
              key={pf.id}
              cx={pf.x}
              cy={pf.y}
              r={pf.r}
              opacity={pf.alpha}
              fill={`url(#${uid}-smoke-puff)`}
              stroke={strokeInk}
              strokeWidth="4.8"
            />
          ))}

          {/* Billowy smokey cloud sculpting into the key */}
          <g
            opacity={frame.keyOpacity}
            transform={`translate(${frame.keyTranslateX}, ${frame.keyTranslateY}) rotate(${frame.keyRotate}) scale(${frame.keyScale})`}
            clipPath={`url(#${uid}-key-clip)`}
          >
            <path
              fillRule="evenodd"
              d="M12 10
                 C16 2, 28 1, 35 7
                 C42 7, 47 13, 46 20
                 C52 17, 60 17, 65 20
                 C71 17, 80 17, 86 20
                 C93 20, 98 25, 97 31
                 C96 36, 91 38, 86 38
                 L85 43 C85 48, 81 51, 77 51 C73 51, 70 48, 70 44 L70 38
                 L65 38 L65 47 C65 52, 61 55, 57 55 C53 55, 50 52, 50 47 L50 38
                 C46 39, 43 39, 41 38
                 C38 47, 29 53, 20 52
                 C10 51, 3 44, 3 35
                 C-2 29, -1 19, 6 14
                 C8 12, 10 11, 12 10 Z
                 M32.5 29 A9.5 9.5 0 1 0 13.5 29 A9.5 9.5 0 1 0 32.5 29 Z"
              fill={`url(#${uid}-smoke)`}
              stroke={strokeInk}
              strokeWidth="6.5"
              strokeLinejoin="round"
            />
            <path
              d="M16 12 C21 9, 28 9, 32 12"
              fill="none"
              stroke={dark ? '#B6BCC8' : '#A3A9B5'}
              strokeWidth="3.8"
              strokeLinecap="round"
              opacity="0.72"
              strokeDasharray="24"
              strokeDashoffset={frame.curlDashOffset}
            />
            <path
              d="M53 24 C58 22, 64 22, 68 24"
              fill="none"
              stroke={dark ? '#B6BCC8' : '#A3A9B5'}
              strokeWidth="3.2"
              strokeLinecap="round"
              opacity="0.58"
              strokeDasharray="20"
              strokeDashoffset={frame.curlDashOffset}
            />
            <path
              d="M75 24 C80 23, 85 23, 88 25"
              fill="none"
              stroke={dark ? '#B6BCC8' : '#A3A9B5'}
              strokeWidth="3.2"
              strokeLinecap="round"
              opacity="0.58"
              strokeDasharray="18"
              strokeDashoffset={frame.curlDashOffset}
            />
          </g>

          {/* Drifting tail puff */}
          <circle
            cx={frame.tailX}
            cy={frame.tailY}
            r={frame.tailR}
            opacity={frame.tailOpacity}
            fill={dark ? '#6E7480' : '#5E636E'}
            stroke={strokeInk}
            strokeWidth="4"
          />

          {/* Chimney */}
          <rect
            x="116"
            y="42"
            width="32"
            height="36"
            rx="9"
            fill={`url(#${uid}-crust)`}
            stroke={strokeInk}
            strokeWidth="8"
            strokeLinejoin="round"
          />
          <rect
            x="110"
            y="34"
            width="44"
            height="16"
            rx="8"
            fill="#F8E7C8"
            stroke={strokeInk}
            strokeWidth="8"
            strokeLinejoin="round"
          />

          {/* Plump domed oven body */}
          <path
            d="M22 178 C16 108, 48 56, 102 56 C156 56, 188 108, 182 178 C180 194, 168 202, 150 202 L54 202 C36 202, 24 194, 22 178 Z"
            fill={`url(#${uid}-dome)`}
            stroke={strokeInk}
            strokeWidth="9"
            strokeLinejoin="round"
          />
          <rect
            x="10"
            y="186"
            width="184"
            height="24"
            rx="12"
            fill={`url(#${uid}-crust)`}
            stroke={strokeInk}
            strokeWidth="8"
            strokeLinejoin="round"
          />

          {/* Glossy highlight */}
          <path
            d="M52 108 C58 88, 72 76, 92 72"
            fill="none"
            stroke="#FFFFFF"
            strokeWidth="11"
            strokeLinecap="round"
            opacity="0.95"
          />
          <circle cx="45" cy="125" r="5.5" fill="#FFFFFF" opacity="0.95" />

          {/* Outer toasted arch rim */}
          <path
            d="M56 186 L56 144 C56 114, 76 94, 102 94 C128 94, 148 114, 148 144 L148 186 Z"
            fill={`url(#${uid}-crust)`}
            stroke={strokeInk}
            strokeWidth="8"
            strokeLinejoin="round"
          />

          {/* Dark glowing hearth mouth */}
          <path
            d="M68 186 L68 146 C68 123, 83 107, 102 107 C121 107, 136 123, 136 146 L136 186 Z"
            fill={`url(#${uid}-hearth)`}
            stroke={strokeInk}
            strokeWidth="6"
            strokeLinejoin="round"
          />
          <path
            d="M68 186 L68 146 C68 123, 83 107, 102 107 C121 107, 136 123, 136 146 L136 186 Z"
            fill={`url(#${uid}-fire-halo)`}
          />

          {/* Interactive animated flames + rising embers clipped inside the hearth */}
          <g clipPath={`url(#${uid}-hearth-clip)`}>
            {frame.sparks.map((s, idx) => {
              const alpha = Math.max(0, 1 - s.life / s.maxLife)
              return (
                <circle
                  key={idx}
                  cx={s.x}
                  cy={s.y}
                  r={s.r * (0.4 + 0.6 * alpha)}
                  fill={alpha > 0.5 ? '#FFF3A8' : '#FF8A24'}
                  opacity={alpha * 0.92}
                />
              )
            })}

            <path
              d={frame.outerFlamePath}
              fill={`url(#${uid}-flame-outer)`}
              stroke={strokeInk}
              strokeWidth="3.5"
              strokeLinejoin="round"
            />
            <path
              d={frame.innerFlamePath}
              fill={`url(#${uid}-flame-inner)`}
            />
          </g>
        </g>
      </svg>
    </div>
  )
}
