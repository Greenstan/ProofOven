import type { SVGProps } from 'react'

type IconProps = SVGProps<SVGSVGElement>

const INK = '#241913'

/** Chunky ink-outlined SVG icons matching ProofOven's logo style */
export function RoastIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Drumstick bone peeking out right */}
      <path
        d="M44 25 L52 17"
        stroke={INK}
        strokeWidth="7"
        strokeLinecap="round"
      />
      <path
        d="M44 25 L52 17"
        stroke="#FFF7ED"
        strokeWidth="3.2"
        strokeLinecap="round"
      />
      <circle cx="53.5" cy="14.5" r="3.4" fill="#FFF7ED" stroke={INK} strokeWidth="2.8" />
      <circle cx="55.5" cy="18.5" r="3.4" fill="#FFF7ED" stroke={INK} strokeWidth="2.8" />
      {/* Plump roast turkey body */}
      <path
        d="M12 43 C11 29, 20 19, 32 19 C43 19, 49 26, 49 38 C49 43, 46 46, 41 46 H18 C14 46, 12.2 44.8, 12 43 Z"
        fill="#E07A2E"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      {/* Drumstick thigh */}
      <path
        d="M34 33 C37 26, 45 24, 48 29 C50 33, 46 40, 39 40 C35 40, 33 36.5, 34 33 Z"
        fill="#C85A17"
        stroke={INK}
        strokeWidth="3.2"
        strokeLinejoin="round"
      />
      {/* Glossy highlight */}
      <path
        d="M19 31 C21 26.5, 25.5 24, 30 24"
        stroke="#FFE6B3"
        strokeWidth="3.5"
        strokeLinecap="round"
        opacity="0.92"
      />
      {/* Serving platter */}
      <rect
        x="7"
        y="46"
        width="50"
        height="8"
        rx="4"
        fill="#F7E5C5"
        stroke={INK}
        strokeWidth="4"
      />
    </svg>
  )
}

export function BakeIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Candle */}
      <rect
        x="29"
        y="14"
        width="6"
        height="11"
        rx="2"
        fill="#FFF3A8"
        stroke={INK}
        strokeWidth="3.2"
      />
      {/* Candle flame */}
      <path
        d="M32 5 C35 9, 35.5 12, 32 14 C28.5 12, 29 9, 32 5 Z"
        fill="#FF8A24"
        stroke={INK}
        strokeWidth="2.8"
        strokeLinejoin="round"
      />
      {/* Cake sponge base */}
      <rect
        x="11"
        y="26"
        width="42"
        height="24"
        rx="6"
        fill="#5EEAD4"
        stroke={INK}
        strokeWidth="4"
      />
      {/* Filling stripe */}
      <path
        d="M13 40 H51"
        stroke="#14B8A6"
        strokeWidth="4"
        strokeLinecap="round"
      />
      {/* Frosted wavy icing top */}
      <path
        d="M11 31 V28 C11 24.5, 13.5 23, 17 23 H47 C50.5 23, 53 24.5, 53 28 V31 C53 34, 49.5 35, 47.5 33 C45.5 31, 43.5 31, 42 33.5 C40.5 36, 36.5 36, 35 33.5 C33.5 31, 30.5 31, 29 33.5 C27.5 36, 23.5 36, 22 33.5 C20.5 31, 18.5 31, 16.5 33 C14.5 35, 11 34, 11 31 Z"
        fill="#FFF7ED"
        stroke={INK}
        strokeWidth="3.8"
        strokeLinejoin="round"
      />
      {/* Cake plate */}
      <rect
        x="7"
        y="49"
        width="50"
        height="7"
        rx="3.5"
        fill="#FDE68A"
        stroke={INK}
        strokeWidth="4"
      />
    </svg>
  )
}

export function AttackIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <path
        d="M21 28 V20 C21 12.8, 26.5 8, 33 8 C38.5 8, 43 11.5, 44 16"
        stroke={INK}
        strokeWidth="5"
        strokeLinecap="round"
      />
      <rect
        x="12"
        y="27"
        width="40"
        height="30"
        rx="8"
        fill="#FF6B57"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      <path
        d="M34 32 L26 42 H33 L29 52 L40 40 H33 L34 32 Z"
        fill="#FFF3A8"
        stroke={INK}
        strokeWidth="2.8"
        strokeLinejoin="round"
      />
      <circle cx="19" cy="34" r="2.2" fill="#FFFFFF" opacity="0.9" />
    </svg>
  )
}

export function CookIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Rising steam curls */}
      <path
        d="M23 15 C21 12, 25 10, 23 6"
        stroke={INK}
        strokeWidth="3.5"
        strokeLinecap="round"
      />
      <path
        d="M32 13 C30 10, 34 8, 32 5"
        stroke={INK}
        strokeWidth="3.5"
        strokeLinecap="round"
      />
      <path
        d="M41 15 C39 12, 43 10, 41 6"
        stroke={INK}
        strokeWidth="3.5"
        strokeLinecap="round"
      />
      {/* Lid knob */}
      <circle
        cx="32"
        cy="19"
        r="3.8"
        fill="#FF9D2E"
        stroke={INK}
        strokeWidth="3.5"
      />
      {/* Domed pot lid */}
      <path
        d="M12 29 C13 22, 21 20, 32 20 C43 20, 51 22, 52 29 Z"
        fill="#FDE68A"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      {/* Side handles */}
      <path d="M6 34 H13" stroke={INK} strokeWidth="4.5" strokeLinecap="round" />
      <path d="M51 34 H58" stroke={INK} strokeWidth="4.5" strokeLinecap="round" />
      {/* Cast-iron pot body */}
      <path
        d="M13 29 H51 V44 C51 50.5, 45.5 55, 39 55 H25 C18.5 55, 13 50.5, 13 44 V29 Z"
        fill="#FF9D2E"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      {/* Specular gleam */}
      <path
        d="M20 36 V44"
        stroke="#FFFFFF"
        strokeWidth="3.5"
        strokeLinecap="round"
        opacity="0.88"
      />
    </svg>
  )
}

export function BigOIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <rect
        x="9"
        y="9"
        width="46"
        height="46"
        rx="10"
        fill="#C4B5FD"
        stroke={INK}
        strokeWidth="4"
      />
      <path d="M18 46 V18" stroke={INK} strokeWidth="3.8" strokeLinecap="round" />
      <path d="M18 46 H47" stroke={INK} strokeWidth="3.8" strokeLinecap="round" />
      <path
        d="M19 45 C29 44, 36 37, 44 20"
        stroke="#FF781F"
        strokeWidth="5"
        strokeLinecap="round"
      />
      <circle cx="44" cy="20" r="4" fill="#FFF3A8" stroke={INK} strokeWidth="3" />
    </svg>
  )
}

export function EstimateIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <path
        d="M10 43 A22 22 0 1 1 54 43"
        fill="#93C5FD"
        stroke={INK}
        strokeWidth="4"
        strokeLinecap="round"
      />
      <path
        d="M18 39 A14 14 0 0 1 32 25"
        stroke="#FFFFFF"
        strokeWidth="3.5"
        strokeLinecap="round"
        opacity="0.85"
      />
      <path
        d="M32 42 L45 27"
        stroke={INK}
        strokeWidth="4.5"
        strokeLinecap="round"
      />
      <circle cx="32" cy="42" r="5.5" fill="#FF9D2E" stroke={INK} strokeWidth="3.5" />
      <rect x="14" y="45" width="36" height="9" rx="4.5" fill="#F7E5C5" stroke={INK} strokeWidth="4" />
    </svg>
  )
}

export function TestIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <path
        d="M25 10 H39 V23 L51 47 C53 51, 50 56, 45 56 H19 C14 56, 11 51, 13 47 L25 23 V10 Z"
        fill="#86EFAC"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      <path d="M21 10 H43" stroke={INK} strokeWidth="4" strokeLinecap="round" />
      <path
        d="M20 38 H44 L48 48 C49 50, 47.5 52, 45 52 H19 C16.5 52, 15 50, 16 48 L20 38 Z"
        fill="#34D399"
      />
      <circle cx="27" cy="45" r="2.6" fill="#FFFFFF" stroke={INK} strokeWidth="2" />
      <circle cx="37" cy="42" r="2.1" fill="#FFFFFF" stroke={INK} strokeWidth="2" />
    </svg>
  )
}

export function PantryIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <rect x="16" y="10" width="32" height="9" rx="4" fill="#EA9F53" stroke={INK} strokeWidth="4" />
      <rect
        x="14"
        y="19"
        width="36"
        height="36"
        rx="10"
        fill="#F7E5C5"
        stroke={INK}
        strokeWidth="4"
      />
      <rect x="20" y="30" width="24" height="14" rx="4" fill="#FF9D2E" stroke={INK} strokeWidth="3.5" />
      <path
        d="M20 26 C20 24, 21.5 23, 24 23"
        stroke="#FFFFFF"
        strokeWidth="3.5"
        strokeLinecap="round"
      />
    </svg>
  )
}

export function TraceIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <rect
        x="14"
        y="10"
        width="36"
        height="45"
        rx="7"
        fill="#FDE68A"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      <path d="M22 23 H42" stroke={INK} strokeWidth="4" strokeLinecap="round" />
      <path d="M22 33 H36" stroke={INK} strokeWidth="4" strokeLinecap="round" />
      <path d="M22 43 H32" stroke={INK} strokeWidth="4" strokeLinecap="round" />
      <circle cx="44" cy="44" r="11" fill="#FF9D2E" stroke={INK} strokeWidth="4" />
      <path
        d="M40 44 L44 48 L49 40"
        stroke={INK}
        strokeWidth="3.5"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  )
}

export function StudioIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Desktop workbench frame */}
      <rect
        x="8"
        y="11"
        width="48"
        height="34"
        rx="7"
        fill="#E0E7FF"
        stroke={INK}
        strokeWidth="4"
      />
      {/* Top window bar */}
      <path d="M10 21 H54" stroke={INK} strokeWidth="3.5" />
      <circle cx="15" cy="16" r="1.8" fill="#EF4444" />
      <circle cx="21" cy="16" r="1.8" fill="#F59E0B" />
      <circle cx="27" cy="16" r="1.8" fill="#22C55E" />
      {/* Protocol flow nodes + arrow */}
      <circle cx="21" cy="33" r="5" fill="#818CF8" stroke={INK} strokeWidth="3.2" />
      <circle cx="43" cy="33" r="5" fill="#FB923C" stroke={INK} strokeWidth="3.2" />
      <path
        d="M27 33 H37"
        stroke={INK}
        strokeWidth="3.4"
        strokeLinecap="round"
      />
      <path
        d="M34 29.5 L38 33 L34 36.5"
        stroke={INK}
        strokeWidth="3.2"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
      {/* Stand */}
      <path d="M26 45 L23 53 H41 L38 45" fill="#CBD5E1" stroke={INK} strokeWidth="3.8" strokeLinejoin="round" />
    </svg>
  )
}

export function ArtifactIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Ribbon tails */}
      <path
        d="M23 39 L18 55 L26 51 L31 56 L32 42"
        fill="#F59E0B"
        stroke={INK}
        strokeWidth="3.6"
        strokeLinejoin="round"
      />
      <path
        d="M41 39 L46 55 L38 51 L33 56 L32 42"
        fill="#F59E0B"
        stroke={INK}
        strokeWidth="3.6"
        strokeLinejoin="round"
      />
      {/* Gold rosette seal */}
      <circle
        cx="32"
        cy="26"
        r="16"
        fill="#FDE047"
        stroke={INK}
        strokeWidth="4"
      />
      <circle
        cx="32"
        cy="26"
        r="10.5"
        fill="#FACC15"
        stroke={INK}
        strokeWidth="2.6"
      />
      {/* Verified checkmark */}
      <path
        d="M27 26.5 L30.5 30 L38 22.5"
        stroke={INK}
        strokeWidth="3.6"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  )
}

export function ResolveIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Magnifier handle */}
      <path
        d="M41 41 L54 54"
        stroke={INK}
        strokeWidth="7"
        strokeLinecap="round"
      />
      <path
        d="M41 41 L54 54"
        stroke="#0EA5E9"
        strokeWidth="3.2"
        strokeLinecap="round"
      />
      {/* Magnifier lens */}
      <circle
        cx="28"
        cy="28"
        r="18"
        fill="#BAE6FD"
        stroke={INK}
        strokeWidth="4"
      />
      {/* Inner recipe match checkmark */}
      <path
        d="M20 28.5 L25.5 34 L36.5 22.5"
        stroke={INK}
        strokeWidth="4"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  )
}

export function VerifyCertIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      {/* Shield body */}
      <path
        d="M32 7 L52 15 V31 C52 44.5, 43.5 53.5, 32 57 C20.5 53.5, 12 44.5, 12 31 V15 L32 7 Z"
        fill="#A7F3D0"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      {/* Inner emerald plate */}
      <path
        d="M32 14 L45.5 19.5 V31 C45.5 40.5, 39.5 47.2, 32 50 C24.5 47.2, 18.5 40.5, 18.5 31 V19.5 L32 14 Z"
        fill="#34D399"
        stroke={INK}
        strokeWidth="2.8"
        strokeLinejoin="round"
      />
      {/* Crisp verification checkmark */}
      <path
        d="M24.5 31.5 L29.8 36.8 L40 25.5"
        stroke="#FFF7ED"
        strokeWidth="4.6"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
      <path
        d="M24.5 31.5 L29.8 36.8 L40 25.5"
        stroke={INK}
        strokeWidth="2.2"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  )
}
