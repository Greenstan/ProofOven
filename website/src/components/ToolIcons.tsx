import type { SVGProps } from 'react'

type IconProps = SVGProps<SVGSVGElement>

const INK = '#241913'

/** Chunky ink-outlined SVG icons matching ProofOven's logo style */
export function RoastIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <path
        d="M32 6 C35 16, 46 21, 47 34 C48 45, 41 54, 32 54 C23 54, 16 45, 17 34 C18 24, 24 20, 26 14 C27 19, 30 20, 31 16 C31 12, 31.5 9, 32 6 Z"
        fill="#FF8A24"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      <path
        d="M32 50 C26 50, 23 44, 24.5 38 C26 32, 30 28, 33 23 C35.5 28, 39 33, 39.5 39 C40 45, 37 50, 32 50 Z"
        fill="#FFE680"
        stroke={INK}
        strokeWidth="2.5"
        strokeLinejoin="round"
      />
      <path
        d="M23 28 C21 31, 20.5 34, 21 37"
        stroke="#FFF"
        strokeWidth="3"
        strokeLinecap="round"
        opacity="0.85"
      />
      <rect x="14" y="51" width="36" height="7" rx="3.5" fill="#C8722E" stroke={INK} strokeWidth="4" />
    </svg>
  )
}

export function BakeIcon({ className = 'h-12 w-12', ...props }: IconProps) {
  return (
    <svg viewBox="0 0 64 64" fill="none" className={className} {...props}>
      <path
        d="M32 6 L53 14 V31 C53 44, 44 53, 32 58 C20 53, 11 44, 11 31 V14 L32 6 Z"
        fill="#5EEAD4"
        stroke={INK}
        strokeWidth="4"
        strokeLinejoin="round"
      />
      <path
        d="M18 19 C22 15, 27 13, 32 12"
        stroke="#FFFFFF"
        strokeWidth="3.5"
        strokeLinecap="round"
        opacity="0.9"
      />
      <path
        d="M22 33 L29 40 L43 24"
        stroke={INK}
        strokeWidth="5.5"
        strokeLinecap="round"
        strokeLinejoin="round"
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
      <circle
        cx="32"
        cy="32"
        r="22"
        fill="#FDBA74"
        stroke={INK}
        strokeWidth="4"
      />
      <path
        d="M21 21 C24 17, 28 15, 32 15"
        stroke="#FFFFFF"
        strokeWidth="3.5"
        strokeLinecap="round"
        opacity="0.9"
      />
      <path
        d="M32 20 V33 L41 39"
        stroke={INK}
        strokeWidth="4.5"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
      <path
        d="M14 23 L10 31 L18 32"
        stroke={INK}
        strokeWidth="3.8"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  )
}
