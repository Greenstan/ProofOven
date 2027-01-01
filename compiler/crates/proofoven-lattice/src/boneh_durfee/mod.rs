#![forbid(unsafe_code)]

//! Boneh–Durfee small-private-exponent RSA attack (`d < N^0.292`) via the
//! Herrmann–May unravelled linearization of `f(x, y) = 1 + x*(N + 1 + y) (mod e)`,
//! pure-Rust adaptive high-precision LLL, exact bivariate resultant `Res_y(P, Q)`
//! over `Z[x]` via Collins' subresultant PRS, and exact modular root enumeration
//! with quadratic Hensel lifting.
//!
//! Substitution `u = 1 + x*y` reduces `f(x, y)` to `u + A*x` (with `A = N + 1`)
//! and enforces the relation `x*y = u - 1` throughout all `y`-shifts so the
//! shift matrix stays strictly triangular in `(u, x, y)`. After LLL reduction:
//! 1. Short homogeneous degree-1 vectors `a*u + b*x` are checked directly
//!    (fast path for the Wiener regime `d < N^0.25`).
//! 2. Short lattice vectors passing the Howgrave-Graham norm condition are
//!    unscaled, mapped back to exact primitive bivariate polynomials `P(x, y)`
//!    in `Z[x, y]` via `u = 1 + x*y`, and paired to compute `R(x) = Res_y(P, Q)`.
//! 3. Positive integer roots `x0 = k` of `R(x)` in `[1, x_bound]` are recovered
//!    exactly (square-free reduction + small-prime scan + quadratic Hensel lifting),
//!    then `y0 = -(p + q)` is recovered via the modular relation `k*y0 == -(1+k*A) (mod e)`
//!    and/or exact roots of `P(x0, y) = 0`.
//! 4. Every candidate `(p, q, d)` is independently verified against `p > 1`, `q > 1`,
//!    `p * q == n`, `gcd(e, phi(n)) == 1`, and `e * d == 1 (mod phi(n))`.

mod attack;
mod bpoly;
mod hp_lll;
mod roots;
mod upoly;
mod zpoly;

pub use attack::{boneh_durfee_factor, boneh_durfee_factor_with_deadline};
