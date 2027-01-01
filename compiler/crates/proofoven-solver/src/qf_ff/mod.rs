#![forbid(unsafe_code)]

//! Pure-Rust Finite-Field (`QF_FF`) Polynomial System Solver over `F_p`.
//!
//! Provides sparse multivariate polynomials in `grevlex` monomial order,
//! bounded Buchberger Gröbner basis computation (with Buchberger's first
//! criterion and exact Hilbert Nullstellensatz `1 in G` UNSAT detection),
//! univariate root finding over `F_p` via exact polynomial GCD + deterministic
//! Cantor-Zassenhaus splitting, recursive back-substitution, and witness
//! uniqueness checking for nonlinear R1CS/PLONKish circuits.

mod ac4;
mod ac4_point;
mod ac4_sparse;
mod ac4_universal;
mod ac4_universal_fd;
mod ac4_universal_probe;
mod field;
mod groebner;
mod monomial;
mod poly;
mod solver;
mod univariate;

pub use ac4::{Ac4Result, solve_ac4_linear_first};
pub use field::{is_prime_bigint, mod_add, mod_inv, mod_mul, mod_neg, mod_norm, mod_sub};
pub use groebner::{GroebnerResult, groebner_basis};
pub use monomial::Monomial;
pub use poly::FpPoly;
pub use solver::{QfFfResult, UniquenessResult, check_qfff_uniqueness, solve_qfff};
pub use univariate::univariate_roots;
