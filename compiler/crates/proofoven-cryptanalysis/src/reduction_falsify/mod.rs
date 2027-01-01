//! Exact rational, symbolic, and finite-domain reduction bound falsification.

mod falsify;
mod game_collect;
mod game_eval;
mod rat;
mod status;
mod symbolic;
mod symbolic_eval;

pub use falsify::{falsify_reductions, falsify_reductions_with_status};
pub use rat::{exact_tvd, falsify_finite_bound};
pub use status::{FiniteGameSkipReason, ReductionFalsifyReport, SkippedFiniteGameCheck};
