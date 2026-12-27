pub mod eval;
pub mod runner;
pub mod stdlib;
pub mod value;

pub use eval::EvalSession;
pub use eval::EvalSession as Session;
pub use proofoven_ir;
pub use proofoven_syntax;
pub use value::*;

use proofoven_syntax::{Expr, SourceFile, Spanned};

/// Execute a parsed `.oven` source file (top-level statements, scenarios, etc.).
pub fn roast_file(ast: &SourceFile, opts: EvalOptions) -> Result<EvalReport, String> {
    let mut session = EvalSession::new(opts);
    let last = session.load_file(ast)?;
    // Execute declared scenarios during roast_file only? No: top-level statements + keep scenarios available.
    // Wait: if the file has top-level `scenario`s and no explicit statements, run tests/scenarios? Better: run top-level file as-is so tests/benches are called via `run_tests`/`run_benches` cleanly.
    Ok(session.to_report(last))
}

/// Evaluate a single `.oven` expression in the context of an optional loaded file.
pub fn eval_expr(
    file: Option<&SourceFile>,
    expr: &Spanned<Expr>,
    opts: EvalOptions,
) -> Result<EvalReport, String> {
    let mut session = EvalSession::new(opts);
    if let Some(ast) = file {
        session.load_file(ast)?;
    }
    let val = session.eval_expr(expr)?;
    Ok(session.to_report(val))
}

/// Execute all inline `test` and `property` blocks in a `.oven` file.
pub fn run_tests(ast: &SourceFile, opts: EvalOptions) -> Result<Vec<TestOutcome>, String> {
    runner::execute_tests(ast, opts)
}

/// Execute all inline `bench` blocks in a `.oven` file.
pub fn run_benches(ast: &SourceFile, opts: EvalOptions) -> Result<Vec<BenchOutcome>, String> {
    runner::execute_benches(ast, opts)
}

/// Run a parallel Rayon sweep of an expression or scenario over `runs` seeded trials.
pub fn run_sweep(
    ast: &SourceFile,
    expr: Option<&Spanned<Expr>>,
    runs: usize,
    opts: EvalOptions,
) -> Result<SweepReport, String> {
    runner::execute_sweep(ast, expr, runs, opts)
}
