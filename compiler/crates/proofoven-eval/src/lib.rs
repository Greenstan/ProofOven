#![forbid(unsafe_code)]

pub mod ct_audit;
pub mod eval;
pub mod gpu_kernels;
pub mod namespace;
pub mod runner;
pub mod stdlib;
pub mod value;
pub mod vm;

pub use eval::EvalSession;
pub use eval::EvalSession as Session;
pub use proofoven_ir;
pub use proofoven_syntax;
pub use stdlib::meta::{
    all_primitive_meta, lookup_primitive_meta, PrimitiveMeta, SecurityStatus,
};
pub use value::*;

use proofoven_syntax::{Expr, SourceFile, Spanned};

/// Execute a parsed `.oven` source file (top-level statements, scenarios, etc.).
pub fn roast_file(ast: &SourceFile, opts: EvalOptions) -> Result<EvalReport, String> {
    roast_file_inner(ast, opts, true)
}

/// Execute a parsed `.oven` source file strictly with the AST tree-walker (bypassing the VM).
pub fn roast_file_ast_only(ast: &SourceFile, opts: EvalOptions) -> Result<EvalReport, String> {
    roast_file_inner(ast, opts, false)
}

fn roast_file_inner(
    ast: &SourceFile,
    opts: EvalOptions,
    use_vm: bool,
) -> Result<EvalReport, String> {
    let mut session = EvalSession::new(opts).with_vm(use_vm);
    let mut last = session.load_file(ast)?;
    if let Some(target_name) = session.opts.scenario_filter.clone() {
        let sc = session
            .scenarios
            .iter()
            .find(|s| s.name == target_name)
            .cloned()
            .ok_or_else(|| {
                let available: Vec<&str> =
                    session.scenarios.iter().map(|s| s.name.as_str()).collect();
                format!(
                    "scenario '{target_name}' not found (available: [{}])",
                    available.join(", ")
                )
            })?;
        last = session.run_scenario(&sc)?;
    } else if (!session.opts.input_overrides.is_empty()
        || session.opts.random_inputs
        || session.opts.gen_override.is_some())
        && !session.scenarios.is_empty()
    {
        let scenarios = session.scenarios.clone();
        for sc in &scenarios {
            last = session.run_scenario(sc)?;
        }
    }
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
