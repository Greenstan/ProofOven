mod builtin_dispatch;
mod compiler;
mod exec;
mod purity;
mod runtime_helpers;
mod types;

#[cfg(test)]
mod tests;

pub use self::compiler::{try_compile_fn, try_compile_fn_with_params};
pub use self::exec::exec_vm;
pub use self::purity::analyze_purity_and_luts;
pub use self::types::{
    has_constant_time_attr, BuiltinCallSite, BuiltinDispatch, BytecodeChunk, Op, VmVal,
    MAX_CALL_DEPTH, MAX_LUT_FUNCTIONS,
};
