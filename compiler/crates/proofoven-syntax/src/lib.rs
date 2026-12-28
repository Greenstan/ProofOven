#![forbid(unsafe_code)]

pub mod ast;
pub mod fmt;
pub mod keywords;
pub mod lexer;
pub mod parser;

pub use ast::*;

/// Parse a complete `.oven` source file into an AST.
pub fn parse(source: &str) -> Result<SourceFile, Vec<ParseError>> {
    parser::parse(source)
}

/// Parse a single `.oven` expression (used by `oven eval` and `oven repl`).
pub fn parse_expr(source: &str) -> Result<Spanned<Expr>, Vec<ParseError>> {
    parser::parse_expr(source)
}

/// Format an `.oven` source file losslessly.
pub fn format_source(source: &str) -> Result<String, Vec<ParseError>> {
    fmt::format_source(source)
}
