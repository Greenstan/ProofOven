mod core;
mod decls;
mod attrs;
mod decl_items;
mod decl_scheme;
mod decl_scheme_body;
mod decl_stub;
mod decl_reduction;
mod decl_proto;
mod decl_proto_stmt;
mod decl_proto_party;
mod decl_game;
mod decl_scenario;
mod decl_attack;
mod decl_fn;
mod decl_theorem;
mod decl_proof;
mod decl_refine;
mod types;
mod stmt;
mod stmt_assign;
mod stmt_ctrl;
mod pattern;
mod expr;
mod expr_primary;
mod expr_postfix;
mod expr_compound;

use crate::ast::*;
use crate::lexer::{tokenize, Token, TokenKind};

const MAX_PARSE_DEPTH: usize = 256;

pub fn parse(source: &str) -> Result<SourceFile, Vec<ParseError>> {
    let tokens = tokenize(source)?;
    let mut parser = Parser::new(tokens, source);
    let items = parser.parse_source_file();
    if parser.errors.is_empty() {
        Ok(SourceFile {
            items,
            source: source.to_string(),
        })
    } else {
        Err(parser.errors)
    }
}

pub fn parse_expr(source: &str) -> Result<Spanned<Expr>, Vec<ParseError>> {
    let tokens = tokenize(source)?;
    let mut parser = Parser::new(tokens, source);
    parser.skip_layout();
    let expr = parser.parse_expr();
    parser.skip_layout();
    if !parser.is_eof() && !parser.nesting_limit_hit {
        let tok = parser.peek().clone();
        parser.error_at(
            tok.span,
            format!("unexpected trailing token {}", tok.kind.describe()),
            None,
        );
    }
    if parser.errors.is_empty() {
        Ok(expr)
    } else {
        Err(parser.errors)
    }
}

struct Parser<'a> {
    tokens: Vec<Token>,
    pos: usize,
    src: &'a str,
    errors: Vec<ParseError>,
    stop_before_pipe_loss: bool,
    stop_before_by: bool,
    stop_before_comp_close: Option<TokenKind>,
    in_braced_block: bool,
    in_proto_block: bool,
    depth: usize,
    nesting_limit_hit: bool,
    pending_cohorts: Vec<Spanned<CohortDecl>>,
}

