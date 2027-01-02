use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_secparam_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'secparam'
        let name_tok = self.expect_ident("security parameter name")?;
        let name = name_tok.node;
        let default = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!(
                    "`secparam {name}` requires an explicit default value (e.g. `secparam {name} = 128`)"
                ),
                Some(format!("Write `secparam {name} = <value>`; omitting the default silently assumed 128.")),
            );
            None
        };
        Some(Spanned::new(
            TopDecl::SecParam { name, default },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_const_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'const'
        let name = self.expect_ident("constant name")?.node;
        let ty = if self.eat(&TokenKind::Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        self.expect(TokenKind::Eq, "'='");
        let value = self.parse_expr();
        Some(Spanned::new(
            TopDecl::Const { name, ty, value },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_field_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'field'
        let name = self.expect_ident("field name")?.node;
        self.expect(TokenKind::Eq, "'='");
        let value = self.parse_expr();
        Some(Spanned::new(
            TopDecl::Const {
                name,
                ty: None,
                value,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_type_alias_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'type'
        let name = self.expect_ident("type name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let target = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        Some(Spanned::new(
            TopDecl::TypeAlias {
                name,
                params,
                target,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_struct_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'struct'
        let name = self.expect_ident("struct name")?.node;
        let mut fields = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(fname) = self.expect_ident("field name") {
                    self.expect(TokenKind::Colon, "':'");
                    let fty = self.parse_type();
                    fields.push((fname.node, fty));
                } else {
                    break;
                }
                if self.eat(&TokenKind::Comma).is_none() {
                    self.eat(&TokenKind::Semicolon);
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.is_eof() {
                    self.advance();
                }
            }
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(fname) = self.expect_ident("field name") {
                        self.expect(TokenKind::Colon, "':'");
                        let fty = self.parse_type();
                        fields.push((fname.node, fty));
                    } else {
                        self.sync_to_next_stmt();
                    }
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.is_eof() {
                        let tok = self.advance();
                        if self.errors.len() == errs_before {
                            self.error_at(
                                tok.span,
                                format!("unexpected token {}", tok.kind.describe()),
                                None,
                            );
                        }
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        }
        Some(Spanned::new(
            TopDecl::Struct {
                attrs,
                name,
                fields,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_enum_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'enum'
        let name = self.expect_ident("enum name")?.node;
        let mut variants = Vec::new();
        let parse_variant = |p: &mut Parser<'_>| -> Option<(String, Vec<TypeExpr>)> {
            p.eat(&TokenKind::Pipe);
            let vname = p.expect_ident("variant name")?.node;
            let mut tys = Vec::new();
            if p.eat(&TokenKind::LParen).is_some() {
                while !p.check(&TokenKind::RParen) && !p.is_eof() {
                    tys.push(p.parse_type());
                    if p.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                p.expect(TokenKind::RParen, "')'");
            }
            Some((vname, tys))
        };

        let errs_before = self.errors.len();
        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(v) = parse_variant(self) {
                    variants.push(v);
                } else {
                    break;
                }
                self.eat(&TokenKind::Comma);
                self.eat(&TokenKind::Semicolon);
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.is_eof() {
                    self.advance();
                }
            }
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_loop = self.errors.len();
                    if let Some(v) = parse_variant(self) {
                        variants.push(v);
                    } else {
                        self.sync_to_next_stmt();
                    }
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.is_eof() {
                        let tok = self.advance();
                        if self.errors.len() == errs_loop {
                            self.error_at(
                                tok.span,
                                format!("unexpected token {}", tok.kind.describe()),
                                None,
                            );
                        }
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        }
        if variants.is_empty() && self.errors.len() == errs_before {
            self.error_at(
                start.merge(self.prev_span()),
                format!("enum `{name}` must declare at least one variant"),
                Some(format!("Add at least one variant inside `enum {name}:`.")),
            );
        }
        Some(Spanned::new(
            TopDecl::Enum {
                attrs,
                name,
                variants,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_algebra_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'algebra'
        let name = self.expect_ident("algebra name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let mut bounds = Vec::new();
        let mut alias = None;
        let mut body = Vec::new();
        let mut had_colon_or_brace = false;
        let errs_before = self.errors.len();

        if self.eat(&TokenKind::Eq).is_some() {
            alias = Some(self.parse_type());
        } else if self.check(&TokenKind::Colon) {
            had_colon_or_brace = true;
            // Either `algebra G : PrimeOrderGroup(lambda)` (bound) or `algebra G:\n  ...` (body).
            if matches!(self.peek_at(1).kind, TokenKind::Newline) {
                body = self.parse_top_decl_block();
            } else {
                self.advance(); // ':'
                let bound_start = self.peek().span.start;
                let _ = self.parse_type();
                let bound_end = self.prev_span().end;
                let bound_text = self.slice_tokens_text(bound_start, bound_end);
                if !bound_text.trim().is_empty() && bound_end > bound_start {
                    bounds.push(bound_text);
                }
                while self.eat(&TokenKind::Plus).is_some() || self.eat(&TokenKind::Comma).is_some() {
                    let bs = self.peek().span.start;
                    let _ = self.parse_type();
                    let be = self.prev_span().end;
                    let bt = self.slice_tokens_text(bs, be);
                    if !bt.trim().is_empty() && be > bs {
                        bounds.push(bt);
                    }
                }
                if self.eat(&TokenKind::Eq).is_some() {
                    alias = Some(self.parse_type());
                } else if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
                    body = self.parse_top_decl_block();
                }
            }
        } else if self.check(&TokenKind::LBrace) {
            had_colon_or_brace = true;
            body = self.parse_top_decl_block();
        }

        if had_colon_or_brace
            && bounds.is_empty()
            && alias.is_none()
            && body.is_empty()
            && self.errors.len() == errs_before
        {
            self.error_at(
                start.merge(self.prev_span()),
                format!("algebra `{name}` declaration requires a bound, alias, or non-empty body"),
                Some(format!(
                    "Write `algebra {name} : PrimeOrderGroup(lambda)` or `algebra {name} = Ristretto255`."
                )),
            );
        }

        Some(Spanned::new(
            TopDecl::Algebra {
                attrs,
                name,
                params,
                bounds,
                alias,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_sbox_decl(&mut self, mut attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'sbox'
        let name = self.expect_ident("sbox name")?.node;
        let params_span_start = self.peek().span;
        let params = self.parse_param_list();
        let param_count = params.len();
        let mut params_iter = params.into_iter();
        let param = params_iter.next().unwrap_or(Param {
            name: "x".to_string(),
            ty: None,
            default: None,
            is_secparam: false,
            is_const: false,
            attrs: Vec::new(),
        });
        if param_count > 1 {
            let params_span_end = self.prev_span();
            self.error_at(
                params_span_start.merge(params_span_end),
                format!(
                    "sbox `{name}` accepts exactly one parameter, found {param_count}"
                ),
                Some("Declare an sbox with a single parameter, e.g. `sbox S(x: Byte) -> Byte = [...]`.".to_string()),
            );
        }
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        attrs.extend(self.parse_inline_bracket_attrs());
        // DCL-14: parse (and preserve) the optional `where` binding list. Each
        // binding is `name = expr`; the final `=` introducing the table/body is
        // left unconsumed so `where x = 5 = [...]` is not misparsed.
        let mut where_binds: Vec<(String, Spanned<Expr>)> = Vec::new();
        if self.eat_kw("where").is_some() {
            loop {
                let Some(bname) = self.expect_ident("where binding name") else {
                    break;
                };
                self.expect(TokenKind::Eq, "'=' in `where` binding");
                let value = self.parse_expr();
                if where_binds.iter().any(|(n, _)| n == &bname.node) {
                    self.error_at(
                        bname.span.merge(value.span),
                        format!("duplicate `where` binding `{}` in sbox `{name}`", bname.node),
                        Some("Rename or remove the duplicate sbox `where` binding.".to_string()),
                    );
                }
                where_binds.push((bname.node, value));
                if self.eat(&TokenKind::Comma).is_some() {
                    continue;
                }
                break;
            }
        }
        let mut table = None;
        let mut body = Vec::new();
        if self.eat(&TokenKind::Eq).is_some() {
            if self.eat(&TokenKind::LBracket).is_some() {
                let mut elems = Vec::new();
                while !self.check(&TokenKind::RBracket) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    elems.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                    if self.pos == before {
                        self.advance();
                    }
                }
                self.expect(TokenKind::RBracket, "']'");
                table = Some(elems);
            } else {
                let expr = self.parse_expr();
                let sp = expr.span;
                body.push(Spanned::new(Stmt::Expr(expr), sp));
            }
        } else {
            body = self.parse_stmt_block();
        }
        Some(Spanned::new(
            TopDecl::SBox {
                attrs,
                name,
                param,
                ret,
                where_binds,
                table,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }
}
