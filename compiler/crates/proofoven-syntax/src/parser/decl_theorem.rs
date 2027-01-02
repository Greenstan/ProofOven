use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_sketch_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'sketch'
        let name = self.expect_ident("sketch name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        Some(Spanned::new(
            TopDecl::Sketch {
                attrs,
                name,
                params,
                ret,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_lemma_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'lemma'
        let name = self.expect_ident("lemma name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let headers = self.parse_theorem_headers("lemma", &name);
        let proof = if self.eat_kw("proof").is_some() {
            self.parse_proof_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Lemma {
                attrs,
                name,
                params,
                headers,
                proof,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_theorem_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'theorem'
        let name = self.expect_ident("theorem name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let headers = self.parse_theorem_headers("theorem", &name);
        let proof = if self.eat_kw("proof").is_some() {
            self.parse_proof_block()
        } else {
            Vec::new()
        };
        let refine = if self.check_kw("refine")
            && matches!(self.peek_at(1).kind, TokenKind::Colon | TokenKind::LBrace)
        {
            self.advance();
            self.parse_refine_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Theorem {
                attrs,
                name,
                params,
                headers,
                proof,
                refine,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_theorem_headers(&mut self, decl_kind: &str, name: &str) -> TheoremHeaders {
        let mut h = TheoremHeaders::default();
        let mut seen = std::collections::BTreeSet::new();
        self.eat(&TokenKind::Newline);
        let mut indented = false;
        if matches!(self.peek().kind, TokenKind::Indent) && self.is_theorem_header_at(1) {
            self.advance();
            indented = true;
        }
        while self.is_theorem_header_at(0) && !self.nesting_limit_hit {
            let kw_tok = self.advance();
            let kw_span = kw_tok.span;
            let kw = match kw_tok.kind {
                TokenKind::Ident(s) => s,
                _ => break,
            };
            let is_dup = !seen.insert(kw.clone());
            if is_dup {
                let hint = match kw.as_str() {
                    "requires" | "assuming" => {
                        format!("Combine comma-separated items into a single `{kw}` header.")
                    }
                    _ => format!("Specify `{kw}:` at most once per {decl_kind}."),
                };
                self.error_at(
                    kw_span,
                    format!("duplicate `{kw}` header in {decl_kind} `{name}`"),
                    Some(hint),
                );
            }
            match kw.as_str() {
                "requires" => loop {
                    let expr = self.parse_expr();
                    if !is_dup {
                        h.requires.push(expr);
                    }
                    if self.eat(&TokenKind::Comma).is_none() || self.nesting_limit_hit {
                        break;
                    }
                },
                "assuming" => loop {
                    let expr = self.parse_expr();
                    if !is_dup {
                        h.assuming.push(expr);
                    }
                    if self.eat(&TokenKind::Comma).is_none() || self.nesting_limit_hit {
                        break;
                    }
                },
                "threat" => {
                    self.eat(&TokenKind::Colon);
                    let text = self.consume_threat_text();
                    if !is_dup {
                        h.threat = Some(text);
                    }
                }
                "claim" => {
                    self.eat(&TokenKind::Colon);
                    let lhs = self.parse_expr();
                    // Spec 15 D12: contextual `claim: <Scheme> is <Notion>`
                    let claim_expr = if self.eat_kw("is").is_some() {
                        let rhs = self.parse_expr();
                        let sp = lhs.span.merge(rhs.span);
                        Spanned::new(
                            Expr::Binary {
                                op: BinOp::IsNotion,
                                lhs: Box::new(lhs),
                                rhs: Box::new(rhs),
                            },
                            sp,
                        )
                    } else {
                        lhs
                    };
                    if !is_dup {
                        h.claim = Some(claim_expr);
                    }
                }
                "bound" => {
                    self.eat(&TokenKind::Colon);
                    let bound = self.parse_expr();
                    if !is_dup {
                        h.bound = Some(bound);
                    }
                }
                _ => break,
            }
            self.eat_stmt_end();
        }
        if indented {
            self.eat(&TokenKind::Dedent);
        }
        h
    }

    fn is_theorem_header_at(&self, offset: usize) -> bool {
        matches!(
            &self.peek_at(offset).kind,
            TokenKind::Ident(s)
                if matches!(s.as_str(), "requires" | "assuming" | "threat" | "claim" | "bound")
        )
    }
}
