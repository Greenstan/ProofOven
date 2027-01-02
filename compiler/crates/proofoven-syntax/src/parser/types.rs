use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------------
    // Params & Types
    // ------------------------------------------------------------------

    pub(super) fn parse_param_list(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        if self.expect(TokenKind::LParen, "'('").is_none() {
            return params;
        }
        while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
            if let Some(p) = self.parse_param() {
                params.push(p);
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen, "')'");
        params
    }

    pub(super) fn parse_unparen_param_list(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        while !self.at_line_end() && !self.nesting_limit_hit {
            if let Some(p) = self.parse_param() {
                params.push(p);
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        params
    }

    fn parse_param(&mut self) -> Option<Param> {
        let is_secparam = self.eat_kw("secparam").is_some();
        let is_const = self.eat_kw("const").is_some();
        let name_tok = self.expect_ident("parameter name")?;
        let name = name_tok.node;
        let mut attrs = Vec::new();
        let ty = if self.eat(&TokenKind::Colon).is_some() {
            let parsed_ty = self.parse_type();
            if self.looks_like_type_attr_bracket() {
                attrs = self.parse_inline_bracket_attrs();
            }
            Some(parsed_ty)
        } else {
            None
        };
        let default = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        if is_secparam && default.is_none() {
            self.error_at(
                name_tok.span,
                format!(
                    "secparam parameter `{name}` requires an explicit default value (e.g. `secparam {name} = 128`)"
                ),
                Some(format!("Write `secparam {name} = <value>`; omitting the default silently assumed 128.")),
            );
        }
        Some(Param {
            name,
            ty,
            default,
            is_secparam,
            is_const,
            attrs,
        })
    }

    pub(super) fn parse_type(&mut self) -> TypeExpr {
        let span = self.peek().span;
        if !self.enter_nesting(span, "type") {
            return TypeExpr::Named {
                path: vec!["_".to_string()],
                args: Vec::new(),
            };
        }
        let res = self.parse_type_inner();
        self.leave_nesting();
        res
    }

    fn parse_type_inner(&mut self) -> TypeExpr {
        let base = if self.eat(&TokenKind::LParen).is_some() {
            let mut tys = Vec::new();
            while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
                tys.push(self.parse_type());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RParen, "')'");
            if tys.len() == 1 {
                tys.pop().unwrap_or(TypeExpr::Tuple(Vec::new()))
            } else {
                TypeExpr::Tuple(tys)
            }
        } else {
            let path = self.parse_dot_path();
            if path.is_empty() {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    format!("expected type, found {}", tok.kind.describe()),
                    None,
                );
                return TypeExpr::Named {
                    path: vec!["_".to_string()],
                    args: Vec::new(),
                };
            }
            let head = path.last().map(|s| s.as_str()).unwrap_or("");
            if path.len() == 1 && head == "Bits" && self.eat(&TokenKind::LParen).is_some() {
                let len = if self.eat(&TokenKind::Star).is_some() {
                    None
                } else {
                    Some(Box::new(self.parse_expr()))
                };
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Bits(len)
            } else if path.len() == 1 && head == "Word" && self.eat(&TokenKind::LParen).is_some() {
                let w = self.parse_expr();
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Word(Box::new(w))
            } else if path.len() == 1 && head == "Circuit" && self.eat(&TokenKind::LParen).is_some()
            {
                let first = self.parse_type();
                let (input, output) = if let TypeExpr::Fn { params, ret } = first {
                    let inp = if params.len() == 1 {
                        params.into_iter().next().unwrap()
                    } else {
                        TypeExpr::Tuple(params)
                    };
                    (inp, *ret)
                } else {
                    self.expect(TokenKind::Arrow, "'->'");
                    let out = self.parse_type();
                    (first, out)
                };
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Circuit {
                    input: Box::new(input),
                    output: Box::new(output),
                }
            } else if path.len() == 1 && head == "Fn" && self.eat(&TokenKind::LParen).is_some() {
                let mut params = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
                    params.push(self.parse_type());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
                let ret = if self
                    .expect(TokenKind::Arrow, "'->' in Fn(...) -> Ret type")
                    .is_some()
                {
                    self.parse_type()
                } else {
                    TypeExpr::Named {
                        path: vec!["_".to_string()],
                        args: Vec::new(),
                    }
                };
                TypeExpr::Fn {
                    params,
                    ret: Box::new(ret),
                }
            } else if path.len() == 1 && head == "Share" && self.eat(&TokenKind::LParen).is_some() {
                let inner = self.parse_type();
                self.expect(TokenKind::Comma, "','");
                let threshold = self.parse_expr();
                if self.eat(&TokenKind::Comma).is_some() {
                    let _ = self.expect_ident("share mode");
                }
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Share {
                    inner: Box::new(inner),
                    threshold: Box::new(threshold),
                }
            } else {
                let args = if self.eat(&TokenKind::LParen).is_some() {
                    let mut list = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
                        list.push(self.parse_type_arg());
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'");
                    list
                } else {
                    Vec::new()
                };
                TypeExpr::Named { path, args }
            }
        };

        // Postfix array/list suffixes: `Elem[*]`, `Byte[16]`, `Byte[11][4][4]`, `T[]`
        // Fold right-to-left so `Byte[11][4][4]` has outer length 11 and element `Byte[4][4]`.
        // Do not consume inline attribute brackets like `Byte [constant_time, ddt, lat]`.
        let mut dims: Vec<Option<Box<Spanned<Expr>>>> = Vec::new();
        while self.check(&TokenKind::LBracket)
            && !self.looks_like_type_attr_bracket()
            && !self.nesting_limit_hit
        {
            self.advance(); // '['
            let len = if self.check(&TokenKind::RBracket) {
                None
            } else if self.eat(&TokenKind::Star).is_some() {
                None
            } else {
                Some(Box::new(self.parse_expr()))
            };
            self.expect(TokenKind::RBracket, "']'");
            dims.push(len);
        }
        let mut ty = base;
        for len in dims.into_iter().rev() {
            ty = TypeExpr::Array {
                elem: Box::new(ty),
                len,
            };
        }

        // Function type arrow: `A -> B`
        if self.eat(&TokenKind::Arrow).is_some() {
            let ret = self.parse_type();
            let params = match ty {
                TypeExpr::Tuple(ts) => ts,
                other => vec![other],
            };
            return TypeExpr::Fn {
                params,
                ret: Box::new(ret),
            };
        }
        ty
    }

    fn parse_type_arg(&mut self) -> TypeArg {
        if self.eat(&TokenKind::Star).is_some() {
            TypeArg::Star
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && matches!(self.peek_at(1).kind, TokenKind::Eq)
        {
            let name = match self.advance().kind {
                TokenKind::Ident(s) => s,
                _ => unreachable!(),
            };
            self.advance(); // '='
            let value = self.parse_type_arg_value();
            TypeArg::Named {
                name,
                value: Box::new(value),
            }
        } else {
            self.parse_type_arg_value()
        }
    }

    fn parse_type_arg_value(&mut self) -> TypeArg {
        if self.eat(&TokenKind::Star).is_some() {
            TypeArg::Star
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Plus
                    | TokenKind::Minus
                    | TokenKind::Star
                    | TokenKind::Slash
                    | TokenKind::Percent
                    | TokenKind::Caret
            )
        {
            TypeArg::Type(self.parse_type())
        } else {
            TypeArg::Expr(self.parse_expr())
        }
    }

    pub(super) fn parse_dot_path(&mut self) -> Vec<String> {
        let mut path = Vec::new();
        if let Some(first) = self.expect_ident("identifier") {
            path.push(first.node);
            while self.check(&TokenKind::Dot) {
                if let Some(seg) = self.peek_field_name_at(1) {
                    self.advance(); // '.'
                    self.advance(); // field
                    path.push(seg);
                } else {
                    break;
                }
            }
        }
        path
    }

    fn peek_field_name_at(&self, offset: usize) -> Option<String> {
        match &self.peek_at(offset).kind {
            TokenKind::Ident(s) => Some(s.clone()),
            _ => None,
        }
    }
}
