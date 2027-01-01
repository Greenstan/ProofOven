#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PvTerm {
    Ident(String),
    Const(String),
    Call(String, Vec<PvTerm>),
    Tuple(Vec<PvTerm>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PvFormula {
    Equivalence,
    Implies(Box<PvFormula>, Box<PvFormula>),
    Or(Vec<PvFormula>),
    And(Vec<PvFormula>),
    Not(Box<PvFormula>),
    Event {
        injective: bool,
        name: String,
        args: Vec<PvTerm>,
    },
    Attacker(Vec<PvTerm>),
    Eq(PvTerm, PvTerm),
    Neq(PvTerm, PvTerm),
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}

struct PvParser<'a> {
    input: &'a str,
    pos: usize,
    implies_seen: bool,
}

impl<'a> PvParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input,
            pos: 0,
            implies_seen: false,
        }
    }

    fn rest(&self) -> &'a str {
        &self.input[self.pos..]
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_whitespace() {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn eat_str(&mut self, s: &str) -> bool {
        if self.rest().starts_with(s) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }

    fn eat_keyword(&mut self, kw: &str) -> bool {
        let rest = self.rest();
        if !rest.starts_with(kw) {
            return false;
        }
        let after = &rest[kw.len()..];
        if after
            .chars()
            .next()
            .is_some_and(|c| is_ident_char(c) || c == '-')
        {
            return false;
        }
        self.pos += kw.len();
        true
    }

    fn parse_ident(&mut self) -> Option<String> {
        self.skip_ws();
        let rest = self.rest();
        let mut chars = rest.chars();
        let first = chars.next()?;
        if !is_ident_start(first) {
            return None;
        }
        let mut end = first.len_utf8();
        for ch in chars {
            if is_ident_char(ch) {
                end += ch.len_utf8();
            } else {
                break;
            }
        }
        let ident = rest[..end].to_string();
        self.pos += end;
        Some(ident)
    }

    fn parse_formula(&mut self) -> Option<PvFormula> {
        let f = self.parse_implies()?;
        self.skip_ws();
        if self.pos != self.input.len() {
            return None;
        }
        Some(f)
    }

    fn parse_implies(&mut self) -> Option<PvFormula> {
        let lhs = self.parse_or()?;
        self.skip_ws();
        if self.eat_str("==>") {
            if self.implies_seen {
                return None;
            }
            self.implies_seen = true;
            let rhs = self.parse_or()?;
            self.skip_ws();
            if self.rest().starts_with("==>") {
                return None;
            }
            Some(PvFormula::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Some(lhs)
        }
    }

    fn parse_or(&mut self) -> Option<PvFormula> {
        let mut items = vec![self.parse_and()?];
        loop {
            self.skip_ws();
            if self.eat_str("||") {
                items.push(self.parse_and()?);
            } else {
                break;
            }
        }
        if items.len() == 1 {
            items.pop()
        } else {
            Some(PvFormula::Or(items))
        }
    }

    fn parse_and(&mut self) -> Option<PvFormula> {
        let mut items = vec![self.parse_not()?];
        loop {
            self.skip_ws();
            if self.eat_str("&&") {
                items.push(self.parse_not()?);
            } else {
                break;
            }
        }
        if items.len() == 1 {
            items.pop()
        } else {
            Some(PvFormula::And(items))
        }
    }

    fn parse_not(&mut self) -> Option<PvFormula> {
        self.skip_ws();
        if self.eat_keyword("not") {
            let inner = self.parse_not()?;
            Some(PvFormula::Not(Box::new(inner)))
        } else {
            self.parse_primary()
        }
    }

    fn parse_primary(&mut self) -> Option<PvFormula> {
        self.skip_ws();
        if self.rest().starts_with('(') {
            // Try parenthesized formula first; fall back to parenthesized term comparison
            // (e.g. `(a, b) = (x, y)` or `(x) <> y`).
            let saved_pos = self.pos;
            let saved_imp = self.implies_seen;
            self.pos += 1;
            if let Some(inner) = self.parse_implies() {
                self.skip_ws();
                if self.eat_str(")") {
                    let after_pos = self.pos;
                    let after_imp = self.implies_seen;
                    self.skip_ws();
                    let next_is_cmp = self.rest().starts_with("<>")
                        || (self.rest().starts_with('=')
                            && !self.rest().starts_with("==>")
                            && !self.rest().starts_with("=="));
                    if !next_is_cmp {
                        self.pos = after_pos;
                        self.implies_seen = after_imp;
                        return Some(inner);
                    }
                }
            }
            self.pos = saved_pos;
            self.implies_seen = saved_imp;
            return self.parse_comparison();
        }

        let saved_pos = self.pos;
        if self.eat_keyword("inj-event") {
            self.skip_ws();
            if self.eat_str("(") {
                return self.parse_event_body(true);
            }
            self.pos = saved_pos;
        } else if self.eat_keyword("event") {
            self.skip_ws();
            if self.eat_str("(") {
                return self.parse_event_body(false);
            }
            self.pos = saved_pos;
        } else if self.eat_keyword("attacker") {
            self.skip_ws();
            if self.eat_str("(") {
                let args = self.parse_term_list(false)?;
                self.skip_ws();
                if !self.eat_str(")") {
                    return None;
                }
                return Some(PvFormula::Attacker(args));
            }
            self.pos = saved_pos;
        }

        self.parse_comparison()
    }

    fn parse_event_body(&mut self, injective: bool) -> Option<PvFormula> {
        let name = self.parse_ident()?;
        self.skip_ws();
        let args = if self.eat_str("(") {
            let list = self.parse_term_list(true)?;
            self.skip_ws();
            if !self.eat_str(")") {
                return None;
            }
            list
        } else {
            Vec::new()
        };
        self.skip_ws();
        if !self.eat_str(")") {
            return None;
        }
        Some(PvFormula::Event {
            injective,
            name,
            args,
        })
    }

    fn parse_comparison(&mut self) -> Option<PvFormula> {
        let lhs = self.parse_term()?;
        self.skip_ws();
        if self.eat_str("<>") {
            let rhs = self.parse_term()?;
            Some(PvFormula::Neq(lhs, rhs))
        } else if self.rest().starts_with('=')
            && !self.rest().starts_with("==>")
            && !self.rest().starts_with("==")
        {
            self.pos += 1;
            let rhs = self.parse_term()?;
            Some(PvFormula::Eq(lhs, rhs))
        } else {
            None
        }
    }

    fn parse_term_list(&mut self, allow_empty: bool) -> Option<Vec<PvTerm>> {
        self.skip_ws();
        if self.rest().starts_with(')') {
            return if allow_empty {
                Some(Vec::new())
            } else {
                None
            };
        }
        let mut items = vec![self.parse_term()?];
        loop {
            self.skip_ws();
            if self.eat_str(",") {
                items.push(self.parse_term()?);
            } else {
                break;
            }
        }
        Some(items)
    }

    fn parse_term(&mut self) -> Option<PvTerm> {
        self.skip_ws();
        if self.eat_str("(") {
            let mut items = self.parse_term_list(false)?;
            self.skip_ws();
            if !self.eat_str(")") {
                return None;
            }
            return if items.len() == 1 {
                items.pop()
            } else {
                Some(PvTerm::Tuple(items))
            };
        }
        let name = self.parse_ident()?;
        self.skip_ws();
        if self.eat_str("(") {
            let args = self.parse_term_list(true)?;
            self.skip_ws();
            if !self.eat_str(")") {
                return None;
            }
            Some(PvTerm::Call(name, args))
        } else if self.eat_str("[") {
            self.skip_ws();
            if !self.eat_str("]") {
                return None;
            }
            Some(PvTerm::Const(name))
        } else {
            Some(PvTerm::Ident(name))
        }
    }
}

pub(super) fn parse_proverif_formula(q: &str) -> Option<PvFormula> {
    let cleaned = q
        .trim()
        .trim_end_matches(|c: char| c == '.' || c == ';' || c.is_whitespace());
    if cleaned.is_empty() {
        return None;
    }
    if cleaned.split_whitespace().collect::<Vec<_>>().join(" ") == "Observational equivalence" {
        return Some(PvFormula::Equivalence);
    }
    PvParser::new(cleaned).parse_formula()
}
