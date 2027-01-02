use super::session::EvalSession;
use crate::stdlib::{self, math, parse_raw_bigint};
use crate::value::{PartyView, TraceEvent, Value};
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::BTreeMap;

impl EvalSession {
    /// Look up a variable in active `using` overrides, current frame locals, and root user scope
    /// (excluding the global stdlib fallback).
    pub fn lookup_user_var(&self, name: &str) -> Option<Value> {
        for u in self.using_stack.iter().rev() {
            if let Some(v) = u.get(name) {
                return Some(v.clone());
            }
        }
        let base = self.frame_bases.last().copied().unwrap_or(0);
        for scope in self.scopes[base..].iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        if base > 0 {
            if let Some(v) = self.scopes[0].get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    /// EVL-28: Dynamically resolve `Z_<n>` / `F_<n>` (integer literal suffix) or
    /// `Z_<ident>` / `F_<ident>` where `<ident>` is bound in user scope to a positive integer.
    pub fn resolve_dynamic_mod_ring(&self, name: &str) -> Option<Value> {
        let suffix = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_"))?;
        if suffix.is_empty() {
            return None;
        }
        if suffix.bytes().all(|b| b.is_ascii_digit()) {
            if let Ok(n) = parse_raw_bigint(suffix) {
                if n.is_positive() {
                    return Some(math::make_mod_ring(n));
                }
            }
            return None;
        }
        if let Some(bound) = self.lookup_user_var(suffix) {
            let modulus = match bound {
                Value::Int(k) if k > 0 => Some(BigInt::from(k)),
                Value::BigInt(b) if b.is_positive() => Some(b),
                _ => None,
            };
            if let Some(m) = modulus {
                return Some(math::make_mod_ring(m));
            }
        }
        None
    }

    pub fn lookup_var(&self, name: &str) -> Option<Value> {
        if let Some(v) = self.lookup_user_var(name) {
            return Some(v);
        }
        if let Some(v) = self.resolve_dynamic_mod_ring(name) {
            return Some(v);
        }
        if let Some(v) = stdlib::lookup_stdlib(name).cloned() {
            return Some(v);
        }
        if name == "declassify" {
            return Some(Value::BuiltinFn("declassify".to_string()));
        }
        None
    }

    pub fn set_var(&mut self, name: String, value: Value) {
        let base = self.frame_bases.last().copied().unwrap_or(0);
        for i in (base..self.scopes.len()).rev() {
            if self.scopes[i].contains_key(&name) {
                if i == 0 {
                    if let Some(&id) = self.vm_fn_ids.get(&name) {
                        if !matches!(&value, Value::BuiltinFn(tag) if tag == &format!("fn:{name}")) {
                            let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                            if id < chunks.len() {
                                chunks[id] = None;
                            }
                            self.invalidate_vm_luts();
                        }
                    } else if !self.vm_lut_watched_globals.is_empty()
                        && self.vm_lut_watched_globals.contains(&name)
                    {
                        self.invalidate_vm_luts();
                    }
                }
                self.scopes[i].insert(name, value);
                return;
            }
        }
        let is_root = self.scopes.len() == 1;
        if is_root {
            if let Some(&id) = self.vm_fn_ids.get(&name) {
                if !matches!(&value, Value::BuiltinFn(tag) if tag == &format!("fn:{name}")) {
                    let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                    if id < chunks.len() {
                        chunks[id] = None;
                    }
                    self.invalidate_vm_luts();
                }
            } else if !self.vm_lut_watched_globals.is_empty()
                && self.vm_lut_watched_globals.contains(&name)
            {
                self.invalidate_vm_luts();
            }
        }
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, value);
        }
    }

    pub fn push_frame(&mut self) {
        let base = self.scopes.len();
        self.frame_bases.push(base);
        self.scopes.push(BTreeMap::new());
    }

    pub fn pop_frame(&mut self) {
        if let Some(base) = self.frame_bases.pop() {
            if base >= 1 {
                self.scopes.truncate(base);
            }
        }
        if self.frame_bases.is_empty() {
            self.frame_bases.push(0);
        }
    }

    pub fn define_local(&mut self, name: String, value: Value) {
        if self.scopes.len() == 1
            && !self.vm_lut_watched_globals.is_empty()
            && self.vm_lut_watched_globals.contains(&name)
        {
            self.invalidate_vm_luts();
        }
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, value);
        }
    }

    pub fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    pub fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    pub fn record_trace(&mut self, kind: &str, detail: String) {
        if self.suppress_logs {
            return;
        }
        self.trace.push(TraceEvent {
            step: self.trace.len(),
            round: self.current_round,
            party: self.current_party.clone(),
            kind: kind.to_string(),
            detail,
        });
    }

    pub fn record_ro_query(&mut self, oracle: &str, input: &str, output: &str) {
        if self.suppress_logs {
            return;
        }
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.ro_queries
                .push((oracle.to_string(), input.to_string(), output.to_string()));
        }
        self.record_trace("ro_query", format!("{oracle}({input}) -> {output}"));
    }
}
