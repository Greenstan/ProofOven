use proofoven_syntax::{BinOp, Expr, Pattern, ProtoStmt, SourceFile, Spanned, Stmt, TopDecl};
use proofoven_ir::schemes::{canonical_method_role, SchemeKind};
use proofoven_ir::TypedIr;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Owl-style information-flow security label.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Label {
    Public,
    Secret,
    Declassified,
}

/// Diagnostic finding emitted when a `Secret` value flows to a public sink
/// without cryptographic hiding or explicit `declassify(...)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoFlowFinding {
    pub code: String,
    pub protocol: String,
    pub variable: String,
    pub sink: String,
    pub message: String,
    pub repair_hint: String,
}

/// Summary report returned by the fast information-flow pre-pass.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoFlowReport {
    pub ok: bool,
    pub secret_vars: Vec<String>,
    pub declassified_vars: Vec<String>,
    pub findings: Vec<InfoFlowFinding>,
}

/// Fast `Owl`-style information-flow pre-pass (`< 1 ms` typical).
///
/// Tracks `Secret` inputs, private witnesses, and freshly sampled coins through
/// protocol rounds and `zk_tx` blocks, removing taint when values are hidden
/// via cryptographic operations (encryption, hashing, commitments, group
/// exponentiation, ZKP proving, one-time pad masking, or `declassify(...)`),
/// and flagging `E_INFOFLOW_SECRET_LEAK` on direct leaks to `send`, `output`,
/// or `leak` sinks.
pub fn check_infoflow(source: &SourceFile, ir: &TypedIr) -> InfoFlowReport {
    let mut analyzer = InfoFlowAnalyzer::default();
    for scheme in &ir.schemes {
        if let Some(kind) = scheme.effective_kind {
            analyzer.schemes.insert(
                scheme.qualified_name.clone(),
                SchemeMeta { kind },
            );
        }
    }

    // Seed any ZkTx private witnesses recorded in TypedIr.
    for zk in &ir.zktx_items {
        for wit in &zk.private_witnesses {
            analyzer.secret_vars.insert(wit.clone());
        }
    }

    analyzer.visit_top_decls(&source.items);

    InfoFlowReport {
        ok: analyzer.findings.is_empty(),
        secret_vars: analyzer.secret_vars.into_iter().collect(),
        declassified_vars: analyzer.declassified_vars.into_iter().collect(),
        findings: analyzer.findings,
    }
}

#[derive(Default)]
struct InfoFlowAnalyzer {
    secret_vars: BTreeSet<String>,
    declassified_vars: BTreeSet<String>,
    findings: Vec<InfoFlowFinding>,
    schemes: BTreeMap<String, SchemeMeta>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SchemeMeta {
    kind: SchemeKind,
}

fn split_callee_owner_path(callee: &Expr) -> Option<(Option<String>, String)> {
    match callee {
        Expr::Ident(name) => Some((None, name.clone())),
        Expr::Field { base, field } => {
            let mut segs = Vec::new();
            let mut cur = &base.node;
            loop {
                match cur {
                    Expr::Ident(name) => {
                        segs.push(name.clone());
                        break;
                    }
                    Expr::Field { base: b, field: f } => {
                        segs.push(f.clone());
                        cur = &b.node;
                    }
                    _ => return None,
                }
            }
            segs.reverse();
            Some((Some(segs.join(".")), field.clone()))
        }
        _ => None,
    }
}

fn lookup_scheme_meta<'a>(
    schemes: &'a BTreeMap<String, SchemeMeta>,
    owner: &str,
) -> Option<SchemeMeta> {
    if let Some(meta) = schemes.get(owner) {
        return Some(*meta);
    }
    let suffix = format!(".{owner}");
    let mut matches = schemes
        .iter()
        .filter(|(qualified, _)| qualified.ends_with(&suffix));
    let (_, first) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(*first)
}

/// True when `callee` is a scheme method whose kind semantically blinds its
/// argument (SymEnc/PKE encryption, KEM encapsulation, MAC tagging, hashing,
/// signature creation). Keyed on the declared/inferred scheme kind, never names.
fn is_scheme_hiding_callee(
    callee: &Expr,
    schemes: &BTreeMap<String, SchemeMeta>,
) -> bool {
    let Some((owner, method)) = split_callee_owner_path(callee) else {
        return false;
    };
    let Some(owner) = owner else {
        return false;
    };
    let Some(meta) = lookup_scheme_meta(schemes, &owner) else {
        return false;
    };
    let role = canonical_method_role(&method);
    match (meta.kind, role) {
        (SchemeKind::SymEnc | SchemeKind::PKE, Some("encrypt")) => true,
        (SchemeKind::KEM, Some("encapsulate")) => true,
        (SchemeKind::MAC, Some("tag")) => true,
        (SchemeKind::Hash, Some("hash")) => true,
        (SchemeKind::Sig, Some("sign")) => true,
        _ => false,
    }
}

#[derive(Default, Clone)]
struct ScopeEnv {
    labels: BTreeMap<String, Label>,
    /// Variables freshly sampled via `<-$` (eligible as one-time pad / additive blinding masks).
    fresh_masks: BTreeSet<String>,
}

impl ScopeEnv {
    fn set(&mut self, name: impl Into<String>, label: Label) {
        self.labels.insert(name.into(), label);
    }

    fn get(&self, name: &str) -> Option<Label> {
        self.labels.get(name).copied()
    }
}

impl InfoFlowAnalyzer {
    fn visit_top_decls(&mut self, decls: &[Spanned<TopDecl>]) {
        for item in decls {
            match &item.node {
                TopDecl::Module { body, .. }
                | TopDecl::Scheme { body, .. }
                | TopDecl::Impl { body, .. }
                | TopDecl::Algebra { body, .. } => {
                    self.visit_top_decls(body);
                }
                TopDecl::Protocol {
                    name, params, body, ..
                } => {
                    let mut env = ScopeEnv::default();
                    for p in params {
                        if is_secret_name(&p.name) {
                            env.set(&p.name, Label::Secret);
                            self.secret_vars.insert(p.name.clone());
                        } else {
                            env.set(&p.name, Label::Public);
                        }
                    }
                    self.visit_proto_stmts(name, body, &mut env);
                }
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                    ..
                } => {
                    let mut env = ScopeEnv::default();
                    for p in public_params {
                        env.set(&p.name, Label::Public);
                    }
                    for p in private_params {
                        env.set(&p.name, Label::Secret);
                        self.secret_vars.insert(p.name.clone());
                    }
                    for (k, v) in state {
                        let lbl = self.eval_expr_label(&v.node, &env);
                        env.set(k, lbl);
                        if lbl == Label::Secret {
                            self.secret_vars.insert(k.clone());
                        }
                    }
                    self.visit_stmts(name, None, requires, &mut env);
                }
                TopDecl::Fn {
                    name, params, body, ..
                } => {
                    let mut env = ScopeEnv::default();
                    for p in params {
                        if is_secret_name(&p.name) {
                            env.set(&p.name, Label::Secret);
                            self.secret_vars.insert(p.name.clone());
                        } else {
                            env.set(&p.name, Label::Public);
                        }
                    }
                    self.visit_stmts(name, None, body, &mut env);
                }
                _ => {}
            }
        }
    }

    fn visit_proto_stmts(
        &mut self,
        proto: &str,
        stmts: &[Spanned<ProtoStmt>],
        env: &mut ScopeEnv,
    ) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (k, v) in entries {
                        let lbl = self.eval_expr_label(&v.node, env);
                        env.set(k, lbl);
                        if lbl == Label::Secret {
                            self.secret_vars.insert(k.clone());
                        }
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.visit_proto_stmts(proto, body, env);
                }
                ProtoStmt::LoopRound { var, body, .. } => {
                    // Loop index variables (e.g. `round r in 1..=delta:`) are public counters.
                    let prev = env.labels.insert(var.clone(), Label::Public);
                    self.visit_proto_stmts(proto, body, env);
                    if let Some(old) = prev {
                        env.labels.insert(var.clone(), old);
                    }
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.visit_stmts(proto, Some(party.as_str()), body, env);
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let sink = format!("{from} -> {to}");
                    self.check_sink_expr(proto, &sink, &msg.node, env);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    self.visit_stmts(proto, None, body, env);
                }
                ProtoStmt::Stmt(s) => {
                    self.visit_stmt(proto, None, s, env);
                }
            }
        }
    }

    fn visit_stmts(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmts: &[Spanned<Stmt>],
        env: &mut ScopeEnv,
    ) {
        for s in stmts {
            self.visit_stmt(proto, party, &s.node, env);
        }
    }

    fn visit_stmt(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmt: &Stmt,
        env: &mut ScopeEnv,
    ) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let lbl = self.eval_expr_label(&value.node, env);
                if lbl == Label::Declassified {
                    // Record any declassified source identifier as well.
                    for id in collect_declassified_idents(&value.node) {
                        self.declassified_vars.insert(id);
                    }
                }
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for var in bound {
                    let final_lbl = if lbl == Label::Declassified {
                        self.declassified_vars.insert(var.clone());
                        Label::Declassified
                    } else if lbl == Label::Secret {
                        self.secret_vars.insert(var.clone());
                        Label::Secret
                    } else {
                        Label::Public
                    };
                    env.set(var, final_lbl);
                }
            }
            Stmt::Sample { pattern, dist } => {
                let is_hiding = is_hiding_call(&dist.node, &self.schemes);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for var in bound {
                    if is_hiding {
                        // Calls like `(C_r, wit) <-$ enc.encrypt_batch(...)` produce public
                        // ciphertexts/proofs alongside optional secret witness components.
                        if is_secret_name(&var) {
                            env.set(&var, Label::Secret);
                            self.secret_vars.insert(var);
                        } else {
                            env.set(var, Label::Public);
                        }
                    } else if is_public_coin_challenge(party, &var) {
                        // Verifier public-coin challenge (e.g. `V: c <-$ Z_q` in Sigma protocols).
                        env.set(var, Label::Public);
                    } else {
                        // Direct random sampling (`r <-$ Z_q`, `k <-$ uniform(...)`) creates
                        // a fresh secret coin / one-time pad mask.
                        env.set(&var, Label::Secret);
                        env.fresh_masks.insert(var.clone());
                        self.secret_vars.insert(var);
                    }
                }
            }
            Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for var in bound {
                    env.set(var, Label::Public);
                }
            }
            Stmt::Send { msg, to } => {
                let sink = format!("send({to})");
                self.check_sink_expr(proto, &sink, &msg.node, env);
            }
            Stmt::Output(expr) => {
                self.check_sink_expr(proto, "output", &expr.node, env);
            }
            Stmt::Leak(args) => {
                for arg in args {
                    self.check_sink_expr(proto, "leak", &arg.value.node, env);
                }
            }
            Stmt::For { var, body, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in &bound {
                    env.set(v, Label::Public);
                }
                self.visit_stmts(proto, party, body, env);
            }
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                self.visit_stmts(proto, party, body, env);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_env = env.clone();
                self.visit_stmts(proto, party, then_branch, &mut then_env);
                if let Some(eb) = else_branch {
                    let mut else_env = env.clone();
                    self.visit_stmts(proto, party, eb, &mut else_env);
                    merge_env(env, &then_env);
                    merge_env(env, &else_env);
                } else {
                    merge_env(env, &then_env);
                }
            }
            Stmt::Match { arms, .. } => {
                let base = env.clone();
                for (_, arm_body) in arms {
                    let mut arm_env = base.clone();
                    self.visit_stmts(proto, party, arm_body, &mut arm_env);
                    merge_env(env, &arm_env);
                }
            }
            Stmt::Expr(e) => {
                if is_declassify_call(&e.node) {
                    for id in collect_declassified_idents(&e.node) {
                        self.declassified_vars.insert(id.clone());
                        env.set(id, Label::Declassified);
                    }
                }
            }
            _ => {}
        }
    }

    fn check_sink_expr(&mut self, proto: &str, sink: &str, expr: &Expr, env: &ScopeEnv) {
        match expr {
            Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
                for e in elems {
                    self.check_sink_expr(proto, sink, &e.node, env);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.check_sink_expr(proto, sink, &k.node, env);
                    self.check_sink_expr(proto, sink, &v.node, env);
                }
            }
            _ => {
                let lbl = self.eval_expr_label(expr, env);
                if lbl == Label::Declassified {
                    for id in collect_declassified_idents(expr) {
                        self.declassified_vars.insert(id);
                    }
                    return;
                }
                if lbl == Label::Secret {
                    let var = primary_secret_var(expr, env)
                        .unwrap_or_else(|| expr_short_name(expr));
                    self.secret_vars.insert(var.clone());
                    self.findings.push(InfoFlowFinding {
                        code: "E_INFOFLOW_SECRET_LEAK".to_string(),
                        protocol: proto.to_string(),
                        variable: var.clone(),
                        sink: sink.to_string(),
                        message: format!(
                            "secret variable `{var}` flows directly into `{sink}` in protocol `{proto}` without cryptographic hiding or explicit `declassify(...)`"
                        ),
                        repair_hint: format!(
                            "Hide `{var}` via encryption, commitment, hash, group exponentiation (e.g. `g^{var}`), one-time pad masking, or wrap in `declassify({var})` if intentional."
                        ),
                    });
                }
            }
        }
    }

    fn eval_expr_label(&mut self, expr: &Expr, env: &ScopeEnv) -> Label {
        match expr {
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_) => Label::Public,

            Expr::Ident(name) => {
                if let Some(lbl) = env.get(name) {
                    lbl
                } else if is_secret_name(name) {
                    self.secret_vars.insert(name.clone());
                    Label::Secret
                } else {
                    Label::Public
                }
            }

            Expr::Call { callee, args, .. } => {
                if is_declassify_callee(&callee.node) {
                    for a in args {
                        if let Expr::Ident(id) = &a.value.node {
                            self.declassified_vars.insert(id.clone());
                        }
                    }
                    return Label::Declassified;
                }
                if is_hiding_callee(&callee.node, &self.schemes) {
                    return Label::Public;
                }
                // Non-hiding call propagates secret taint from arguments.
                let mut result = Label::Public;
                for a in args {
                    result = join_label(result, self.eval_expr_label(&a.value.node, env));
                }
                result
            }

            Expr::Binary { op, lhs, rhs } => {
                // Group exponentiation `g^r` hides the exponent.
                if *op == BinOp::Pow {
                    return Label::Public;
                }
                // Elliptic curve scalar multiplication `G * sk` or `Curve.G * sk` hides `sk`.
                if *op == BinOp::Mul && (is_generator_expr(&lhs.node) || is_generator_expr(&rhs.node)) {
                    return Label::Public;
                }
                // One-time pad XOR (`m xor k` or `k xor m`) with a fresh sampled key hides taint.
                if *op == BinOp::Xor
                    && (expr_contains_fresh_mask(&lhs.node, env, &self.schemes)
                        || expr_contains_fresh_mask(&rhs.node, env, &self.schemes))
                {
                    return Label::Public;
                }
                // Additive blinding (`r + c * sk` as in Schnorr) with a fresh sampled mask hides taint.
                if matches!(op, BinOp::Add | BinOp::Sub)
                    && (is_direct_fresh_mask(&lhs.node, env)
                        || is_direct_fresh_mask(&rhs.node, env))
                {
                    return Label::Public;
                }
                let l = self.eval_expr_label(&lhs.node, env);
                let r = self.eval_expr_label(&rhs.node, env);
                join_label(l, r)
            }

            Expr::Unary { expr: inner, .. } => self.eval_expr_label(&inner.node, env),

            Expr::Field { base, .. }
            | Expr::Index { base, .. }
            | Expr::Slice { base, .. } => self.eval_expr_label(&base.node, env),

            Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
                let mut result = Label::Public;
                for item in items {
                    result = join_label(result, self.eval_expr_label(&item.node, env));
                }
                result
            }

            Expr::Map(entries) => {
                let mut result = Label::Public;
                for (k, v) in entries {
                    result = join_label(result, self.eval_expr_label(&k.node, env));
                    result = join_label(result, self.eval_expr_label(&v.node, env));
                }
                result
            }

            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let t = self.eval_expr_label(&then_expr.node, env);
                let e = self.eval_expr_label(&else_expr.node, env);
                join_label(t, e)
            }

            Expr::Card(_) | Expr::Prob(_) | Expr::Realizes { .. } | Expr::Indiff { .. } => {
                Label::Public
            }

            Expr::InlineSample(_) => Label::Secret,

            Expr::Range { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::Lambda { .. } => Label::Public,
        }
    }
}

fn join_label(a: Label, b: Label) -> Label {
    match (a, b) {
        (Label::Secret, _) | (_, Label::Secret) => Label::Secret,
        (Label::Declassified, _) | (_, Label::Declassified) => Label::Declassified,
        (Label::Public, Label::Public) => Label::Public,
    }
}

fn merge_env(target: &mut ScopeEnv, branch: &ScopeEnv) {
    for (k, &v) in &branch.labels {
        let merged = match target.labels.get(k).copied() {
            Some(existing) => join_label(existing, v),
            None => v,
        };
        target.labels.insert(k.clone(), merged);
    }
    for m in &branch.fresh_masks {
        target.fresh_masks.insert(m.clone());
    }
}

fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn is_public_coin_challenge(party: Option<&str>, var: &str) -> bool {
    let is_verifier = matches!(party, Some("V" | "Verifier" | "verifier"));
    let lower = var.to_ascii_lowercase();
    is_verifier && matches!(lower.as_str(), "c" | "e" | "chal" | "challenge")
}

/// Identifies variable names that denote secret cryptographic material by convention.
pub fn is_secret_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "sk" | "secret"
            | "key"
            | "k"
            | "r"
            | "nonce"
            | "wit"
            | "witness"
            | "trapdoor"
            | "td"
            | "seed"
            | "priv"
            | "private_key"
            | "secret_key"
    ) || lower.starts_with("sk_")
        || lower.starts_with("k_")
        || lower.starts_with("secret_")
        || lower.starts_with("priv_")
        || lower.starts_with("private_")
        || lower.starts_with("honest_")
        || lower.starts_with("nonce_")
        || lower.starts_with("wit_")
        || lower.starts_with("witness_")
        || lower.starts_with("key_")
        || lower.contains("_secret")
        || lower.ends_with("_sk")
        || lower.ends_with("_priv")
        || lower.ends_with("_nonce")
        || lower.ends_with("_key")
}

fn callee_path(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => {
            let prefix = callee_path(&base.node);
            if prefix.is_empty() {
                field.clone()
            } else {
                format!("{prefix}.{field}")
            }
        }
        _ => String::new(),
    }
}

fn is_declassify_callee(callee: &Expr) -> bool {
    let path = callee_path(callee);
    let last = path.rsplit('.').next().unwrap_or(&path);
    last.eq_ignore_ascii_case("declassify")
}

fn is_declassify_call(expr: &Expr) -> bool {
    matches!(expr, Expr::Call { callee, .. } if is_declassify_callee(&callee.node))
}

fn is_hiding_call(expr: &Expr, schemes: &BTreeMap<String, SchemeMeta>) -> bool {
    matches!(expr, Expr::Call { callee, .. } if is_hiding_callee(&callee.node, schemes))
}

fn is_hiding_callee(callee: &Expr, schemes: &BTreeMap<String, SchemeMeta>) -> bool {
    if is_scheme_hiding_callee(callee, schemes) {
        return true;
    }
    let path = callee_path(callee);
    let last = path.rsplit('.').next().unwrap_or(&path);
    let lower_path = path.to_ascii_lowercase();
    let lower_last = last.to_ascii_lowercase();

    // Hashing / ROM / KDF
    if matches!(
        last,
        "H" | "RO" | "Hash" | "SHA256" | "SHA3" | "SHA512" | "BLAKE3" | "Blake3" | "Keccak"
    ) || lower_last.starts_with("sha")
        || lower_last.starts_with("blake")
        || lower_last.starts_with("hash")
        || lower_last.starts_with("kdf")
        || lower_last.starts_with("prf")
        || lower_last.starts_with("hmac")
    {
        return true;
    }

    // Encryption / AEAD / symmetric cipher / threshold combine
    if lower_last.starts_with("aes")
        || lower_last.starts_with("chacha")
        || lower_last.starts_with("encrypt")
        || lower_last.starts_with("enc_")
        || lower_last.starts_with("decrypt")
        || lower_last.starts_with("dec_")
        || lower_last.starts_with("seal")
        || lower_last.starts_with("aead")
        || lower_last.starts_with("partial_dec")
        || lower_last.starts_with("combine_dlog")
        || lower_last.starts_with("rerand")
        || lower_last.starts_with("hom_")
        || lower_path.contains("enc.encrypt")
    {
        return true;
    }

    // Commitments / ZKP / Signatures / MACs / Keygen
    if lower_last.starts_with("commit")
        || lower_last == "com"
        || lower_last.starts_with("prove")
        || lower_last.starts_with("sim_prove")
        || lower_last.starts_with("sign")
        || lower_last.starts_with("mac")
        || lower_last.starts_with("tag")
        || lower_path.contains("zkp.prove")
    {
        return true;
    }

    false
}

fn is_generator_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => matches!(s.as_str(), "g" | "G" | "gen" | "base"),
        Expr::Field { field, .. } => matches!(field.as_str(), "g" | "G" | "gen" | "base"),
        _ => false,
    }
}

fn is_direct_fresh_mask(expr: &Expr, env: &ScopeEnv) -> bool {
    matches!(expr, Expr::Ident(name) if env.fresh_masks.contains(name))
}

fn expr_contains_fresh_mask(
    expr: &Expr,
    env: &ScopeEnv,
    schemes: &BTreeMap<String, SchemeMeta>,
) -> bool {
    match expr {
        Expr::Ident(name) => env.fresh_masks.contains(name),
        Expr::Unary { expr: inner, .. } => expr_contains_fresh_mask(&inner.node, env, schemes),
        Expr::Index { base, .. } | Expr::Slice { base, .. } | Expr::Field { base, .. } => {
            expr_contains_fresh_mask(&base.node, env, schemes)
        }
        Expr::Call { callee, .. } => {
            // Output of a PRF/hash/KDF keyed by a fresh mask is also a valid OTP pad.
            is_hiding_callee(&callee.node, schemes)
        }
        _ => false,
    }
}

fn collect_declassified_idents(expr: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    match expr {
        Expr::Call { callee, args, .. } if is_declassify_callee(&callee.node) => {
            for a in args {
                if let Expr::Ident(id) = &a.value.node {
                    out.push(id.clone());
                }
            }
        }
        _ => {}
    }
    out
}

fn primary_secret_var(expr: &Expr, env: &ScopeEnv) -> Option<String> {
    match expr {
        Expr::Ident(name) => {
            if env.get(name) == Some(Label::Secret) || (env.get(name).is_none() && is_secret_name(name)) {
                Some(name.clone())
            } else {
                None
            }
        }
        Expr::Unary { expr: inner, .. } => primary_secret_var(&inner.node, env),
        Expr::Binary { lhs, rhs, .. } => {
            primary_secret_var(&lhs.node, env).or_else(|| primary_secret_var(&rhs.node, env))
        }
        Expr::Field { base, .. } | Expr::Index { base, .. } | Expr::Slice { base, .. } => {
            primary_secret_var(&base.node, env)
        }
        Expr::Call { args, .. } => args
            .iter()
            .find_map(|a| primary_secret_var(&a.value.node, env)),
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => primary_secret_var(&then_expr.node, env)
            .or_else(|| primary_secret_var(&else_expr.node, env)),
        _ => None,
    }
}

fn expr_short_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_short_name(&base.node)),
        Expr::Call { callee, .. } => format!("{}(...)", callee_path(&callee.node)),
        _ => "<secret_expr>".to_string(),
    }
}
