use crate::common::{emit_io_error, level_name, read_source_file};
use crate::render::{render_card, RenderConfig};
use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_ir::{
    lookup_primitive, resolve_primitive, resolve_program_stubs, BurnCause, DiagnosticEnvelope,
    OvenVerdict, PrimitiveInfo, PrimitiveKind, RankedCandidate, RejectedCandidate, ResolveOptions,
    ResolveOutcome, ResolveQuery, ThreatLevel,
};
use proofoven_syntax::{
    Expr, LambdaBody, Level, Param, SourceFile, Span, Spanned, Stmt, StubLaw, TopDecl, TypeExpr,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const LAW_CHECK_TRIALS: usize = 6;
const LAW_BASE_SEED: u64 = 0x5052_4F4F_4630_3031;

/// Concrete counterexample recorded when a runtime-backed candidate violates a behavioral `law`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LawRejection {
    pub candidate: String,
    pub law_name: String,
    pub trial: usize,
    pub inputs: BTreeMap<String, String>,
    pub reason: String,
}

/// Deterministic per-stub resolution record shared identically by `oven resolve --format json` and WASM.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedStubJson {
    pub stub_name: String,
    pub query: ResolveQuery,
    pub outcome: ResolveOutcome,
    pub law_rejections: Vec<LawRejection>,
    pub using_flag: Option<String>,
}

/// Deterministic program-level resolution report shared identically by native CLI & WASM.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolveJsonReport {
    pub ok: bool,
    pub level: String,
    pub allow_legacy: bool,
    pub quantum: bool,
    pub entries: Vec<ResolvedStubJson>,
    pub emit_using: Vec<String>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub error: Option<String>,
}

/// Internal resolution entry carrying AST source span for `--write` materialization.
#[derive(Debug, Clone)]
pub struct ResolvedStubWithSpan {
    pub span: Span,
    pub entry: ResolvedStubJson,
}

/// Full resolution result (both spans for CLI editing and deterministic JSON payload).
#[derive(Debug, Clone)]
pub struct FullResolveOutput {
    pub level: Level,
    pub spans: Vec<ResolvedStubWithSpan>,
    pub json: ResolveJsonReport,
}

/// Map a stdlib primitive name to its canonical `.oven` import module path.
pub fn stdlib_namespace_for_primitive(name: &str) -> &'static str {
    match name {
        "P256" | "P384" | "Ristretto255" | "BLS12_381" => "std.ec",
        "RSA_OAEP" | "RSA_PSS" => "std.pk",
        "SigmaBullets" => "std.zk",
        "TraitorTracing" | "BroadcastEnc" | "IPFE" | "ABE" | "PuncturedPRF" | "VDF" | "TLP"
        | "FROST" | "AdaptorSig" | "PathORAM" => "std.adv",
        "CBC_MAC" | "TripleDES" | "AES_CBC_NoMAC" | "MD5" | "SHA1" | "DES" | "DoubleDES"
        | "RC4" | "AES_ECB" | "TextbookRSA" | "CRC32" => "std.legacy",
        "Caesar" | "Vigenere" | "Affine" | "Substitution" | "Hill" | "RailFence" => {
            "std.classical"
        }
        _ => "std.crypto",
    }
}

/// Map a primitive name from `proofoven-ir` to the runtime identifier bound in `proofoven-eval`.
fn runtime_eval_name(name: &str) -> &str {
    match name {
        "ChaCha20Poly1305" => "ChaCha20_Poly1305",
        other => other,
    }
}

#[derive(Debug, Clone)]
struct StubLawContext {
    module_path: Vec<String>,
    laws: Vec<StubLaw>,
}

fn collect_stub_laws(
    items: &[Spanned<TopDecl>],
    module_path: &[String],
    out: &mut BTreeMap<String, StubLawContext>,
) {
    for item in items {
        match &item.node {
            TopDecl::Stub {
                name, constraints, ..
            } => {
                if !constraints.laws.is_empty() {
                    out.insert(
                        name.clone(),
                        StubLawContext {
                            module_path: module_path.to_vec(),
                            laws: constraints.laws.clone(),
                        },
                    );
                }
            }
            TopDecl::Module { name, body, .. } => {
                let mut next_path = module_path.to_vec();
                next_path.push(name.clone());
                collect_stub_laws(body, &next_path, out);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_stub_laws(body, module_path, out),
            _ => {}
        }
    }
}

fn collect_all_stub_names(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Stub { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_all_stub_names(body, out),
            _ => {}
        }
    }
}

fn expr_mentions_any(expr: &Expr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    match expr {
        Expr::Ident(n) => names.contains(n),
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => false,
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_mentions_any(&expr.node, names),
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_any(&lhs.node, names) || expr_mentions_any(&rhs.node, names)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            expr_mentions_any(&callee.node, names)
                || using.iter().any(|(_, v)| expr_mentions_any(&v.node, names))
                || args.iter().any(|a| expr_mentions_any(&a.value.node, names))
        }
        Expr::Field { base, .. } => expr_mentions_any(&base.node, names),
        Expr::Index { base, index } => {
            expr_mentions_any(&base.node, names) || expr_mentions_any(&index.node, names)
        }
        Expr::Slice { base, start, end } => {
            expr_mentions_any(&base.node, names)
                || start
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
        }
        Expr::Range { start, end, .. } => {
            expr_mentions_any(&start.node, names) || expr_mentions_any(&end.node, names)
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            items.iter().any(|e| expr_mentions_any(&e.node, names))
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|(k, v)| expr_mentions_any(&k.node, names) || expr_mentions_any(&v.node, names)),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            expr_mentions_any(&elem.node, names)
                || expr_mentions_any(&iter.node, names)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_mentions_any(&f.node, names))
        }
        Expr::Lambda { params, body } => {
            params.iter().any(|p| {
                p.default
                    .as_ref()
                    .is_some_and(|d| expr_mentions_any(&d.node, names))
            }) || match body {
                LambdaBody::Expr(e) => expr_mentions_any(&e.node, names),
                LambdaBody::Block(stmts) => stmts.iter().any(|s| stmt_mentions_any(&s.node, names)),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_mentions_any(&cond.node, names)
                || expr_mentions_any(&then_expr.node, names)
                || expr_mentions_any(&else_expr.node, names)
        }
        Expr::Realizes { proto, func } => {
            expr_mentions_any(&proto.node, names) || expr_mentions_any(&func.node, names)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            expr_mentions_any(&construction.node, names)
                || expr_mentions_any(&ideal.node, names)
                || simulator
                    .as_ref()
                    .is_some_and(|s| expr_mentions_any(&s.node, names))
        }
    }
}

fn stmt_mentions_any(stmt: &Stmt, names: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Assign { value, .. }
        | Stmt::Sample { dist: value, .. }
        | Stmt::Recv { source: value, .. }
        | Stmt::Verify { cond: value, .. }
        | Stmt::Assert { cond: value, .. }
        | Stmt::Output(value)
        | Stmt::Deliver { msg: value, .. }
        | Stmt::Send { msg: value, .. }
        | Stmt::Yield(value)
        | Stmt::StepRound { round: value }
        | Stmt::Expr(value) => expr_mentions_any(&value.node, names),
        Stmt::Return(opt) | Stmt::Break(opt) => opt
            .as_ref()
            .is_some_and(|e| expr_mentions_any(&e.node, names)),
        Stmt::Abort(_) | Stmt::Continue => false,
        Stmt::Print(args) | Stmt::Log(args) => {
            args.iter().any(|e| expr_mentions_any(&e.node, names))
        }
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .any(|a| expr_mentions_any(&a.value.node, names)),
        Stmt::For { iter, body, .. } => {
            expr_mentions_any(&iter.node, names)
                || body.iter().any(|s| stmt_mentions_any(&s.node, names))
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            expr_mentions_any(&cond.node, names)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
                || body.iter().any(|s| stmt_mentions_any(&s.node, names))
        }
        Stmt::Loop { body } => body.iter().any(|s| stmt_mentions_any(&s.node, names)),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any(&cond.node, names)
                || then_branch.iter().any(|s| stmt_mentions_any(&s.node, names))
                || else_branch
                    .as_ref()
                    .is_some_and(|b| b.iter().any(|s| stmt_mentions_any(&s.node, names)))
        }
        Stmt::Match { scrutinee, arms } => {
            expr_mentions_any(&scrutinee.node, names)
                || arms
                    .iter()
                    .any(|(_, b)| b.iter().any(|s| stmt_mentions_any(&s.node, names)))
        }
        Stmt::Time { expr, iters, .. } => {
            expr_mentions_any(&expr.node, names)
                || iters
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
        }
        Stmt::BigO { target, vary } => {
            expr_mentions_any(&target.node, names)
                || vary.iter().any(|(_, v)| expr_mentions_any(&v.node, names))
        }
    }
}

fn filter_decl_for_law_scope(
    item: &Spanned<TopDecl>,
    stub_names: &BTreeSet<String>,
) -> Option<Spanned<TopDecl>> {
    let filtered = match &item.node {
        TopDecl::Level(_)
        | TopDecl::Import(_)
        | TopDecl::SecParam { .. }
        | TopDecl::TypeAlias { .. }
        | TopDecl::Struct { .. }
        | TopDecl::Enum { .. }
        | TopDecl::Algebra { .. }
        | TopDecl::SBox { .. }
        | TopDecl::Scheme { .. }
        | TopDecl::SchemeAlias { .. }
        | TopDecl::Impl { .. }
        | TopDecl::Fn { .. } => item.node.clone(),
        TopDecl::Const { value, .. } if !expr_mentions_any(&value.node, stub_names) => {
            item.node.clone()
        }
        TopDecl::Stmt(Stmt::Assign { value, .. })
            if !expr_mentions_any(&value.node, stub_names) =>
        {
            item.node.clone()
        }
        TopDecl::Module {
            attrs,
            name,
            params,
            body,
        } => {
            let inner: Vec<Spanned<TopDecl>> = body
                .iter()
                .filter_map(|d| filter_decl_for_law_scope(d, stub_names))
                .collect();
            TopDecl::Module {
                attrs: attrs.clone(),
                name: name.clone(),
                params: params.clone(),
                body: inner,
            }
        }
        _ => return None,
    };
    Some(Spanned::new(filtered, item.span))
}

fn collect_enclosing_module_scopes(
    items: &[Spanned<TopDecl>],
    module_path: &[String],
    stub_names: &BTreeSet<String>,
    out: &mut Vec<SourceFile>,
) {
    let Some((head, tail)) = module_path.split_first() else {
        return;
    };
    for item in items {
        if let TopDecl::Module { name, body, .. } = &item.node
            && name == head
        {
            let scope_items: Vec<Spanned<TopDecl>> = body
                .iter()
                .filter_map(|d| filter_decl_for_law_scope(d, stub_names))
                .collect();
            if !scope_items.is_empty() {
                out.push(SourceFile {
                    items: scope_items,
                    source: String::new(),
                });
            }
            collect_enclosing_module_scopes(body, tail, stub_names, out);
            return;
        }
    }
}

/// Build the user-defined declaration AST (functions, constants, imports, modules,
/// types, sboxes, etc.) to load into the behavioral-law evaluation session alongside
/// the candidate primitive preamble. Excludes unresolved stubs and top-level
/// statements referencing them so harness evaluation matches file scope.
fn build_law_user_scope(
    ast: &SourceFile,
    module_path: &[String],
) -> (SourceFile, Vec<SourceFile>) {
    let mut stub_names = BTreeSet::new();
    collect_all_stub_names(&ast.items, &mut stub_names);

    let root_items: Vec<Spanned<TopDecl>> = ast
        .items
        .iter()
        .filter_map(|d| filter_decl_for_law_scope(d, &stub_names))
        .collect();
    let user_scope = SourceFile {
        items: root_items,
        source: String::new(),
    };

    let mut enclosing_modules = Vec::new();
    collect_enclosing_module_scopes(&ast.items, module_path, &stub_names, &mut enclosing_modules);
    (user_scope, enclosing_modules)
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }
}

fn format_value_short(v: &Value) -> String {
    match v {
        Value::Bytes(bs) => {
            let mut hex = String::with_capacity(2 + bs.len() * 2);
            hex.push_str("0x");
            for b in bs {
                hex.push_str(&format!("{b:02x}"));
            }
            hex
        }
        other => other.to_display_string(),
    }
}

fn synth_param_value(
    param: &Param,
    info: Option<&PrimitiveInfo>,
    trial: usize,
    rng: &mut SplitMix64,
) -> Value {
    let lower = param.name.to_ascii_lowercase();
    let ty_is_int = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path
                .last()
                .is_some_and(|s| matches!(s.as_str(), "Int" | "Nat" | "i64" | "u64" | "BigInt"))
    );
    let ty_is_bool = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path.last().is_some_and(|s| matches!(s.as_str(), "Bool" | "bool"))
    );
    let ty_is_str = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path.last().is_some_and(|s| matches!(s.as_str(), "Str" | "String"))
    );

    if ty_is_bool {
        return Value::Bool((rng.next_u64() & 1) == 1);
    }
    if ty_is_int {
        return Value::Int(((rng.next_u64() % 1000) + 1) as i128);
    }
    if ty_is_str {
        let len = [4, 8, 12, 16, 20, 24][trial % 6];
        let s: String = rng
            .next_bytes(len)
            .into_iter()
            .map(|b| (b'a' + (b % 26)) as char)
            .collect();
        return Value::Str(s);
    }

    let key_bytes = info
        .map(|i| (i.signature.key_bits as usize) / 8)
        .filter(|&n| n > 0)
        .unwrap_or(32);
    let nonce_bytes = info
        .map(|i| (i.signature.nonce_bits as usize) / 8)
        .filter(|&n| n > 0)
        .unwrap_or(12);
    let kind = info.map(|i| i.kind);
    let prim_name = info.map(|i| i.name).unwrap_or("");

    if matches!(lower.as_str(), "k" | "key" | "sk" | "k1" | "k2")
        || lower.starts_with("key_")
    {
        return Value::Bytes(rng.next_bytes(key_bytes));
    }
    if matches!(lower.as_str(), "n" | "nonce" | "iv" | "n1" | "n2")
        || lower.starts_with("nonce_")
    {
        return Value::Bytes(rng.next_bytes(nonce_bytes));
    }
    if matches!(lower.as_str(), "ad" | "aad") {
        let len = if trial == 0 { 0 } else { (trial * 7) % 32 + 1 };
        return Value::Bytes(rng.next_bytes(len));
    }
    if prim_name == "Paillier"
        && (lower == "m" || lower == "m1" || lower == "m2" || lower == "x" || lower == "y")
    {
        return Value::Int(((rng.next_u64() % 50) + 1) as i128);
    }
    if matches!(kind, Some(PrimitiveKind::BlockCipher))
        && matches!(lower.as_str(), "m" | "pt" | "x" | "block")
    {
        let block_len = if prim_name == "DES" || prim_name == "TripleDES" || prim_name == "DoubleDES"
        {
            8
        } else {
            16
        };
        return Value::Bytes(rng.next_bytes(block_len));
    }

    let msg_len = [16, 0, 1, 32, 47, 64][trial % 6];
    Value::Bytes(rng.next_bytes(msg_len))
}

fn build_law_preamble(stub_name: &str, cand: &RankedCandidate, info: Option<&PrimitiveInfo>) -> String {
    let rt_name = runtime_eval_name(&cand.name);
    let mut src = String::new();
    let ns = stdlib_namespace_for_primitive(rt_name);
    src.push_str(&format!("import {ns}.{rt_name}\n"));
    if stub_name != rt_name {
        src.push_str(&format!("import {ns}.{rt_name} as {stub_name}\n"));
    }

    let key_bits = info.map(|i| i.signature.key_bits).unwrap_or(0);
    let nonce_bits = info.map(|i| i.signature.nonce_bits).unwrap_or(0);
    let out_bits = info.map(|i| i.signature.tag_or_out_bits).unwrap_or(0);
    src.push_str(&format!("key_len = {key_bits}\n"));
    src.push_str(&format!("nonce_len = {nonce_bits}\n"));
    src.push_str(&format!("tag_len = {out_bits}\n"));
    src.push_str(&format!("out_len = {out_bits}\n"));
    src.push_str(&format!("classical_bits = {}\n", cand.classical_bits));
    src.push_str(&format!("quantum_bits = {}\n", cand.quantum_bits));

    match cand.kind {
        PrimitiveKind::Aead => {
            src.push_str(&format!(
                "fn enc(k, n, m, ad):\n  return {rt_name}.encrypt(k, n, ad, m)\n\
                 fn dec(k, n, ct_tag, ad):\n  (ct, tag) = ct_tag\n  return {rt_name}.decrypt(k, n, ad, ct, tag)\n"
            ));
        }
        PrimitiveKind::Hash => {
            if rt_name == "Poseidon2" || rt_name == "Ascon" {
                src.push_str(&format!(
                    "fn hash(m):\n  return {rt_name}.hash(m)\nfn H(m):\n  return {rt_name}.hash(m)\n"
                ));
            } else {
                src.push_str(&format!(
                    "fn hash(m):\n  return {rt_name}(m)\nfn H(m):\n  return {rt_name}(m)\n"
                ));
            }
        }
        PrimitiveKind::Mac => {
            if rt_name == "HMAC_SHA256" {
                src.push_str(
                    "fn mac(k, m):\n  return HMAC_SHA256(k, m)\n\
                     fn verify(k, m, t):\n  return HMAC_SHA256(k, m) == t\n",
                );
            } else {
                src.push_str(&format!(
                    "fn mac(k, m):\n  return {rt_name}.mac(k, m)\n\
                     fn verify(k, m, t):\n  return {rt_name}.verify(k, m, t)\n"
                ));
            }
        }
        PrimitiveKind::BlockCipher => {
            src.push_str(&format!(
                "fn enc(k, m):\n  return {rt_name}.encrypt(k, m)\n\
                 fn dec(k, c):\n  return {rt_name}.decrypt(k, c)\n"
            ));
        }
        PrimitiveKind::StreamCipher | PrimitiveKind::SymEncMode => {
            src.push_str(&format!(
                "fn enc(k, n, m):\n  return {rt_name}.encrypt(k, n, m)\n\
                 fn dec(k, n, c):\n  return {rt_name}.decrypt(k, n, c)\n"
            ));
        }
        PrimitiveKind::Kem => {
            src.push_str(&format!(
                "fn keygen():\n  return {rt_name}.keygen()\n\
                 fn encaps(ek):\n  return {rt_name}.encaps(ek)\n\
                 fn decaps(dk, ct):\n  return {rt_name}.decaps(dk, ct)\n"
            ));
        }
        PrimitiveKind::Pke => {
            src.push_str(&format!(
                "fn keygen():\n  return {rt_name}.keygen()\n\
                 fn enc(pk, m):\n  return {rt_name}.encrypt(pk, m)\n\
                 fn dec(sk, c):\n  return {rt_name}.decrypt(sk, c)\n"
            ));
        }
        _ => {}
    }
    src
}

/// Evaluate all declared behavioral `law <name>(args): <expr>` clauses for a single
/// runtime-backed candidate in `proofoven-eval` across seeded trials, with the
/// original file's user functions, constants, imports, and module scope loaded.
fn check_candidate_laws(
    program_ast: &SourceFile,
    stub_name: &str,
    cand: &RankedCandidate,
    ctx: &StubLawContext,
) -> Result<(), LawRejection> {
    let laws = &ctx.laws;
    if laws.is_empty() {
        return Ok(());
    }
    if cand.is_combinator {
        return Err(LawRejection {
            candidate: cand.name.clone(),
            law_name: laws[0].name.clone(),
            trial: 0,
            inputs: BTreeMap::new(),
            reason: "combinator recipe is not directly executable for behavioral law verification"
                .to_string(),
        });
    }
    if !cand.runtime_backed {
        return Err(LawRejection {
            candidate: cand.name.clone(),
            law_name: laws[0].name.clone(),
            trial: 0,
            inputs: BTreeMap::new(),
            reason: "metadata-only primitive is not runtime-backed in proofoven-eval; cannot verify behavioral law"
                .to_string(),
        });
    }

    let info = lookup_primitive(&cand.name);
    let preamble_src = build_law_preamble(stub_name, cand, info);
    let preamble_ast = match proofoven_syntax::parse(&preamble_src) {
        Ok(ast) => ast,
        Err(errs) => {
            return Err(LawRejection {
                candidate: cand.name.clone(),
                law_name: laws[0].name.clone(),
                trial: 0,
                inputs: BTreeMap::new(),
                reason: format!("internal law harness parse error: {errs:?}"),
            });
        }
    };
    let (user_scope_ast, enclosing_mod_asts) =
        build_law_user_scope(program_ast, &ctx.module_path);

    for (law_idx, law) in laws.iter().enumerate() {
        let trials = if law.params.is_empty() {
            1
        } else {
            LAW_CHECK_TRIALS
        };
        let mut rng = SplitMix64(
            LAW_BASE_SEED
                ^ ((law_idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                ^ (cand.name.len() as u64),
        );

        for trial in 0..trials {
            let mut opts = EvalOptions::default();
            opts.allow_io = false;
            opts.max_steps = 500_000;
            opts.seed = LAW_BASE_SEED.wrapping_add((law_idx as u64) * 100 + trial as u64);

            let mut session = EvalSession::new(opts);
            if !user_scope_ast.items.is_empty()
                && let Err(err) = session.load_file(&user_scope_ast)
            {
                return Err(LawRejection {
                    candidate: cand.name.clone(),
                    law_name: law.name.clone(),
                    trial,
                    inputs: BTreeMap::new(),
                    reason: format!("law harness user-scope setup failed: {err}"),
                });
            }
            for mod_ast in &enclosing_mod_asts {
                if let Err(err) = session.load_file(mod_ast) {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: BTreeMap::new(),
                        reason: format!("law harness module-scope setup failed: {err}"),
                    });
                }
            }
            if let Err(err) = session.load_file(&preamble_ast) {
                return Err(LawRejection {
                    candidate: cand.name.clone(),
                    law_name: law.name.clone(),
                    trial,
                    inputs: BTreeMap::new(),
                    reason: format!("law harness setup failed: {err}"),
                });
            }

            let mut bound_inputs = BTreeMap::new();
            for p in &law.params {
                let val = synth_param_value(p, info, trial, &mut rng);
                bound_inputs.insert(p.name.clone(), format_value_short(&val));
                session.define_local(p.name.clone(), val);
            }

            match session.eval_expr(&law.expr) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!("law `{}` evaluated to `false`", law.name),
                    });
                }
                Ok(other) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!(
                            "law `{}` returned non-boolean value `{}`",
                            law.name,
                            other.to_display_string()
                        ),
                    });
                }
                Err(err) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!("law `{}` raised runtime error: {err}", law.name),
                    });
                }
            }
        }
    }

    Ok(())
}

/// Deterministically resolve all constrained stubs in a `.oven` source string, applying
/// `--quantum` threat elevation and behavioral `law` checking in `proofoven-eval`.
pub fn resolve_source_full(
    source: &str,
    allow_legacy: bool,
    quantum: bool,
    strict: bool,
    auto_resolve: bool,
    require_runtime_backed: bool,
) -> FullResolveOutput {
    let ast = match proofoven_syntax::parse(source) {
        Ok(a) => a,
        Err(errs) => {
            let msg = errs
                .iter()
                .map(|e| e.message.clone())
                .collect::<Vec<_>>()
                .join("; ");
            return FullResolveOutput {
                level: Level::L1,
                spans: Vec::new(),
                json: ResolveJsonReport {
                    ok: false,
                    level: "L1".to_string(),
                    allow_legacy,
                    quantum,
                    entries: Vec::new(),
                    emit_using: Vec::new(),
                    diagnostics: Vec::new(),
                    error: Some(format!("Syntax error in .oven source: {msg}")),
                },
            };
        }
    };

    resolve_ast_full(
        &ast,
        allow_legacy,
        quantum,
        strict,
        auto_resolve,
        require_runtime_backed,
    )
}

pub fn resolve_ast_full(
    ast: &SourceFile,
    allow_legacy: bool,
    quantum: bool,
    strict: bool,
    auto_resolve: bool,
    require_runtime_backed: bool,
) -> FullResolveOutput {
    let opts = ResolveOptions {
        allow_legacy,
        allow_combinators: true,
        require_runtime_backed,
        strict,
        auto_resolve,
    };
    let base_report = resolve_program_stubs(ast, &opts);
    let mut stub_laws = BTreeMap::new();
    collect_stub_laws(&ast.items, &[], &mut stub_laws);

    let mut spans = Vec::new();
    let mut entries = Vec::new();
    let mut emit_using = Vec::new();
    let mut diagnostics = Vec::new();

    // Preserve L3 pinning diagnostics from `resolve_program_stubs`
    for d in &base_report.diagnostics {
        if d.code == "E_L3_UNPINNED_AUTO_RESOLVE" {
            diagnostics.push(d.clone());
        }
    }

    for raw_entry in base_report.entries {
        let mut query = raw_entry.query;
        let mut outcome = if quantum && matches!(query.threat, None | Some(ThreatLevel::Ppt)) {
            query.threat = Some(ThreatLevel::Qpt);
            resolve_primitive(&query)
        } else {
            raw_entry.outcome
        };

        let mut law_rejections = Vec::new();
        if let Some(law_ctx) = stub_laws.get(&raw_entry.stub_name)
            && !law_ctx.laws.is_empty()
            && let ResolveOutcome::Resolved { candidates } = outcome
        {
            let mut surviving = Vec::new();
            for cand in candidates {
                match check_candidate_laws(ast, &raw_entry.stub_name, &cand, law_ctx) {
                    Ok(()) => surviving.push(cand),
                    Err(rej) => law_rejections.push(rej),
                }
            }
            if surviving.is_empty() {
                let mut mus = Vec::new();
                for r in &law_rejections {
                    let tag = format!("law:{}", r.law_name);
                    if !mus.contains(&tag) {
                        mus.push(tag);
                    }
                }
                let rejected_near_misses: Vec<RejectedCandidate> = law_rejections
                    .iter()
                    .map(|r| {
                        let inputs_fmt = if r.inputs.is_empty() {
                            String::new()
                        } else {
                            let pairs: Vec<String> = r
                                .inputs
                                .iter()
                                .map(|(k, v)| format!("{k}={v}"))
                                .collect();
                            format!(" [counterexample: {}]", pairs.join(", "))
                        };
                        let info = lookup_primitive(&r.candidate);
                        RejectedCandidate {
                            name: r.candidate.clone(),
                            kind: info.map(|i| i.kind).unwrap_or(PrimitiveKind::Aead),
                            is_combinator: false,
                            status: info
                                .map(|i| i.status)
                                .unwrap_or(proofoven_ir::PrimitiveStatus::Recommended),
                            failed_constraints: vec![format!("{}{}", r.reason, inputs_fmt)],
                        }
                    })
                    .collect();
                outcome = ResolveOutcome::NoMatch {
                    code: "E_RESOLVE_NO_MATCH".to_string(),
                    minimal_unsat_subset: mus,
                    rejected_near_misses,
                    reason: format!(
                        "All runtime-backed candidates failed behavioral law check(s) for stub `{}`",
                        raw_entry.stub_name
                    ),
                };
            } else {
                for (idx, c) in surviving.iter_mut().enumerate() {
                    c.rank = idx + 1;
                }
                outcome = ResolveOutcome::Resolved {
                    candidates: surviving,
                };
            }
        }

        // Emit outcome diagnostics matching proofoven-ir codes
        match &outcome {
            ResolveOutcome::Resolved { candidates } => {
                if let Some(top) = candidates.first() {
                    let flag = format!("--using {}={}", raw_entry.stub_name, top.name);
                    emit_using.push(flag);
                }
            }
            ResolveOutcome::Impossible {
                code,
                theorem_ref,
                reason,
            } => {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::Burnt,
                        raw_entry.span,
                        format!(
                            "stub '{}' specifies a theoretically impossible primitive ({theorem_ref}): {reason}",
                            raw_entry.stub_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Relax the contradictory cryptographic requirements in the stub specification."),
                );
            }
            ResolveOutcome::LegacyOnly { code, reason, .. } => {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::BurntWeak,
                        raw_entry.span,
                        format!("stub '{}': {reason}", raw_entry.stub_name),
                    )
                    .with_cause(BurnCause::WeakBitSecurity)
                    .with_repair("Upgrade the stub requirements to match a modern Recommended primitive, or pass --allow-legacy for educational analysis."),
                );
            }
            ResolveOutcome::NoMatch {
                code,
                minimal_unsat_subset,
                reason,
                ..
            } => {
                let mut d = DiagnosticEnvelope::error(
                    code.clone(),
                    OvenVerdict::Underbaked,
                    raw_entry.span,
                    format!("stub '{}': {reason}", raw_entry.stub_name),
                )
                .with_cause(BurnCause::CapabilityGap);
                if !minimal_unsat_subset.is_empty() {
                    d = d.with_repair(format!(
                        "Relax at least one constraint in the minimal unsatisfiable subset: [{}]",
                        minimal_unsat_subset.join(", ")
                    ));
                }
                diagnostics.push(d);
            }
        }

        let using_flag = outcome
            .candidates()
            .first()
            .map(|top| format!("--using {}={}", raw_entry.stub_name, top.name));
        let entry = ResolvedStubJson {
            stub_name: raw_entry.stub_name,
            query,
            outcome,
            law_rejections,
            using_flag,
        };
        spans.push(ResolvedStubWithSpan {
            span: raw_entry.span,
            entry: entry.clone(),
        });
        entries.push(entry);
    }

    let ok = diagnostics.is_empty();
    let json = ResolveJsonReport {
        ok,
        level: level_name(base_report.level).to_string(),
        allow_legacy,
        quantum,
        entries,
        emit_using,
        diagnostics,
        error: None,
    };

    FullResolveOutput {
        level: base_report.level,
        spans,
        json,
    }
}

/// Produce byte-identical compact JSON matching `proofoven_wasm::resolve(src, allow_legacy, quantum)`.
pub fn resolve_source_json(source: &str, allow_legacy: bool, quantum: bool) -> String {
    let out = resolve_source_full(source, allow_legacy, quantum, false, false, false);
    serde_json::to_string(&out.json)
        .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#))
}

/// Materialize rank-#1 concrete primitive imports/bindings in place of resolved `stub` blocks.
pub fn materialize_resolved_source(
    source: &str,
    spans: &[ResolvedStubWithSpan],
) -> Result<(String, Vec<(String, String)>), String> {
    let mut edits: Vec<(usize, usize, String, String, String)> = Vec::new();
    for item in spans {
        let Some(top) = item.entry.outcome.candidates().first() else {
            continue;
        };
        let start = item.span.start;
        let end = item.span.end;
        if start > end || end > source.len() || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
            return Err(format!(
                "invalid source span {}..{} for stub `{}`",
                start, end, item.entry.stub_name
            ));
        }

        let replacement = if top.is_combinator {
            let mut lines = vec![format!(
                "// Resolved stub `{}` -> combinator {} (rank #1)",
                item.entry.stub_name, top.name
            )];
            for comp in &top.components {
                let rt = runtime_eval_name(comp);
                let ns = stdlib_namespace_for_primitive(rt);
                lines.push(format!("import {ns}.{rt}"));
            }
            if let Some(first_comp) = top.components.first() {
                let rt = runtime_eval_name(first_comp);
                let ns = stdlib_namespace_for_primitive(rt);
                if rt != item.entry.stub_name {
                    lines.push(format!("import {ns}.{rt} as {}", item.entry.stub_name));
                }
            }
            lines.join("\n")
        } else {
            let rt = runtime_eval_name(&top.name);
            let ns = stdlib_namespace_for_primitive(rt);
            if rt == item.entry.stub_name {
                format!(
                    "// Resolved stub `{}` -> {} (rank #1)\nimport {ns}.{rt}",
                    item.entry.stub_name, top.name
                )
            } else {
                format!(
                    "// Resolved stub `{}` -> {} (rank #1)\nimport {ns}.{rt} as {}",
                    item.entry.stub_name, top.name, item.entry.stub_name
                )
            }
        };

        edits.push((
            start,
            end,
            replacement,
            item.entry.stub_name.clone(),
            top.name.clone(),
        ));
    }

    if edits.is_empty() {
        return Ok((source.to_string(), Vec::new()));
    }

    // Apply edits from end to start so byte offsets remain exact.
    edits.sort_by(|a, b| b.0.cmp(&a.0));
    let mut updated = source.to_string();
    let mut materialized = Vec::with_capacity(edits.len());
    for (start, end, mut rep, stub_name, cand_name) in edits {
        if end < updated.len()
            && !updated[end..].starts_with('\n')
            && !updated[end..].starts_with('\r')
            && !rep.ends_with('\n')
        {
            rep.push('\n');
        }
        updated.replace_range(start..end, &rep);
        materialized.push((stub_name, cand_name));
    }
    materialized.reverse();

    // Verify materialized `.oven` source re-parses cleanly before writing!
    if let Err(errs) = proofoven_syntax::parse(&updated) {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        return Err(format!(
            "materialized `.oven` output failed syntax check: {joined}"
        ));
    }

    Ok((updated, materialized))
}

/// Format resolved entries for rendering in `oven resolve` or `oven bake --suggest-primitives`.
pub fn format_resolve_sections(
    entries: &[ResolvedStubJson],
    cfg: &RenderConfig,
) -> Vec<Vec<String>> {
    let mut sections = Vec::new();
    for entry in entries {
        let mut lines = Vec::new();
        let kind_lbl = entry
            .query
            .kind
            .map(|k| format!(" : {}", k.label()))
            .unwrap_or_default();
        lines.push(format!(
            "{}  {}{kind_lbl}",
            cfg.bold("Stub"),
            cfg.cyan(&entry.stub_name)
        ));

        match &entry.outcome {
            ResolveOutcome::Resolved { candidates } => {
                lines.push(format!(
                    "  Status     {}",
                    cfg.emerald(&format!("✓ {} candidate(s) matched", candidates.len()))
                ));
                for cand in candidates.iter().take(5) {
                    let badge = if cand.is_combinator {
                        "combinator"
                    } else if cand.runtime_backed {
                        "runtime-backed"
                    } else {
                        "metadata-only"
                    };
                    let qbits = if cand.quantum_bits == u16::MAX {
                        "∞".to_string()
                    } else {
                        cand.quantum_bits.to_string()
                    };
                    let cbits = if cand.classical_bits == u16::MAX {
                        "∞".to_string()
                    } else {
                        cand.classical_bits.to_string()
                    };
                    let sh_suffix = match &cand.self_hosted_module {
                        Some(m) => format!(" | self-hosted L3: {m}"),
                        None => String::new(),
                    };
                    lines.push(format!(
                        "  #{} {} [{} | {badge}{sh_suffix} | classical={}b, quantum={}b, tier={}]",
                        cand.rank,
                        cfg.bold(&cand.name),
                        cand.kind.label(),
                        cbits,
                        qbits,
                        cand.perf_tier
                    ));
                    for note in &cand.tradeoff_notes {
                        lines.push(format!("      • {note}"));
                    }
                }
                if let Some(ref flag) = entry.using_flag {
                    lines.push(format!("  Bind Flag  {}", cfg.cyan(flag)));
                }
            }
            ResolveOutcome::Impossible {
                code,
                theorem_ref,
                reason,
            } => {
                lines.push(format!(
                    "  Status     {} ({})",
                    cfg.crimson("✗ THEORETICALLY IMPOSSIBLE"),
                    cfg.crimson(code)
                ));
                lines.push(format!("  Theorem    {theorem_ref}"));
                lines.push(format!("  Reason     {reason}"));
            }
            ResolveOutcome::LegacyOnly {
                code,
                legacy_candidates,
                reason,
            } => {
                lines.push(format!(
                    "  Status     {} ({})",
                    cfg.amber("⚠ LEGACY / BROKEN PRIMITIVES ONLY"),
                    cfg.amber(code)
                ));
                lines.push(format!("  Reason     {reason}"));
                for cand in legacy_candidates.iter().take(5) {
                    lines.push(format!(
                        "  [legacy #{}] {} ({:?})",
                        cand.rank, cand.name, cand.status
                    ));
                }
            }
            ResolveOutcome::NoMatch {
                code,
                minimal_unsat_subset,
                rejected_near_misses,
                reason,
            } => {
                lines.push(format!(
                    "  Status     {} ({})",
                    cfg.amber("◌ NO CATALOG MATCH"),
                    cfg.amber(code)
                ));
                lines.push(format!("  Reason     {reason}"));
                if !minimal_unsat_subset.is_empty() {
                    lines.push(format!(
                        "  Exact MUS  [{}]",
                        minimal_unsat_subset.join(", ")
                    ));
                }
                if !rejected_near_misses.is_empty() {
                    lines.push("  Near-Misses:".to_string());
                    for nm in rejected_near_misses.iter().take(5) {
                        lines.push(format!(
                            "    ✗ {} — failed: {}",
                            nm.name,
                            nm.failed_constraints.join("; ")
                        ));
                    }
                }
            }
        }

        if !entry.law_rejections.is_empty() {
            lines.push(cfg.amber(&format!(
                "  Behavioral Law Rejections ({}):",
                entry.law_rejections.len()
            )));
            for rej in &entry.law_rejections {
                let inputs_str: Vec<String> = rej
                    .inputs
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect();
                lines.push(format!(
                    "    ✗ {} failed `law {}` (trial #{}): {}{}",
                    rej.candidate,
                    rej.law_name,
                    rej.trial,
                    rej.reason,
                    if inputs_str.is_empty() {
                        String::new()
                    } else {
                        format!(" [inputs: {}]", inputs_str.join(", "))
                    }
                ));
            }
        }

        sections.push(lines);
    }
    sections
}

/// CLI entrypoint for `oven resolve <file.oven> [--emit-using] [--write] [--allow-legacy] [--quantum]`.
/// JSON output is selected with the global `--format json` flag.
pub fn cmd_resolve(
    file: &Path,
    emit_using_only: bool,
    write_in_place: bool,
    allow_legacy: bool,
    quantum: bool,
    cfg: &RenderConfig,
) -> i32 {
    let (display, source) = match read_source_file(file) {
        Ok(x) => x,
        Err(msg) => {
            emit_io_error(&file.display().to_string(), &msg, cfg);
            return 1;
        }
    };

    let full = resolve_source_full(&source, allow_legacy, quantum, false, false, false);
    if let Some(ref err) = full.json.error {
        if cfg.is_json() {
            let text = serde_json::to_string(&full.json)
                .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#));
            println!("{text}");
        } else {
            emit_io_error(&display, err, cfg);
        }
        return 1;
    }

    if write_in_place {
        if !full.json.ok {
            if cfg.is_json() {
                let text = serde_json::to_string(&full.json)
                    .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#));
                println!("{text}");
            } else {
                emit_io_error(
                    &display,
                    "cannot --write while one or more stubs failed to resolve",
                    cfg,
                );
            }
            return 1;
        }
        match materialize_resolved_source(&source, &full.spans) {
            Ok((updated, bindings)) => {
                if let Err(e) = fs::write(file, &updated) {
                    emit_io_error(&display, &format!("failed writing `{display}`: {e}"), cfg);
                    return 1;
                }
                if !cfg.is_json() && !emit_using_only && !cfg.quiet {
                    for (stub_name, cand_name) in &bindings {
                        eprintln!(
                            "[resolve --write] Materialized stub `{stub_name}` -> `{cand_name}` in `{display}`"
                        );
                    }
                }
            }
            Err(e) => {
                emit_io_error(&display, &e, cfg);
                return 1;
            }
        }
    }

    let exit_code = if full.json.ok { 0 } else { 1 };

    // Byte-identical JSON parity with `proofoven_wasm::resolve`!
    if cfg.is_json() {
        let text = serde_json::to_string(&full.json)
            .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#));
        println!("{text}");
        return exit_code;
    }

    if emit_using_only {
        if !full.json.emit_using.is_empty() {
            println!("{}", full.json.emit_using.join(" "));
        }
        return exit_code;
    }

    let mut sections = vec![vec![
        format!(
            "Target  {}  ·  Level: {}  ·  Stubs: {}",
            cfg.bold(&display),
            full.json.level,
            full.json.entries.len()
        ),
        format!(
            "Flags   allow_legacy={}  ·  quantum={}{}",
            allow_legacy,
            quantum,
            if write_in_place { "  ·  written=true" } else { "" }
        ),
    ]];

    if full.json.entries.is_empty() {
        sections.push(vec![
            "No constrained `stub` declarations found in this file.".to_string(),
        ]);
    } else {
        sections.extend(format_resolve_sections(&full.json.entries, cfg));
    }

    let (badge, border) = if full.json.ok {
        (cfg.emerald("✓ RESOLVED"), (52, 211, 153))
    } else if full
        .json
        .diagnostics
        .iter()
        .any(|d| d.code == "E_RESOLVE_IMPOSSIBLE_SPEC")
    {
        (cfg.crimson("✗ IMPOSSIBLE"), (239, 68, 68))
    } else {
        (cfg.amber("◌ UNRESOLVED"), (245, 194, 66))
    };

    print!(
        "{}",
        render_card(
            "ProofOven Pillar 6.6 Primitive Resolver",
            &badge,
            &sections,
            cfg,
            Some(border),
        )
    );
    exit_code
}

/// Auto-wiring result returned to `oven roast --auto-resolve` and `oven bake --auto-resolve`.
#[derive(Debug, Clone, Serialize)]
pub struct AutoResolveWiring {
    pub bindings: BTreeMap<String, String>,
    pub using_args: Vec<String>,
    pub banner_lines: Vec<String>,
    pub entries: Vec<ResolvedStubJson>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

/// Resolve constrained stubs for `--auto-resolve` in `roast` or `bake`, enforcing the
/// `E_L3_UNPINNED_AUTO_RESOLVE` pinning gate whenever `eff_level == L3 && strict`.
pub fn run_auto_resolve(
    ast: &SourceFile,
    eff_level: Level,
    strict: bool,
    quantum: bool,
    require_runtime_backed: bool,
    existing_using: &[String],
) -> AutoResolveWiring {
    let full = resolve_ast_full(ast, false, quantum, strict, true, require_runtime_backed);
    let mut diagnostics = full.json.diagnostics;

    // Also enforce L3 strict gate when `--level L3` CLI override elevated an L0/L1/L2 file!
    if eff_level == Level::L3
        && strict
        && !full.spans.is_empty()
        && !diagnostics
            .iter()
            .any(|d| d.code == "E_L3_UNPINNED_AUTO_RESOLVE")
    {
        for item in &full.spans {
            diagnostics.push(
                DiagnosticEnvelope::error(
                    "E_L3_UNPINNED_AUTO_RESOLVE",
                    OvenVerdict::Underbaked,
                    item.span,
                    format!(
                        "L3 strict mode forbids auto-resolving unpinned stub '{}'; pin a concrete primitive before L3 certification",
                        item.entry.stub_name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Run `oven resolve --write` or pin '{}' to a concrete primitive before L3 strict certification.",
                    item.entry.stub_name
                )),
            );
        }
    }

    let mut explicit_keys = std::collections::BTreeSet::new();
    for item in existing_using {
        if let Some((k, _)) = item.split_once('=') {
            explicit_keys.insert(k.trim().to_string());
        }
    }

    let mut bindings = BTreeMap::new();
    let mut using_args = Vec::new();
    let mut banner_lines = Vec::new();
    for entry in &full.json.entries {
        if explicit_keys.contains(&entry.stub_name) {
            continue;
        }
        if let Some(top) = entry.outcome.candidates().first() {
            let rt = runtime_eval_name(&top.name).to_string();
            bindings.insert(entry.stub_name.clone(), top.name.clone());
            using_args.push(format!("{}={rt}", entry.stub_name));
            banner_lines.push(format!(
                "[auto-resolve] Wired stub `{}` -> `{}` (rank #1, --using {}={rt})",
                entry.stub_name, top.name, entry.stub_name
            ));
        }
    }

    AutoResolveWiring {
        bindings,
        using_args,
        banner_lines,
        entries: full.json.entries,
        diagnostics,
    }
}
