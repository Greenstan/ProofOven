//! Standalone Lean 4 V3 module emitter (`emit_lean_v3_check_module`).

use super::types::{AlgRule, CoreExpr, CoreStepV3, CoreStmt, ProofCertificateV3};

/// Sanitize untrusted metadata before interpolation into a Lean 4 block comment.
/// Strips nested comment openers/closers (`/-`, `-/`) so a crafted theorem/instance name
/// cannot close the generated comment and inject Lean commands before `#print axioms`.
pub(crate) fn sanitize_lean_block_comment_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '/' && chars.peek() == Some(&'-') {
            out.push_str("/ -");
            chars.next();
        } else if ch == '-' && chars.peek() == Some(&'/') {
            out.push_str("- /");
            chars.next();
        } else if ch == '\n' || ch == '\r' {
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
    out
}

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn emit_lean_expr(e: &CoreExpr) -> String {
    match e {
        CoreExpr::Var(v) => format!("(.var {})", lean_quote(v)),
        CoreExpr::BoolLit(b) => format!("(.boolLit {})", if *b { "true" } else { "false" }),
        CoreExpr::NatLit(n) => format!("(.natLit {})", n),
        CoreExpr::AdvInit => ".advInit".to_string(),
        CoreExpr::GGen => ".gGen".to_string(),
        CoreExpr::GExp(a) => format!("(.gExp {})", emit_lean_expr(a)),
        CoreExpr::GMul(a, b) => format!("(.gMul {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::GPow(a, b) => format!("(.gPow {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::GInv(a) => format!("(.gInv {})", emit_lean_expr(a)),
        CoreExpr::NatAdd(a, b) => format!("(.natAdd {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::NatMul(a, b) => format!("(.natMul {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::Pair(a, b) => format!("(.pair {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::Fst(a) => format!("(.fst {})", emit_lean_expr(a)),
        CoreExpr::Snd(a) => format!("(.snd {})", emit_lean_expr(a)),
        CoreExpr::Ite(c, t, f) => format!(
            "(.ite {} {} {})",
            emit_lean_expr(c),
            emit_lean_expr(t),
            emit_lean_expr(f)
        ),
        CoreExpr::EqBool(a, b) => format!("(.eqBool {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::EqGroup(a, b) => {
            format!("(.eqGroup {} {})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CoreExpr::WrongOp { tag, args } => {
            let emitted_args: Vec<String> = args.iter().map(emit_lean_expr).collect();
            format!(
                "(.wrongOp {} [{}])",
                lean_quote(tag),
                emitted_args.join(", ")
            )
        }
    }
}

fn emit_lean_stmt(s: &CoreStmt) -> String {
    match s {
        CoreStmt::SampleScalar { var } => format!(".sampleScalar {}", lean_quote(var)),
        CoreStmt::SampleBool { var } => format!(".sampleBool {}", lean_quote(var)),
        CoreStmt::LetBind { var, expr } => {
            format!(".letBind {} {}", lean_quote(var), emit_lean_expr(expr))
        }
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => format!(
            ".advChoose {} {} {} {} {}",
            lean_quote(m0),
            lean_quote(m1),
            lean_quote(st_out),
            emit_lean_expr(st_in),
            emit_lean_expr(arg)
        ),
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => format!(
            ".advGuess {} {} {} {} {}",
            lean_quote(out),
            lean_quote(st_out),
            emit_lean_expr(st_in),
            emit_lean_expr(c1),
            emit_lean_expr(c2)
        ),
        CoreStmt::ReturnBool { expr } => format!(".returnBool {}", emit_lean_expr(expr)),
    }
}

fn emit_lean_alg_rule(rule: AlgRule) -> &'static str {
    match rule {
        AlgRule::GenPowToExp => ".genPowToExp",
        AlgRule::PowExp => ".powExp",
        AlgRule::MulExp => ".mulExp",
        AlgRule::FstPair => ".fstPair",
        AlgRule::SndPair => ".sndPair",
        AlgRule::GMulComm => ".gMulComm",
        AlgRule::NatMulComm => ".natMulComm",
        AlgRule::EqBoolComm => ".eqBoolComm",
    }
}

fn emit_lean_step(step: &CoreStepV3) -> String {
    match step {
        CoreStepV3::AlphaRename { stmt_idx, new_name } => {
            format!(".alphaRename {} {}", stmt_idx, lean_quote(new_name))
        }
        CoreStepV3::InlineLet { stmt_idx } => format!(".inlineLet {}", stmt_idx),
        CoreStepV3::DropDeadLet { stmt_idx } => format!(".dropDeadLet {}", stmt_idx),
        CoreStepV3::RewriteExprAt { stmt_idx, rule } => {
            format!(".rewriteExprAt {} {}", stmt_idx, emit_lean_alg_rule(*rule))
        }
        CoreStepV3::SwapAdjacent { stmt_idx } => format!(".swapAdjacent {}", stmt_idx),
        CoreStepV3::UniformGroupMask {
            stmt_idx,
            mask_expr,
        } => format!(
            ".uniformGroupMask {} {}",
            stmt_idx,
            emit_lean_expr(mask_expr)
        ),
    }
}

fn emit_lean_prog(prog: &[CoreStmt]) -> String {
    if prog.is_empty() {
        return "[]".to_string();
    }
    let items: Vec<String> = prog
        .iter()
        .map(|s| format!("    {}", emit_lean_stmt(s)))
        .collect();
    format!("[\n{}\n  ]", items.join(",\n"))
}

fn emit_lean_steps(steps: &[CoreStepV3]) -> String {
    if steps.is_empty() {
        return "[]".to_string();
    }
    let items: Vec<String> = steps
        .iter()
        .map(|s| format!("    {}", emit_lean_step(s)))
        .collect();
    format!("[\n{}\n  ]", items.join(",\n"))
}

/// Emit a standalone Lean 4 module importing `ProofOven.Kernel.CoreV3`, defining
/// `def cert : ReductionCertV3 := ...`, proving `cert_valid` by `decide` and deriving
/// `security_theorem` via `checkReductionCertV3_sound`, followed by `#print axioms security_theorem`.
pub fn emit_lean_v3_check_module(cert: &ProofCertificateV3) -> String {
    let trusted_line = cert
        .trusted_instance
        .as_deref()
        .unwrap_or("none (abstract cyclic group)");
    let mut out = String::new();
    let theorem_name = sanitize_lean_block_comment_field(&cert.theorem_name);
    let scheme_name = sanitize_lean_block_comment_field(&cert.scheme_name);
    let notion_name = sanitize_lean_block_comment_field(&cert.notion_name);
    let assumption_name = sanitize_lean_block_comment_field(&cert.assumption_name);
    let reduction_name = sanitize_lean_block_comment_field(&cert.reduction_name);
    let core_blake3 = sanitize_lean_block_comment_field(&cert.core_blake3);
    let cost_summary = sanitize_lean_block_comment_field(&cert.cost_summary);
    let trusted_line = sanitize_lean_block_comment_field(trusted_line);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3::emit_lean_v3_check_module\n");
    out.push_str(&format!(
        "  Theorem: {} ({} is {} assuming {} via {})\n",
        theorem_name,
        scheme_name,
        notion_name,
        assumption_name,
        reduction_name
    ));
    out.push_str(&format!("  Core BLAKE3: {}\n", core_blake3));
    out.push_str(&format!("  Cost: {}\n", cost_summary));
    out.push_str(&format!("  Trusted instance: {}\n", trusted_line));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3\n\n");
    out.push_str("def cert : ReductionCertV3 := {\n");
    out.push_str(&format!("  schemaVersion := {},\n", cert.schema_version));
    out.push_str(&format!(
        "  theoremName := {},\n",
        lean_quote(&cert.theorem_name)
    ));
    out.push_str(&format!(
        "  schemeName := {},\n",
        lean_quote(&cert.scheme_name)
    ));
    out.push_str(&format!(
        "  notionName := {},\n",
        lean_quote(&cert.notion_name)
    ));
    out.push_str(&format!(
        "  assumptionName := {},\n",
        lean_quote(&cert.assumption_name)
    ));
    out.push_str(&format!(
        "  reductionName := {},\n",
        lean_quote(&cert.reduction_name)
    ));
    out.push_str(&format!(
        "  costSummary := {},\n",
        lean_quote(&cert.cost_summary)
    ));
    let lean_trusted = match &cert.trusted_instance {
        Some(inst) => format!("some {}", lean_quote(inst)),
        None => "none".to_string(),
    };
    out.push_str(&format!("  trustedInstance := {},\n", lean_trusted));
    out.push_str(&format!(
        "  realGame := {},\n",
        emit_lean_prog(&cert.real_game)
    ));
    out.push_str(&format!(
        "  ddhRealComposed := {},\n",
        emit_lean_prog(&cert.ddh_real_composed)
    ));
    out.push_str(&format!(
        "  ddhIdealComposed := {},\n",
        emit_lean_prog(&cert.ddh_ideal_composed)
    ));
    out.push_str(&format!(
        "  realSteps := {},\n",
        emit_lean_steps(&cert.real_steps)
    ));
    out.push_str(&format!(
        "  idealSteps := {},\n",
        emit_lean_steps(&cert.ideal_steps)
    ));
    out.push_str(&format!(
        "  coreDigest := {}\n",
        lean_quote(&cert.core_blake3)
    ));
    out.push_str("}\n\n");
    out.push_str("theorem cert_valid : checkReductionCertV3 cert = true := by decide\n\n");
    out.push_str(
        "theorem security_theorem (Γ : CycGroup) (A : CoreAdversary Γ) :\n  \
         evalProg Γ A emptyEnv cert.realGame = evalProg Γ A emptyEnv cert.ddhRealComposed ∧\n  \
         2 * evalProg Γ A emptyEnv cert.ddhIdealComposed = totalOutcomes Γ A cert.ddhIdealComposed :=\n  \
         checkReductionCertV3_sound cert cert_valid Γ A\n\n",
    );
    out.push_str("#print axioms security_theorem\n");
    out
}
