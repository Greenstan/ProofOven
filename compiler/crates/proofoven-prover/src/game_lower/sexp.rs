use super::deep_crypto::{DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp};

/// Returns `true` if calling `callee` with `arity` arguments would collide with either a
/// builtin cryptographic operator dispatched in `CanonExpr::Call`, a native `CryptoLang`
/// S-expression grammar head (`is_native_grammar_app`), or a reserved `DeepCryptoConst` atom.
pub(super) fn collides_with_builtin_crypto_head(callee: &str, arity: usize) -> bool {
    let low = callee.to_ascii_lowercase();
    if is_native_grammar_app(callee, arity) || is_native_grammar_app(&low, arity) {
        return true;
    }
    if arity == 0 && matches!(low.as_str(), "gid" | "bot" | "all_ones" | "0" | "1") {
        return true;
    }
    (arity == 2 && matches!(low.as_str(), "xor" | "gmul" | "gexp" | "e" | "pairing" | "h" | "ro"))
        || (arity == 1
            && matches!(
                low.as_str(),
                "h" | "ro_hash" | "chop" | "md_chop" | "ntt" | "intt"
            ))
}

pub(super) fn is_native_grammar_app(fn_name: &str, arity: usize) -> bool {
    matches!(
        fn_name,
        "$bvlit" | "opaque_args" if arity == 2
    ) || matches!(
        (fn_name, arity),
        ("neg" | "bneg" | "bnot" | "not" | "ginv" | "inv" | "ntt" | "intt" | "ro_hash" | "sponge_pad" | "chop" | "md_chop" | "blind_handle" | "fst" | "snd" | "fresh_frame" | "unused_frame", 1)
            | ("xor" | "and" | "or" | "badd" | "bsub" | "bmul" | "rotl" | "rotr" | "shl" | "shr" | "concat" | "add" | "sub" | "mul" | "pow" | "mod" | "gexp" | "gmul" | "pairing" | "tdp_eval" | "tdp_inv" | "pedersen_commit" | "gl_bit" | "pair" | "seq" | "ro" | "lazy_ro" | "eager_ro" | "presample" | "indep_ro" | "ro_repeat" | "comp" | "pkg_seq" | "par" | "hybrid" | "inline" | "prf_stretch" | "prg_stretch" | "tape_read" | "tape_step" | "ro_lookup" | "itree_reject" | "pr_bad" | "perm_eval" | "bc_eval" | "sim_perm" | "lazy_perm" | "ggm_encode" | "ggm_handle", 2)
            | ("ro_dom_sep" | "paillier_rerand" | "gm_rerand" | "elgamal_rerand" | "lwe_sample" | "fo_enc" | "fo_derand_enc" | "frame_bind" | "ro_commit" | "presample_val" | "itree_branch" | "game_let" | "game_rename" | "effect_bind" | "hcoeff_adv" | "good_ratio" | "em_enc" | "cbc_block" | "chop_md" | "md_comp", 3)
            | ("aead_enc" | "aead_dec" | "table_put" | "ro_reprogram" | "sponge_absorb" | "agm_rep" | "agm_pair_check" | "kzg_open" | "kzg_pair", 4)
    )
}

pub(super) fn lean_str(s: &str) -> String {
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

/// Lossless, strictly injective S-expression atom sanitizer (`AUD-PRV-02`).
/// Preserves normal identifiers and `$bits$`/`$zq$`/`$t$` tags verbatim while hex-escaping
/// spaces, punctuation, and literal `$x` sequences so `"a b" != "a_b"`.
pub(super) fn sanitize_sexp_atom(s: &str) -> String {
    if s.is_empty() {
        return "$empty$".to_string();
    }
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '$' && chars.peek() == Some(&'x') {
            out.push_str("$xx");
            chars.next();
        } else if c.is_ascii_alphanumeric() || c == '_' || c == '-' || c == '$' {
            out.push(c);
        } else {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "$x{:x}$", c as u32);
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SexpTok {
    LParen,
    RParen,
    Atom(String),
}

pub(super) fn tokenize_sexp(input: &str) -> Result<Vec<SexpTok>, String> {
    let mut toks = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
        } else if ch == '(' {
            chars.next();
            toks.push(SexpTok::LParen);
        } else if ch == ')' {
            chars.next();
            toks.push(SexpTok::RParen);
        } else if ch == '"' {
            chars.next();
            let mut s = String::new();
            while let Some(c) = chars.next() {
                if c == '"' {
                    break;
                }
                if c == '\\' {
                    if let Some(esc) = chars.next() {
                        s.push(esc);
                    }
                } else {
                    s.push(c);
                }
            }
            toks.push(SexpTok::Atom(s));
        } else {
            let mut atom = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_whitespace() || c == '(' || c == ')' {
                    break;
                }
                atom.push(c);
                chars.next();
            }
            toks.push(SexpTok::Atom(atom));
        }
    }
    Ok(toks)
}

pub(super) fn parse_sexp_tokens(toks: &[SexpTok], idx: usize) -> Result<(DeepCryptoExpr, usize), String> {
    let tok = toks
        .get(idx)
        .ok_or_else(|| "unexpected end of S-expression".to_string())?;
    match tok {
        SexpTok::Atom(a) => Ok((sexp_atom_to_crypto_expr(a), idx + 1)),
        SexpTok::RParen => Err(format!("unexpected ')' at token {idx}")),
        SexpTok::LParen => {
            let head_tok = toks
                .get(idx + 1)
                .ok_or_else(|| "expected operator after '('".to_string())?;
            let head = match head_tok {
                SexpTok::Atom(s) => s.as_str(),
                _ => return Err(format!("expected operator atom after '(' at {idx}")),
            };
            let mut cur = idx + 2;
            let mut raw_args = Vec::new();
            while cur < toks.len() && toks[cur] != SexpTok::RParen {
                let (arg, next) = parse_sexp_tokens(toks, cur)?;
                raw_args.push(arg);
                cur = next;
            }
            if toks.get(cur) != Some(&SexpTok::RParen) {
                return Err(format!("unclosed '(' at token {idx}"));
            }
            let node = sexp_list_to_crypto_expr(head, raw_args)?;
            Ok((node, cur + 1))
        }
    }
}

fn sexp_atom_to_crypto_expr(a: &str) -> DeepCryptoExpr {
    match a {
        "0" => DeepCryptoExpr::Const(DeepCryptoConst::Zero),
        "1" => DeepCryptoExpr::Const(DeepCryptoConst::One),
        "gid" | "id_pkg" => DeepCryptoExpr::Const(DeepCryptoConst::Id),
        "bot" => DeepCryptoExpr::Const(DeepCryptoConst::Bot),
        "all_ones" | "allOnes" => DeepCryptoExpr::Const(DeepCryptoConst::AllOnes),
        other => {
            if other.starts_with("$bvlit$")
                || other.starts_with("$bitslit$")
                || other.starts_with("$str$")
                || other.starts_with("$bytes$")
                || other.starts_with("$bigint$")
                || other.starts_with("$bool$")
            {
                DeepCryptoExpr::Const(DeepCryptoConst::Sym(other.to_string()))
            } else if let Ok(n) = other.parse::<u64>() {
                DeepCryptoExpr::Const(DeepCryptoConst::Nat(n))
            } else {
                DeepCryptoExpr::Var(other.to_string())
            }
        }
    }
}

pub(super) fn is_encoded_dist_tag(d: &str) -> bool {
    d.starts_with("$bits$")
        || d.starts_with("$zq$")
        || d.starts_with("$zqstar$")
        || d.starts_with("$dist$")
}

pub(super) fn normalize_sample_dist(d: &str) -> String {
    if is_encoded_dist_tag(d) {
        return d.to_string();
    }
    match d {
        "U" | "Bits" | "BitVec" | "Uniform" => "BitVec".to_string(),
        "Zq" | "Z_q" | "ZMod" | "UniformZq" => "ZMod".to_string(),
        "ZqStar" | "ZModStar" => "ZqStar".to_string(),
        other => {
            if let Some(rest) = other.strip_prefix("Bits(").and_then(|s| s.strip_suffix(')')) {
                if let Ok(n) = rest.parse::<u64>() {
                    return format!("$bits${n}");
                }
            }
            if let Some(rest) = other.strip_prefix("BitVec(").and_then(|s| s.strip_suffix(')')) {
                if let Ok(n) = rest.parse::<u64>() {
                    return format!("$bits${n}");
                }
            }
            if let Some(rest) = other.strip_prefix("ZMod(").and_then(|s| s.strip_suffix(')')) {
                if let Ok(q) = rest.parse::<u64>() {
                    return format!("$zq${q}");
                }
            }
            other.to_string()
        }
    }
}

fn expr_to_atom_name(e: &DeepCryptoExpr) -> String {
    match e {
        DeepCryptoExpr::Var(s) => s.clone(),
        DeepCryptoExpr::Const(DeepCryptoConst::Sym(s)) => s.clone(),
        other => other.to_sexp(),
    }
}

fn decode_opaque_args(
    expr: DeepCryptoExpr,
    out: &mut Vec<DeepCryptoExpr>,
) -> Result<(), String> {
    match expr {
        DeepCryptoExpr::App(ref head, ref args) if head == "opaque_args" && args.len() == 2 => {
            out.push(args[0].clone());
            decode_opaque_args(args[1].clone(), out)
        }
        DeepCryptoExpr::Var(ref name) if name == "opaque_nil" => Ok(()),
        other => Err(format!("malformed opaque argument list: {:?}", other)),
    }
}

fn sexp_list_to_crypto_expr(head: &str, mut args: Vec<DeepCryptoExpr>) -> Result<DeepCryptoExpr, String> {
    // Special binder forms: `(sample x D body)` and `(game_let x rhs body)`
    if head == "sample" && args.len() == 3 {
        let (Some(body), Some(dist_expr), Some(var_expr)) = (args.pop(), args.pop(), args.pop())
        else {
            return Err("malformed sample expression".to_string());
        };
        let dist = normalize_sample_dist(&expr_to_atom_name(&dist_expr));
        let var = expr_to_atom_name(&var_expr);
        return Ok(DeepCryptoExpr::Sample(var, dist, Box::new(body)));
    }
    if (head == "game_let" || head == "let" || head == "letBind") && args.len() == 3 {
        let (Some(body), Some(rhs), Some(var_expr)) = (args.pop(), args.pop(), args.pop()) else {
            return Err("malformed let expression".to_string());
        };
        let var = expr_to_atom_name(&var_expr);
        return Ok(DeepCryptoExpr::LetBind(var, Box::new(rhs), Box::new(body)));
    }
    if head == "opaque" && args.len() == 2 {
        let (Some(args_list), Some(fn_expr)) = (args.pop(), args.pop()) else {
            return Err("malformed opaque expression".to_string());
        };
        let fn_name = expr_to_atom_name(&fn_expr);
        let mut out_args = Vec::new();
        decode_opaque_args(args_list, &mut out_args)?;
        return Ok(DeepCryptoExpr::App(fn_name, out_args));
    }

    // Unary ops (1 arg)
    if args.len() == 1 {
        let un_op = match head {
            "neg" => Some(DeepCryptoUnOp::Neg),
            "bneg" => Some(DeepCryptoUnOp::BvNeg),
            "bnot" | "not" => Some(DeepCryptoUnOp::BvNot),
            "ginv" | "inv" => Some(DeepCryptoUnOp::GrpInv),
            "ntt" => Some(DeepCryptoUnOp::Ntt),
            "intt" => Some(DeepCryptoUnOp::Intt),
            "ro_hash" => Some(DeepCryptoUnOp::RoHash),
            "sponge_pad" => Some(DeepCryptoUnOp::SpongePad),
            "chop" | "md_chop" => Some(DeepCryptoUnOp::MdChop),
            "blind_handle" => Some(DeepCryptoUnOp::BlindHandle),
            "fst" => Some(DeepCryptoUnOp::ProjFst),
            "snd" => Some(DeepCryptoUnOp::ProjSnd),
            _ => None,
        };
        if let Some(op) = un_op {
            let Some(e) = args.pop() else {
                return Err(format!("missing operand for unary op `{head}`"));
            };
            return Ok(DeepCryptoExpr::UnOp(op, Box::new(e)));
        }
    }

    // Binary ops (2 args)
    if args.len() == 2 {
        let bin_op = match head {
            "xor" => Some(DeepCryptoBinOp::Xor),
            "and" => Some(DeepCryptoBinOp::BvAnd),
            "or" => Some(DeepCryptoBinOp::BvOr),
            "badd" => Some(DeepCryptoBinOp::BvAdd),
            "bsub" => Some(DeepCryptoBinOp::BvSub),
            "shl" => Some(DeepCryptoBinOp::BvShl),
            "shr" => Some(DeepCryptoBinOp::BvShr),
            "rotl" => Some(DeepCryptoBinOp::Rotl),
            "rotr" => Some(DeepCryptoBinOp::Rotr),
            "add" => Some(DeepCryptoBinOp::ModAdd),
            "sub" => Some(DeepCryptoBinOp::ModSub),
            "mul" | "bmul" => Some(DeepCryptoBinOp::ModMul),
            "gmul" => Some(DeepCryptoBinOp::Gmul),
            "gexp" | "pow" => Some(DeepCryptoBinOp::Gexp),
            "pairing" => Some(DeepCryptoBinOp::Pairing),
            "ct_mul" => Some(DeepCryptoBinOp::CtMul),
            "dec" | "paillier_dec" | "gm_dec" | "elgamal_dec" => Some(DeepCryptoBinOp::Dec),
            "tdp_eval" => Some(DeepCryptoBinOp::TdpEval),
            "tdp_inv" => Some(DeepCryptoBinOp::TdpInv),
            "pedersen_commit" => Some(DeepCryptoBinOp::PedersenCom),
            "gl_bit" => Some(DeepCryptoBinOp::GlInnerProd),
            "ro" => Some(DeepCryptoBinOp::RoQuery),
            "ro_dom_sep" => Some(DeepCryptoBinOp::RoDomainSplit),
            "comp" | "pkg_seq" => Some(DeepCryptoBinOp::PkgSeq),
            "par" => Some(DeepCryptoBinOp::PkgPar),
            "frame_sep" => Some(DeepCryptoBinOp::FrameSep),
            "presample_commit" => Some(DeepCryptoBinOp::PresampleCommit),
            "presample_reprogram" => Some(DeepCryptoBinOp::PresampleReprogram),
            "reject_unroll" => Some(DeepCryptoBinOp::RejectUnroll),
            "hcoeff_split" => Some(DeepCryptoBinOp::HcoeffSplit),
            "indiff_sim" => Some(DeepCryptoBinOp::IndiffSim),
            "agm_lin_rep" => Some(DeepCryptoBinOp::AgmLinRep),
            "agm_pair_check" => Some(DeepCryptoBinOp::AgmPairCheck),
            "kzg_open" => Some(DeepCryptoBinOp::KzgOpen),
            _ => None,
        };
        if let Some(op) = bin_op {
            let (Some(rhs), Some(lhs)) = (args.pop(), args.pop()) else {
                return Err(format!("missing operands for binary op `{head}`"));
            };
            return Ok(DeepCryptoExpr::BinOp(op, Box::new(lhs), Box::new(rhs)));
        }
    }

    Ok(DeepCryptoExpr::App(head.to_string(), args))
}

