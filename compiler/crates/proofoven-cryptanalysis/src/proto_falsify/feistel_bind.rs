use crate::witness::AttackWitness;
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::type_canon::CanonType;
use proofoven_syntax::{Expr, Param, TypeExpr};

use super::driver::CandidateFn;
use super::eval_session::{
    CA_DISCOVERY_MAX_STEPS,
    CA_EVAL_MAX_STEPS,
    CA_FEISTEL_INT_FN,
    CA_FEISTEL_RO_NAME,
    CallFailure,
    FeistelCandidate,
    FeistelRep,
    FeistelShape,
    ProbeRng,
    call_fn_with_budget,
};
use super::value_conv::value_to_u64;

// ---------------------------------------------------------------------------
// 5d. Feistel 1r/2r CPA (`BRK-21`) & 3r Luby-Rackoff CCA (`BRK-21-CCA`)
// ---------------------------------------------------------------------------

pub(super) enum FeistelCpaOutcome {
    Broken(AttackWitness),
    Survivor(FeistelCandidate),
    NotFeistel,
}

fn feistel_shapes_for_arity(arity: usize) -> &'static [FeistelShape] {
    match arity {
        1 => &[FeistelShape::BlockOnly],
        2 => &[
            FeistelShape::BlockKeys,
            FeistelShape::KeysBlock,
            FeistelShape::LR,
        ],
        3 => &[
            FeistelShape::LRF,
            FeistelShape::FBlockKeys,
            FeistelShape::BlockFKeys,
            FeistelShape::BlockKeysF,
            FeistelShape::LRKeys,
        ],
        4 => &[FeistelShape::LRFKeys, FeistelShape::FLRKeys],
        _ => &[],
    }
}

fn shape_uses_rkeys(shape: FeistelShape) -> bool {
    matches!(
        shape,
        FeistelShape::FBlockKeys
            | FeistelShape::BlockFKeys
            | FeistelShape::BlockKeysF
            | FeistelShape::LRFKeys
            | FeistelShape::FLRKeys
            | FeistelShape::BlockKeys
            | FeistelShape::KeysBlock
            | FeistelShape::LRKeys
    )
}

fn make_feistel_word(val: u64, rep: FeistelRep) -> Value {
    match rep {
        FeistelRep::Int => Value::Int(val as i128),
        FeistelRep::Bytes8 => Value::Bytes(val.to_be_bytes().to_vec()),
    }
}

fn make_feistel_round_fn(rep: FeistelRep) -> Value {
    match rep {
        FeistelRep::Int => Value::BuiltinFn(format!("fn:{CA_FEISTEL_INT_FN}")),
        FeistelRep::Bytes8 => Value::BuiltinFn(format!("RO:{CA_FEISTEL_RO_NAME}")),
    }
}

fn make_feistel_rkeys(rep: FeistelRep, keys: &[u64; 8], count: usize) -> Value {
    Value::List(
        keys.iter()
            .take(count)
            .map(|&k| make_feistel_word(k, rep))
            .collect(),
    )
}

fn call_result_to_feistel(res: Result<Value, CallFailure>) -> Result<Option<(u64, u64)>, CallFailure> {
    match res {
        Ok(out) => {
            let Value::Tuple(xs) = out else {
                return Ok(None);
            };
            if xs.len() != 2 {
                return Ok(None);
            }
            let (Some(l), Some(r)) = (value_to_u64(&xs[0]), value_to_u64(&xs[1])) else {
                return Ok(None);
            };
            Ok(Some((l, r)))
        }
        Err(CallFailure::ShapeMismatch) => Ok(None),
        Err(e) => Err(e),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_feistel_block_with_budget(
    session: &mut EvalSession,
    fn_name: &str,
    shape: FeistelShape,
    rep: FeistelRep,
    rkey_len: usize,
    rkeys: &[u64; 8],
    l: u64,
    r: u64,
    max_steps: usize,
) -> Result<Option<(u64, u64)>, CallFailure> {
    let lv = make_feistel_word(l, rep);
    let rv = make_feistel_word(r, rep);
    let blk = Value::Tuple(vec![lv.clone(), rv.clone()]);
    let fval = make_feistel_round_fn(rep);
    let rkeys_val = make_feistel_rkeys(rep, rkeys, rkey_len);

    let args = match shape {
        FeistelShape::LRF => vec![lv, rv, fval],
        FeistelShape::FBlockKeys => vec![fval, blk, rkeys_val],
        FeistelShape::BlockFKeys => vec![blk, fval, rkeys_val],
        FeistelShape::BlockKeysF => vec![blk, rkeys_val, fval],
        FeistelShape::LRFKeys => vec![lv, rv, fval, rkeys_val],
        FeistelShape::FLRKeys => vec![fval, lv, rv, rkeys_val],
        FeistelShape::BlockKeys => vec![blk, rkeys_val],
        FeistelShape::KeysBlock => vec![rkeys_val, blk],
        FeistelShape::LRKeys => vec![lv, rv, rkeys_val],
        FeistelShape::LR => vec![lv, rv],
        FeistelShape::BlockOnly => vec![blk],
    };

    let res = call_fn_with_budget(session, fn_name, args, max_steps);
    call_result_to_feistel(res)
}

pub(super) fn eval_feistel_block(
    session: &mut EvalSession,
    fc: &FeistelCandidate,
    l: u64,
    r: u64,
) -> Result<Option<(u64, u64)>, CallFailure> {
    eval_feistel_block_with_budget(
        session,
        &fc.dispatch_name,
        fc.shape,
        fc.rep,
        fc.rkey_len,
        &fc.rkeys,
        l,
        r,
        CA_EVAL_MAX_STEPS,
    )
}

pub(super) fn eval_feistel_block_with_keys(
    session: &mut EvalSession,
    fc: &FeistelCandidate,
    keys: &[u64; 8],
    l: u64,
    r: u64,
) -> Result<Option<(u64, u64)>, CallFailure> {
    eval_feistel_block_with_budget(
        session,
        &fc.dispatch_name,
        fc.shape,
        fc.rep,
        fc.rkey_len,
        keys,
        l,
        r,
        CA_EVAL_MAX_STEPS,
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamKind {
    Unknown,
    WordInt,
    WordBytes,
    BlockTuple(bool /* is_bytes */),
    KeyList,
    FnArg,
    Other,
}

fn classify_feistel_param(ty: Option<&TypeExpr>) -> ParamKind {
    let Some(ty) = ty else {
        return ParamKind::Unknown;
    };
    match ty {
        TypeExpr::Bits(width) => {
            let is_supported_width = match width.as_deref() {
                None => true,
                Some(expr) => match &expr.node {
                    Expr::Int(64) => true,
                    Expr::BigInt(s) => s.replace('_', "").parse::<i128>() == Ok(64),
                    _ => false,
                },
            };
            if is_supported_width {
                ParamKind::WordBytes
            } else {
                ParamKind::Other
            }
        }
        TypeExpr::Word(_) => ParamKind::WordInt,
        TypeExpr::Named { path, .. } => match path.last().map(String::as_str) {
            Some("Bytes" | "Hex") => ParamKind::WordBytes,
            Some("Int" | "Nat" | "U64" | "Word64") => ParamKind::WordInt,
            _ => ParamKind::Other,
        },
        TypeExpr::Tuple(elems) if elems.len() == 2 => {
            let is_bytes = matches!(
                (classify_feistel_param(Some(&elems[0])), classify_feistel_param(Some(&elems[1]))),
                (ParamKind::WordBytes, ParamKind::WordBytes)
            );
            let is_word = matches!(
                (classify_feistel_param(Some(&elems[0])), classify_feistel_param(Some(&elems[1]))),
                (ParamKind::WordInt, ParamKind::WordInt)
                    | (ParamKind::WordBytes, ParamKind::WordBytes)
                    | (ParamKind::Unknown, _)
                    | (_, ParamKind::Unknown)
            );
            if is_word {
                ParamKind::BlockTuple(is_bytes)
            } else {
                ParamKind::Other
            }
        }
        TypeExpr::Array { elem, .. } => match classify_feistel_param(Some(elem)) {
            ParamKind::WordBytes | ParamKind::WordInt | ParamKind::Unknown => ParamKind::KeyList,
            ParamKind::Other
                if matches!(
                    elem.as_ref(),
                    TypeExpr::Named { path, .. }
                        if matches!(path.last().map(String::as_str), Some("Any" | "_"))
                ) =>
            {
                ParamKind::KeyList
            }
            _ => ParamKind::Other,
        },
        TypeExpr::Fn { .. } => ParamKind::FnArg,
        _ => ParamKind::Other,
    }
}

fn slot_accepts(kind: ParamKind, expect: ExpectedSlot, rep: FeistelRep) -> bool {
    match kind {
        ParamKind::Unknown => true,
        ParamKind::WordInt => matches!(expect, ExpectedSlot::Word) && rep == FeistelRep::Int,
        ParamKind::WordBytes => matches!(expect, ExpectedSlot::Word) && rep == FeistelRep::Bytes8,
        ParamKind::BlockTuple(is_bytes) => {
            matches!(expect, ExpectedSlot::Block)
                && if is_bytes {
                    rep == FeistelRep::Bytes8
                } else {
                    rep == FeistelRep::Int
                }
        }
        ParamKind::KeyList => matches!(expect, ExpectedSlot::Keys),
        ParamKind::FnArg => matches!(expect, ExpectedSlot::Fn),
        ParamKind::Other => false,
    }
}

#[derive(Clone, Copy, Debug)]
enum ExpectedSlot {
    Word,
    Block,
    Keys,
    Fn,
}

fn shape_matches_params(shape: FeistelShape, params: &[Param], rep: FeistelRep) -> bool {
    use ExpectedSlot::*;
    let expected: &[ExpectedSlot] = match shape {
        FeistelShape::LRF => &[Word, Word, Fn],
        FeistelShape::FBlockKeys => &[Fn, Block, Keys],
        FeistelShape::BlockFKeys => &[Block, Fn, Keys],
        FeistelShape::BlockKeysF => &[Block, Keys, Fn],
        FeistelShape::LRFKeys => &[Word, Word, Fn, Keys],
        FeistelShape::FLRKeys => &[Fn, Word, Word, Keys],
        FeistelShape::BlockKeys => &[Block, Keys],
        FeistelShape::KeysBlock => &[Keys, Block],
        FeistelShape::LRKeys => &[Word, Word, Keys],
        FeistelShape::LR => &[Word, Word],
        FeistelShape::BlockOnly => &[Block],
    };
    if params.len() != expected.len() {
        return false;
    }
    params
        .iter()
        .zip(expected.iter())
        .all(|(p, &slot)| slot_accepts(classify_feistel_param(p.ty.as_ref()), slot, rep))
}

fn prefer_bytes_rep(params: &[Param]) -> bool {
    params.iter().any(|p| {
        p.ty.as_ref().is_some_and(|ty| {
            let dbg = format!("{ty:?}");
            dbg.contains("Bits") || dbg.contains("Bytes")
        })
    })
}

fn canon_may_be_feistel_half(c: &CanonType) -> bool {
    match c {
        CanonType::Bits(Some(64))
        | CanonType::Bits(None)
        | CanonType::Word(_)
        | CanonType::Int
        | CanonType::Nat
        | CanonType::Byte
        | CanonType::Bytes
        | CanonType::Any => true,
        CanonType::Array(elem, _) => {
            matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
        }
        _ => false,
    }
}

fn ret_may_be_feistel_block(ret: Option<&TypeExpr>, ret_canon: Option<&CanonType>) -> bool {
    if let Some(CanonType::Tuple(elems)) = ret_canon {
        return elems.len() == 2 && elems.iter().all(canon_may_be_feistel_half);
    }
    match ret {
        None => true,
        Some(TypeExpr::Tuple(elems)) => elems.len() == 2,
        Some(TypeExpr::Named { path, .. }) => matches!(
            path.last().map(String::as_str),
            Some("Tuple" | "Block" | "Any" | "_")
        ),
        Some(_) => false,
    }
}

pub(super) fn discover_feistel_binding(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<FeistelCandidate>, CallFailure> {
    if !ret_may_be_feistel_block(cand.ret, cand.ret_canon.as_ref()) {
        return Ok(None);
    }
    let shapes = feistel_shapes_for_arity(cand.params.len());
    if shapes.is_empty() {
        return Ok(None);
    }

    let reps = if prefer_bytes_rep(cand.params) {
        [FeistelRep::Bytes8, FeistelRep::Int]
    } else {
        [FeistelRep::Int, FeistelRep::Bytes8]
    };

    let p1 = (rng.next() | 1, rng.next() | 1);
    let mut p2 = (rng.next(), rng.next());
    if p2 == p1 {
        p2 = (p2.0 ^ 0xA5A5_A5A5_5A5A_5A5A, p2.1 ^ 1);
    }
    let mut rkeys = [0u64; 8];
    for k in &mut rkeys {
        *k = rng.next();
    }

    for &shape in shapes {
        let rkey_lens: &[usize] = if shape_uses_rkeys(shape) {
            &[8, 4, 3, 2, 1]
        } else {
            &[0]
        };
        for &rep in &reps {
            if !shape_matches_params(shape, cand.params, rep) {
                continue;
            }
            for &rk_len in rkey_lens {
                let c1 = eval_feistel_block_with_budget(
                    session,
                    &cand.dispatch_name,
                    shape,
                    rep,
                    rk_len,
                    &rkeys,
                    p1.0,
                    p1.1,
                    CA_DISCOVERY_MAX_STEPS,
                )?;
                let Some(c1) = c1 else {
                    continue;
                };
                if c1 == p1 {
                    continue;
                }
                let c2 = eval_feistel_block_with_budget(
                    session,
                    &cand.dispatch_name,
                    shape,
                    rep,
                    rk_len,
                    &rkeys,
                    p2.0,
                    p2.1,
                    CA_DISCOVERY_MAX_STEPS,
                )?;
                let Some(c2) = c2 else {
                    continue;
                };
                if c2 == p2 || c2 == c1 {
                    continue;
                }
                return Ok(Some(FeistelCandidate {
                    name: cand.name.to_string(),
                    dispatch_name: cand.dispatch_name.clone(),
                    scheme_note: cand.scheme_note(),
                    span: cand.span,
                    shape,
                    rep,
                    rkey_len: rk_len,
                    rkeys,
                }));
            }
        }
    }
    Ok(None)
}

