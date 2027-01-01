use super::ast::CryptoLang;
use super::domain::{
    parse_dist_token, parse_positive_decimal_u64, parse_typed_literal, parse_var_type_tag,
    DomainSize, DomainType, Sort,
};
use egg::{Id, RecExpr};

pub(super) fn infer_node_sort(enode: &CryptoLang, child_sort: impl Fn(&Id) -> Sort) -> Sort {
    match enode {
        // BitVec / MBA operators
        CryptoLang::Xor([a, b])
        | CryptoLang::And([a, b])
        | CryptoLang::Or([a, b])
        | CryptoLang::BAdd([a, b])
        | CryptoLang::BSub([a, b])
        | CryptoLang::BMul([a, b])
        | CryptoLang::GlBit([a, b])
        | CryptoLang::Concat([a, b]) => Sort::BitVec.join(child_sort(a)).join(child_sort(b)),
        CryptoLang::BNot(a) | CryptoLang::BNeg(a) => Sort::BitVec.join(child_sort(a)),
        CryptoLang::GmDec([_, c]) => {
            if Sort::Group.join(child_sort(c)) == Sort::Group {
                Sort::BitVec
            } else {
                Sort::Conflict
            }
        }
        CryptoLang::RotL([v, shift])
        | CryptoLang::RotR([v, shift])
        | CryptoLang::Shl([v, shift])
        | CryptoLang::Shr([v, shift]) => {
            let s_val = Sort::BitVec.join(child_sort(v));
            let s_shift = child_sort(shift);
            let shift_ok = matches!(s_shift, Sort::Unknown | Sort::ZMod | Sort::BitVec);
            if s_val == Sort::BitVec && shift_ok {
                Sort::BitVec
            } else {
                Sort::Conflict
            }
        }

        // ZMod operators
        CryptoLang::Add([a, b])
        | CryptoLang::Sub([a, b])
        | CryptoLang::Mul([a, b])
        | CryptoLang::Pow([a, b])
        | CryptoLang::Mod([a, b]) => Sort::ZMod.join(child_sort(a)).join(child_sort(b)),
        CryptoLang::LweSample([a, s, e]) => {
            Sort::ZMod.join(child_sort(a)).join(child_sort(s)).join(child_sort(e))
        }
        CryptoLang::Neg(a)
        | CryptoLang::Inv(a)
        | CryptoLang::Ntt(a)
        | CryptoLang::Intt(a) => Sort::ZMod.join(child_sort(a)),
        CryptoLang::PaillierDec([_, c]) => {
            if Sort::Group.join(child_sort(c)) == Sort::Group {
                Sort::ZMod
            } else {
                Sort::Conflict
            }
        }

        // Group & Pairing operators
        CryptoLang::Gen => Sort::Group,
        CryptoLang::GId => Sort::GroupId,
        CryptoLang::GInv(a) => {
            let sa = child_sort(a);
            if sa == Sort::GroupGT {
                Sort::GroupGT
            } else if sa == Sort::GroupId {
                Sort::GroupId
            } else {
                Sort::Group.join(sa)
            }
        }
        CryptoLang::GMul([a, b]) => {
            let sa = child_sort(a);
            let sb = child_sort(b);
            if sa == Sort::GroupId && sb == Sort::GroupId {
                Sort::GroupId
            } else if sa == Sort::GroupGT || sb == Sort::GroupGT {
                if sa.is_compatible(Sort::GroupGT) && sb.is_compatible(Sort::GroupGT) {
                    Sort::GroupGT
                } else {
                    Sort::Conflict
                }
            } else {
                Sort::Group.join(sa).join(sb)
            }
        }
        CryptoLang::Pairing([a, b]) => {
            let sa = child_sort(a);
            let sb = child_sort(b);
            // Bilinear pairing e: G1 x G2 -> GT strictly rejects GT inputs (no multilinear nesting).
            if sa.is_compatible(Sort::Group) && sb.is_compatible(Sort::Group) {
                Sort::GroupGT
            } else {
                Sort::Conflict
            }
        }
        CryptoLang::ElGamalDec([_, c])
        | CryptoLang::PaillierRerand([_, c, _])
        | CryptoLang::ElGamalRerand([_, c, _])
        | CryptoLang::GmRerand([_, c, _]) => Sort::Group.join(child_sort(c)),
        CryptoLang::PedersenCommit([m, r]) => {
            let sm = Sort::ZMod.join(child_sort(m));
            let sr = Sort::ZMod.join(child_sort(r));
            if sm == Sort::ZMod && sr == Sort::ZMod {
                Sort::Group
            } else {
                Sort::Conflict
            }
        }
        CryptoLang::GExp([base, exp]) => {
            let bs = child_sort(base);
            let exp_s = Sort::ZMod.join(child_sort(exp));
            if exp_s != Sort::ZMod {
                Sort::Conflict
            } else if bs == Sort::GroupGT {
                Sort::GroupGT
            } else if bs.is_compatible(Sort::Group) {
                Sort::Group
            } else {
                Sort::Conflict
            }
        }
        CryptoLang::AgmRep([g1, a1, g2, a2]) => {
            let sg = Sort::Group.join(child_sort(g1)).join(child_sort(g2));
            let sa = Sort::ZMod.join(child_sort(a1)).join(child_sort(a2));
            if sg == Sort::Group && sa == Sort::ZMod {
                Sort::Group
            } else {
                Sort::Conflict
            }
        }
        CryptoLang::AgmPairCheck([g1, g2, p, q]) => {
            let sg = Sort::Group.join(child_sort(g1)).join(child_sort(g2));
            let sa = Sort::ZMod.join(child_sort(p)).join(child_sort(q));
            if sg == Sort::Group && sa == Sort::ZMod {
                Sort::Group
            } else {
                Sort::Conflict
            }
        }
        CryptoLang::HcoeffAdv(_) | CryptoLang::PrBad(_) | CryptoLang::GoodRatio(_) => Sort::ZMod,

        // Distribution operators
        CryptoLang::Sample(_)
        | CryptoLang::Uniform
        | CryptoLang::UniformZq
        | CryptoLang::UniformZqStar
        | CryptoLang::DeadSample(_)
        | CryptoLang::Seq(_) => Sort::Dist,

        // Package / Oracle operators
        CryptoLang::IdPkg
        | CryptoLang::RO(_)
        | CryptoLang::LazyRO(_)
        | CryptoLang::EagerRO(_)
        | CryptoLang::Presample(_)
        | CryptoLang::IndepRO(_)
        | CryptoLang::RoRepeat(_)
        | CryptoLang::RoDomSep(_) => Sort::Pkg,
        CryptoLang::Comp([a, b])
        | CryptoLang::PkgSeq([a, b])
        | CryptoLang::Par([a, b])
        | CryptoLang::Hybrid([a, b])
        | CryptoLang::Inline([a, b]) => Sort::Pkg.join(child_sort(a)).join(child_sort(b)),

        CryptoLang::BvLit(_) => Sort::BitVec,
        // Polymorphic literals, pairs, TDP, AEAD, KEM, FO, PRF/PRG, frames/games/oracles, and bare variables
        CryptoLang::Zero
        | CryptoLang::One
        | CryptoLang::Const(_)
        | CryptoLang::Pair(_)
        | CryptoLang::TdpEval(_)
        | CryptoLang::TdpInv(_)
        | CryptoLang::AeadEnc(_)
        | CryptoLang::AeadDec(_)
        | CryptoLang::Bot
        | CryptoLang::KemEncaps(_)
        | CryptoLang::KemDecaps(_)
        | CryptoLang::KemSs(_)
        | CryptoLang::KemImplicitReject(_)
        | CryptoLang::FoEnc(_)
        | CryptoLang::FoDerandEnc(_)
        | CryptoLang::PrfStretch(_)
        | CryptoLang::PrgStretch(_)
        | CryptoLang::FrameBind(_)
        | CryptoLang::FreshFrame(_)
        | CryptoLang::UnusedFrame(_)
        | CryptoLang::TablePut(_)
        | CryptoLang::RoCommit(_)
        | CryptoLang::PresampleVal(_)
        | CryptoLang::TapeRead(_)
        | CryptoLang::TapeNext(_)
        | CryptoLang::TapeStep(_)
        | CryptoLang::RoReprogram(_)
        | CryptoLang::RoLookup(_)
        | CryptoLang::ItreeReject(_)
        | CryptoLang::ItreeBranch(_)
        | CryptoLang::UniformFilt(_)
        | CryptoLang::GameLet(_)
        | CryptoLang::GameRename(_)
        | CryptoLang::EffectBind(_)
        | CryptoLang::EmEnc(_)
        | CryptoLang::PermEval(_)
        | CryptoLang::CbcBlock(_)
        | CryptoLang::BcEval(_)
        | CryptoLang::SpongeAbsorb(_)
        | CryptoLang::ChopMd(_)
        | CryptoLang::Chop(_)
        | CryptoLang::MdComp(_)
        | CryptoLang::SimPerm(_)
        | CryptoLang::LazyPerm(_)
        | CryptoLang::KzgOpen(_)
        | CryptoLang::KzgPair(_)
        | CryptoLang::GgmEncode(_)
        | CryptoLang::GgmHandle(_)
        | CryptoLang::OpaqueCall(_)
        | CryptoLang::OpaqueArgs(_)
        | CryptoLang::OpaqueNil => Sort::Unknown,
        CryptoLang::Symbol(sym) => {
            if parse_dist_token(sym.as_str()).is_some() {
                Sort::Dist
            } else if let Some(d) = parse_var_type_tag(sym.as_str())
                .or_else(|| parse_typed_literal(sym.as_str()))
            {
                d.sort()
            } else {
                Sort::Unknown
            }
        }
    }
}

/// Infer the cryptographic `Sort` of a concrete `RecExpr<CryptoLang>` subtree bottom-up.
pub fn infer_subtree_sort(expr: &RecExpr<CryptoLang>, id: Id) -> Sort {
    infer_node_sort(&expr[id], |cid| infer_subtree_sort(expr, *cid))
}

/// Infer a concrete typed domain (bit width / modulus) for a subtree; `None` when unknown.
pub fn infer_subtree_domain(expr: &RecExpr<CryptoLang>, id: Id) -> Option<DomainType> {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            parse_var_type_tag(sym.as_str()).or_else(|| parse_typed_literal(sym.as_str()))
        }
        CryptoLang::BvLit([w_id, _]) => match &expr[*w_id] {
            CryptoLang::Const(n) if *n > 0 => {
                Some(DomainType::BitVec(DomainSize::Concrete(*n as u64)))
            }
            CryptoLang::Zero => None,
            CryptoLang::One => Some(DomainType::BitVec(DomainSize::Concrete(1))),
            CryptoLang::Symbol(s) => {
                parse_positive_decimal_u64(s.as_str()).map(|n| DomainType::BitVec(DomainSize::Concrete(n)))
            }
            _ => None,
        },
        CryptoLang::Xor([a, b])
        | CryptoLang::And([a, b])
        | CryptoLang::Or([a, b])
        | CryptoLang::BAdd([a, b])
        | CryptoLang::BSub([a, b])
        | CryptoLang::BMul([a, b])
        | CryptoLang::GlBit([a, b]) => {
            let da = infer_subtree_domain(expr, *a)?;
            let db = infer_subtree_domain(expr, *b)?;
            (da == db && da.is_bitvec()).then_some(da)
        }
        CryptoLang::BNot(a) | CryptoLang::BNeg(a) => {
            let da = infer_subtree_domain(expr, *a)?;
            da.is_bitvec().then_some(da)
        }
        CryptoLang::Add([a, b])
        | CryptoLang::Sub([a, b])
        | CryptoLang::Mul([a, b])
        | CryptoLang::Mod([a, b]) => {
            let da = infer_subtree_domain(expr, *a)?;
            let db = infer_subtree_domain(expr, *b)?;
            (da == db && da.is_zmod()).then_some(da)
        }
        CryptoLang::Neg(a) | CryptoLang::Inv(a) | CryptoLang::Ntt(a) | CryptoLang::Intt(a) => {
            let da = infer_subtree_domain(expr, *a)?;
            da.is_zmod().then_some(da)
        }
        _ => None,
    }
}

/// Extract the typed uniform domain from a distribution expression node.
pub fn infer_dist_domain(expr: &RecExpr<CryptoLang>, id: Id) -> Option<DomainType> {
    match &expr[id] {
        CryptoLang::Symbol(sym) => parse_dist_token(sym.as_str()),
        CryptoLang::Uniform => None,
        CryptoLang::UniformZq => None,
        CryptoLang::UniformZqStar => None,
        _ => None,
    }
}
