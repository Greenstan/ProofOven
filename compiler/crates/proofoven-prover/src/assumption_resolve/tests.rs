//! Unit tests for assumption resolution and scoped numeric evaluation.

#![cfg(test)]

mod w3_unit_tests {
    use proofoven_syntax::{Spanned, TheoremHeaders, TopDecl};

    use crate::RefineProfile;

    use super::super::{resolve_assumptions, ResolutionIssueKind, ResolutionOutcome};

    fn find_theorem_headers(items: &[Spanned<TopDecl>], target: &str) -> TheoremHeaders {
        for item in items {
            match &item.node {
                TopDecl::Theorem { name, headers, .. }
                | TopDecl::Lemma { name, headers, .. }
                    if name == target =>
                {
                    return headers.clone();
                }
                TopDecl::Module { body, .. } => {
                    for inner in body {
                        if let TopDecl::Theorem { name, headers, .. }
                        | TopDecl::Lemma { name, headers, .. } = &inner.node
                            && name == target
                        {
                            return headers.clone();
                        }
                    }
                }
                _ => {}
            }
        }
        panic!("theorem {target} not found");
    }

    fn resolve_src(src: &str, thm: &str) -> ResolutionOutcome {
        let ast = proofoven_syntax::parse(src)
            .unwrap_or_else(|e| panic!("parse failed: {e:?}\nsource:\n{src}"));
        let headers = find_theorem_headers(&ast.items, thm);
        resolve_assumptions(&ast.items, &headers, &RefineProfile::default())
    }

    #[test]
    fn resolve_renamed_material_and_multikey_and_weak_pke() {
        let s17 = r#"
level L2
scheme WeakAES is SymEnc:
  fn encrypt(material: Bits(16), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = material || 0:112, pt = m)

theorem t
  assuming PRP(WeakAES)
  claim: WeakAES is IND_CPA
  bound: Adv(PRP(WeakAES))
proof:
  WeakAES ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(s17, "t").scheme_key_bits, Some(16.0));

        let weak_pke = r#"
level L2
scheme WeakPKE is PKE:
  fn keygen() -> (Bits(1024), Bits(16)):
    sk <-$ Bits(16)
    pk <-$ Bits(1024)
    return (pk, sk)

theorem t
  assuming IND_CPA(WeakPKE)
  claim: WeakPKE is IND_CPA
  bound: Adv(IND_CPA(WeakPKE))
proof:
  WeakPKE ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(weak_pke, "t").scheme_key_bits, Some(16.0));

        let multikey = r#"
level L2
scheme DualKey is SymEnc:
  fn encrypt(key1: Bits(128), key2: Bits(16), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = key1 xor key2, pt = m)

theorem t
  assuming PRP(DualKey)
  claim: DualKey is IND_CPA
  bound: Adv(PRP(DualKey))
proof:
  DualKey ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(multikey, "t").scheme_key_bits, Some(16.0));
    }

    #[test]
    fn resolve_const_chain_and_game_not_shadowed_by_unrelated_scheme() {
        let const_src = r#"
level L2
const HALF = 8
const KEY_BITS = HALF * 2

scheme ConstAES is SymEnc:
  fn encrypt(k: Bits(KEY_BITS), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = k, pt = m)

theorem t
  assuming PRP(ConstAES)
  claim: ConstAES is IND_CPA
  bound: Adv(PRP(ConstAES))
proof:
  ConstAES ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(const_src, "t").scheme_key_bits, Some(16.0));

        let shadow_src = r#"
level L2
scheme UnrelatedStrong is SymEnc:
  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = k, pt = m)

game Real:
  k <-$ Bits(16)
  m <-$ Bits(128)
  return AES128.encrypt(key = k, pt = m)

game Ideal:
  return 0:128

theorem t
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(shadow_src, "t").scheme_key_bits, Some(16.0));
    }

    #[test]
    fn resolve_transitive_des_through_module_and_std_legacy_path() {
        let src = r#"
level L2
module M:
  fn inner_des(k: Bits(56), m: Bits(64)) -> Bits(64):
    return std.legacy.DES.encrypt(k, m)

fn WrapperMod(k: Bits(56), m: Bits(64)) -> Bits(64):
  return M.inner_des(k, m)

fn WrapperDirect(k: Bits(56), m: Bits(64)) -> Bits(64):
  return std.legacy.DES.encrypt(k, m)

theorem t
  assuming PRP(WrapperMod), PRP(WrapperDirect)
  claim: Real ~= Ideal
  bound: Adv(PRP(WrapperMod)) + Adv(PRP(WrapperDirect))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        let wm = out.resolved.get("PRP(WrapperMod)").expect("WrapperMod");
        assert!(wm.user_defined);
        assert!(
            wm.transitive_stdlib_deps.iter().any(|d| *d == "DES"),
            "expected DES in {:?}",
            wm.transitive_stdlib_deps
        );
        let wd = out.resolved.get("PRP(WrapperDirect)").expect("WrapperDirect");
        assert!(wd.user_defined);
        assert!(
            wd.transitive_stdlib_deps.iter().any(|d| *d == "DES"),
            "expected DES in {:?}",
            wd.transitive_stdlib_deps
        );
    }

    #[test]
    fn resolve_rsa_edge_cases_nan_requires_and_disjunction() {
        let src = r#"
level L2
const SMALL_N = 512

theorem t
  requires PRF(Bogus)
  assuming RSA(8), RSA(SMALL_N), RSA(RSA512, 65537), PRF(NaN), DDH(P256) | MLWE(256, 2, 3329, 2), MLWE(q=3329, k=1, n=256, eta=2)
  claim: Real ~= Ideal
  bound: Adv(RSA(8))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        assert_eq!(out.resolved["RSA(8)"].modulus_bits, Some(8.0));
        assert_eq!(out.resolved["RSA(SMALL_N)"].modulus_bits, Some(512.0));
        assert_eq!(out.resolved["RSA(RSA512,65537)"].modulus_bits, Some(512.0));
        assert!(!out.resolved["PRF(NaN)"].resolved);
        assert!(out
            .issues
            .iter()
            .any(|i| i.kind == ResolutionIssueKind::UnresolvedArg && i.arg == "NaN"));
        assert!(out
            .issues
            .iter()
            .any(|i| i.kind == ResolutionIssueKind::UnresolvedArg && i.assumption == "PRF(Bogus)"));
        assert!(out.resolved["DDH(P256)"].resolved);
        assert!(out.resolved["MLWE(256,2,3329,2)"].resolved);
        let mlwe_named = &out.resolved["MLWE(q=3329,k=1,n=256,eta=2)"];
        assert!(mlwe_named.resolved);
        assert_eq!(mlwe_named.named_params.get("q").map(String::as_str), Some("3329"));
        assert_eq!(mlwe_named.named_params.get("k").map(String::as_str), Some("1"));
        assert_eq!(mlwe_named.named_params.get("n").map(String::as_str), Some("256"));
        assert_eq!(mlwe_named.named_params.get("eta").map(String::as_str), Some("2"));
        assert!(!out.resolved.contains_key("MLWE(3329,1,256,2)"));
    }

    #[test]
    fn resolve_user_shadowing_hash_out_bits_and_algebra_flags() {
        let src = r#"
level L2
scheme AES128 is SymEnc:
  fn encrypt(k: Bits(16), m: Bits(128)) -> Bits(128):
    return k xor m

fn SHA256(x: Bits(256)) -> Bits(16):
  return x[0:2]

fn MyHash(x: Bits(256)) -> Bits(16):
  return x[0:2]

algebra G : MultiplicativeGroup(p = 2048)
algebra P : SymmetricPairing

theorem t
  assuming PRP(AES128), PRP(std.crypto.AES128), CR(SHA256), CR(MyHash), CR(std.hash.SHA256), DDH(G), BDH(P)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        let u_aes = &out.resolved["PRP(AES128)"];
        assert!(u_aes.user_defined);
        assert_eq!(u_aes.primitive_id, None);
        assert_eq!(u_aes.key_bits, Some(16.0));

        let s_aes = &out.resolved["PRP(std.crypto.AES128)"];
        assert!(!s_aes.user_defined);
        assert_eq!(s_aes.primitive_id, Some("AES128"));

        let u_sha = &out.resolved["CR(SHA256)"];
        assert!(u_sha.user_defined);
        assert_eq!(u_sha.primitive_id, None);
        assert_eq!(u_sha.hash_out_bits, Some(16.0));

        let u_my = &out.resolved["CR(MyHash)"];
        assert!(u_my.user_defined);
        assert_eq!(u_my.hash_out_bits, Some(16.0));

        let s_sha = &out.resolved["CR(std.hash.SHA256)"];
        assert!(!s_sha.user_defined);
        assert_eq!(s_sha.primitive_id, Some("SHA256"));
        assert_eq!(s_sha.hash_out_bits, Some(256.0));

        let g = &out.resolved["DDH(G)"];
        assert!(g.resolved);
        assert!(g.is_multiplicative_zp_star);
        assert_eq!(g.zp_star_bits, Some(2048.0));

        let p = &out.resolved["BDH(P)"];
        assert!(p.resolved);
        assert!(p.is_symmetric_pairing);
    }
}

mod gw5_b5a_unit_tests {
    use proofoven_syntax::{Spanned, Stmt, TheoremHeaders, TopDecl};

    use crate::RefineProfile;

    use super::super::{
        build_scoped_numeric_env, eval_numeric_str_with_env, resolve_assumptions,
        ResolutionIssueKind, ResolutionOutcome,
    };

    fn find_theorem_headers(items: &[Spanned<TopDecl>], target: &str) -> TheoremHeaders {
        for item in items {
            match &item.node {
                TopDecl::Theorem { name, headers, .. }
                | TopDecl::Lemma { name, headers, .. }
                    if name == target =>
                {
                    return headers.clone();
                }
                TopDecl::Module { body, .. } => {
                    for inner in body {
                        if let TopDecl::Theorem { name, headers, .. }
                        | TopDecl::Lemma { name, headers, .. } = &inner.node
                            && name == target
                        {
                            return headers.clone();
                        }
                    }
                }
                _ => {}
            }
        }
        panic!("theorem {target} not found");
    }

    fn resolve_src(src: &str, thm: &str) -> ResolutionOutcome {
        let ast = proofoven_syntax::parse(src)
            .unwrap_or_else(|e| panic!("parse failed: {e:?}\nsource:\n{src}"));
        let headers = find_theorem_headers(&ast.items, thm);
        resolve_assumptions(&ast.items, &headers, &RefineProfile::default())
    }

    #[test]
    fn gw5_b5a_scoped_const_shadowing_order_independent() {
        let outer_before = r#"
level L2
const N = 3072
module Inner:
  const N = 16
  theorem t
    assuming RSA(N)
    claim: Real ~= Ideal
    bound: Adv(RSA(N))
  proof:
    Real ~> Ideal by egg | loss: 0
"#;
        let outer_after = r#"
level L2
module Inner:
  const N = 16
  theorem t
    assuming RSA(N)
    claim: Real ~= Ideal
    bound: Adv(RSA(N))
  proof:
    Real ~> Ideal by egg | loss: 0
const N = 3072
"#;
        let nested_src = r#"
level L2
module Outer:
  const N = 3072
  const M = N * 2
  module Inner:
    const N = 16
    const M = N * 2
    theorem t
      assuming RSA(N)
      claim: Real ~= Ideal
      bound: Adv(RSA(N))
    proof:
      Real ~> Ideal by egg | loss: 0
const N = 4096
"#;
        assert_eq!(resolve_src(outer_before, "t").resolved["RSA(N)"].modulus_bits, Some(16.0));
        assert_eq!(resolve_src(outer_after, "t").resolved["RSA(N)"].modulus_bits, Some(16.0));

        let ast_before = proofoven_syntax::parse(outer_before).unwrap();
        let ast_after = proofoven_syntax::parse(outer_after).unwrap();
        let ast_nested = proofoven_syntax::parse(nested_src).unwrap();
        assert_eq!(build_scoped_numeric_env(&ast_before.items, "Inner").get("N").copied(), Some(16.0));
        assert_eq!(build_scoped_numeric_env(&ast_after.items, "Inner").get("N").copied(), Some(16.0));
        let nested_env = build_scoped_numeric_env(&ast_nested.items, "Outer.Inner");
        assert_eq!(nested_env.get("N").copied(), Some(16.0));
        assert_eq!(nested_env.get("M").copied(), Some(32.0));
        assert_eq!(eval_numeric_str_with_env("N * 2", &nested_env), Some(32.0));
        assert_eq!(eval_numeric_str_with_env("2^N", &nested_env), Some(65536.0));
        assert_eq!(eval_numeric_str_with_env("NaN", &nested_env), None);
        assert_eq!(eval_numeric_str_with_env("UNKNOWN", &nested_env), None);
    }

    #[test]
    fn gw5_b5a_const_in_dlog_ddh_cdh_mlwe_lwe() {
        let src = r#"
level L2
const OB = 16
const N = 256
const K = 2
const Q = 3329
const ETA = 2
const SIGMA = 3

theorem t
  assuming DLOG(OB), DDH(OB), CDH(OB), MLWE(N, K, Q, ETA), LWE(N, Q, SIGMA)
  claim: Real ~= Ideal
  bound: Adv(DLOG(OB))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        for k in [
            "DLOG(OB)",
            "DDH(OB)",
            "CDH(OB)",
            "MLWE(N,K,Q,ETA)",
            "LWE(N,Q,SIGMA)",
        ] {
            let desc = out.resolved.get(k).unwrap_or_else(|| panic!("missing {k}"));
            assert!(desc.resolved, "{k} must resolve via scoped NumericEnv");
        }
        assert!(
            out.issues
                .iter()
                .all(|i| i.kind != ResolutionIssueKind::UnresolvedArg),
            "unexpected unresolved const issues: {:?}",
            out.issues
        );
    }

    #[test]
    fn gw5_b5a_crhf_numeric_and_scheme_hash_out_bits() {
        let src = r#"
level L2
scheme WeakHash is Hash:
  fn hash(m: Bits(256)) -> Bits(16):
    return m[0:16]

theorem t
  assuming CRHF(16), CollisionResistance(64), CRHF(WeakHash)
  claim: Real ~= Ideal
  bound: Adv(CRHF(16))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        assert_eq!(out.resolved["CRHF(16)"].hash_out_bits, Some(16.0));
        assert_eq!(out.resolved["CollisionResistance(64)"].hash_out_bits, Some(64.0));
        assert_eq!(out.resolved["CRHF(WeakHash)"].hash_out_bits, Some(16.0));
        assert_eq!(out.scheme_hash_out_bits, Some(16.0));
    }

    #[test]
    fn gw5_b5a_multi_curve_known_curves() {
        let src = r#"
level L2
theorem t
  assuming BDH(P256, BLS12-381), DLOG(P192, P521)
  claim: Real ~= Ideal
  bound: Adv(BDH(P256, BLS12-381))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        let bdh = &out.resolved["BDH(P256,BLS12-381)"];
        assert_eq!(bdh.known_curves.len(), 2, "expected 2 curves in {:?}", bdh.known_curves);
        assert_eq!(bdh.known_curve.as_deref(), bdh.known_curves.first().map(String::as_str));

        let dlog = &out.resolved["DLOG(P192,P521)"];
        assert_eq!(dlog.known_curves.len(), 2, "expected 2 curves in {:?}", dlog.known_curves);
        assert_eq!(dlog.known_curve.as_deref(), dlog.known_curves.first().map(String::as_str));
    }

    #[test]
    fn gw5_b5a_mac_tag_width_extraction() {
        let mac32 = r#"
level L2
scheme Mac32 is MAC:
  fn mac(k: Bits(128), m: Bits(128)) -> Bits(32):
    return SHA256(k || m)[0:32]

theorem t
  assuming EUF_CMA(Mac32)
  claim: Mac32 is EUF_CMA
  bound: Adv(EUF_CMA(Mac32))
proof:
  Mac32 ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(mac32, "t").scheme_mac_tag_bits, Some(32.0));

        let mac8_verify_fallback = r#"
level L2
scheme GenMac8 is MAC:
  fn tag(k: Bits(128), m: Bits(128)) -> Tag:
    return SHA256(k || m)
  fn verify(k: Bits(128), m: Bits(128), tag: Bits(8)) -> Bool:
    return true

theorem t
  assuming EUF_CMA(GenMac8)
  claim: GenMac8 is EUF_CMA
  bound: Adv(EUF_CMA(GenMac8))
proof:
  GenMac8 ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(mac8_verify_fallback, "t").scheme_mac_tag_bits, Some(8.0));

        let aead_tuple = r#"
level L2
scheme Aead16 is AEAD:
  fn seal(k: Bits(128), m: Bits(128)) -> (Bits(128), Bits(16)):
    return (m, m[0:16])

theorem t
  assuming INT_CTXT(Aead16)
  claim: Aead16 is INT_CTXT
  bound: Adv(INT_CTXT(Aead16))
proof:
  Aead16 ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(aead_tuple, "t").scheme_mac_tag_bits, Some(16.0));
    }

    #[test]
    fn gw5_b5a_type_alias_sym_tuple_keygen_doubling_and_dist_bits() {
        let alias_src = r#"
level L2
type HalfKey = Bits(16)
type Key = HalfKey
type CycA = CycB
type CycB = CycA

scheme AliasSym is SymEnc:
  fn encrypt(k: Key, m: Bits(128)) -> Bits(128):
    return k xor m

theorem t
  assuming PRP(AliasSym)
  claim: AliasSym is IND_CPA
  bound: Adv(PRP(AliasSym))
proof:
  AliasSym ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(alias_src, "t").scheme_key_bits, Some(16.0));

        let sym_tuple = r#"
level L2
scheme SymPair is SymEnc:
  fn keygen() -> (Bits(8), Bits(8)):
    k1 <-$ Bits(8)
    k2 <-$ Bits(8)
    return (k1, k2)

theorem t
  assuming PRP(SymPair)
  claim: SymPair is IND_CPA
  bound: Adv(PRP(SymPair))
proof:
  SymPair ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(sym_tuple, "t").scheme_key_bits, Some(16.0));

        let sym_tuple_dup = r#"
level L2
scheme SymPairDup is SymEnc:
  fn keygen() -> (Bits(8), Bits(8)):
    k <-$ Bits(8)
    return (k, k)

theorem t
  assuming PRP(SymPairDup)
  claim: SymPairDup is IND_CPA
  bound: Adv(PRP(SymPairDup))
proof:
  SymPairDup ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(sym_tuple_dup, "t").scheme_key_bits, Some(8.0));

        let keygen_double = r#"
level L2
scheme WeakGen is SymEnc:
  fn keygen() -> Bits(128):
    s <-$ Bits(8)
    return s || s || s || s || s || s || s || s || s || s || s || s || s || s || s || s

theorem t
  assuming PRP(WeakGen)
  claim: WeakGen is IND_CPA
  bound: Adv(PRP(WeakGen))
proof:
  WeakGen ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(keygen_double, "t").scheme_key_bits, Some(8.0));

        let dist_src = r#"
const q = 65536
game G:
  a <-$ Z_q
  b <-$ uniform(2^16)
  c <-$ Bits(16)
  d <-$ Byte
  return (a, b, c, d)
"#;
        let ast = proofoven_syntax::parse(dist_src).unwrap();
        let env = build_scoped_numeric_env(&ast.items, "");
        let body = ast
            .items
            .iter()
            .find_map(|i| match &i.node {
                TopDecl::Game { body, .. } => Some(body),
                _ => None,
            })
            .unwrap();
        let bits: Vec<Option<f64>> = body
            .iter()
            .filter_map(|s| match &s.node {
                Stmt::Sample { dist, .. } => {
                    Some(crate::keyspace::dist_bits_for_estimator(&dist.node, &env))
                }
                _ => None,
            })
            .collect();
        assert_eq!(bits, vec![Some(16.0), Some(16.0), Some(16.0), Some(8.0)]);
    }
}
