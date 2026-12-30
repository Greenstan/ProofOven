//! 10,000-case randomized property & fuzz suite + exact 152-rule Lean bijection lock
//! + sub-millisecond performance verification benchmark.

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::One;
use proofoven_certcheck::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

/// Deterministic SplitMix64 PRNG so fuzz tests are 100% reproducible with zero external RNG deps.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }

    fn gen_biguint_bits(&mut self, bits: usize) -> BigUint {
        let words = bits.div_ceil(32).max(1);
        let mut digits = Vec::with_capacity(words);
        for _ in 0..words {
            digits.push(self.next_u64() as u32);
        }
        let mut n = BigUint::new(digits);
        let shift = words * 32 - bits;
        if shift > 0 {
            n >>= shift;
        }
        n
    }

    fn gen_rat(&mut self, max_bits: usize) -> NonNegRat {
        let bits = 1 + self.gen_range(max_bits);
        let num = self.gen_biguint_bits(bits);
        let mut den = self.gen_biguint_bits(bits);
        if den == BigUint::from(0u32) {
            den = BigUint::one();
        }
        NonNegRat::new(num, den).expect("den > 0")
    }

    fn gen_bound(&mut self, max_bits: usize) -> RatBound {
        let const_part = self.gen_rat(max_bits);
        let keys = ["Adv_DDH", "Adv_PRF", "Adv_LWE", "Adv_RO", "Adv_CRHF"];
        let mut terms = BTreeMap::new();
        let n_terms = self.gen_range(4);
        for _ in 0..n_terms {
            let k = keys[self.gen_range(keys.len())].to_string();
            let v = self.gen_rat(max_bits);
            terms.insert(k, v);
        }
        RatBound { const_part, terms }
    }
}

// ============================================================================
// 1. 5,000 Randomized NonNegRat & RatBound Property Tests (up to 512-bit)
// ============================================================================

#[test]
fn fuzz_5000_nonneg_rat_and_rat_bound_properties() {
    let mut rng = Rng::new(0x5072_6f6f_664f_7665);
    let max_bits_limit = 4096u64;

    for i in 0..5_000 {
        // Mix small, medium, and full 512-bit rationals
        let bit_scale = match i % 4 {
            0 => 16,
            1 => 64,
            2 => 256,
            _ => 512,
        };

        let a = rng.gen_rat(bit_scale);
        let b = rng.gen_rat(bit_scale);
        let c = rng.gen_rat(bit_scale);

        // Canonical reduction invariants: den > 0, gcd(num, den) == 1
        assert!(a.den() > &BigUint::from(0u32));
        assert_eq!(a.num().gcd(a.den()), BigUint::one());

        // Addition commutativity & associativity
        let ab = a.checked_add(&b, max_bits_limit).unwrap();
        let ba = b.checked_add(&a, max_bits_limit).unwrap();
        assert_eq!(ab, ba);
        let ab_c = ab.checked_add(&c, max_bits_limit).unwrap();
        let bc = b.checked_add(&c, max_bits_limit).unwrap();
        let a_bc = a.checked_add(&bc, max_bits_limit).unwrap();
        assert_eq!(ab_c, a_bc);

        // Multiplication commutativity & distributivity
        let mul_ab = a.checked_mul(&b, max_bits_limit).unwrap();
        let mul_ba = b.checked_mul(&a, max_bits_limit).unwrap();
        assert_eq!(mul_ab, mul_ba);

        let a_mul_bc = a.checked_mul(&bc, max_bits_limit).unwrap();
        let ab_plus_ac = mul_ab
            .checked_add(&a.checked_mul(&c, max_bits_limit).unwrap(), max_bits_limit)
            .unwrap();
        assert_eq!(a_mul_bc, ab_plus_ac);

        // Total order transitivity & monotonicity of addition
        assert!(a <= ab);
        assert!(b <= ab);
        if a <= b && b <= c {
            assert!(a <= c);
        }

        // JSON lossless round-trip even for 512-bit rationals
        if i % 50 == 0 {
            let s = serde_json::to_string(&a).unwrap();
            let a_rt: NonNegRat = serde_json::from_str(&s).unwrap();
            assert_eq!(a, a_rt);
        }

        // RatBound dominance & sum_bounds properties
        let rb1 = rng.gen_bound(bit_scale.min(128));
        let rb2 = rng.gen_bound(bit_scale.min(128));
        let rb3 = rng.gen_bound(bit_scale.min(128));

        // Reflexivity
        assert!(rb1.dominates(&rb1));
        // Sum dominates each summand
        let sum12 = rb1.checked_add(&rb2, max_bits_limit).unwrap();
        assert!(sum12.dominates(&rb1));
        assert!(sum12.dominates(&rb2));

        // sum_bounds matches fold of checked_add
        let sum123_a = RatBound::sum_bounds([&rb1, &rb2, &rb3], max_bits_limit).unwrap();
        let sum123_b = sum12.checked_add(&rb3, max_bits_limit).unwrap();
        assert_eq!(sum123_a, sum123_b);
        assert!(sum123_a.dominates(&sum12));
        assert!(sum123_a.dominates(&rb1));
        assert!(sum123_a.dominates(&rb2));
        assert!(sum123_a.dominates(&rb3));

        // Strict violation by tiny epsilon fails dominates
        let eps = NonNegRat::from_u64_ratio(1, 1_000_000_007).unwrap();
        let slightly_bigger = RatBound {
            const_part: sum123_a.const_part.add_exact(&eps),
            terms: sum123_a.terms.clone(),
        };
        assert!(!sum123_a.dominates(&slightly_bigger));
        assert!(slightly_bigger.dominates(&sum123_a));
    }
}

// ============================================================================
// 2. 5,000 Randomized CryptoExpr AST + Rule Replay + Single-Node Mutation Tests
// ============================================================================

fn gen_random_atom(rng: &mut Rng) -> CryptoExpr {
    match rng.gen_range(8) {
        0 => CryptoExpr::Var("u".into()),
        1 => CryptoExpr::Var("w".into()),
        2 => CryptoExpr::Var("z".into()),
        3 => CryptoExpr::Var("pk".into()),
        4 => CryptoExpr::Const(CryptoConst::Nat(rng.next_u64() % 100)),
        5 => CryptoExpr::Const(CryptoConst::Sym(format!("sym_{}", rng.next_u64() % 16))),
        6 => CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(CryptoExpr::Var("u".into())),
            Box::new(CryptoExpr::Var("w".into())),
        ),
        _ => CryptoExpr::UnOp(CryptoUnOp::RoHash, Box::new(CryptoExpr::Var("z".into()))),
    }
}

/// Instantiate all free metavariables of `pat` with fresh random subtrees that do NOT
/// mention any bound variable of `pat` (so binder rules remain capture-free!).
fn instantiate_pattern_fresh(
    pat: &CryptoExpr,
    rng: &mut Rng,
    subst: &mut BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<String>,
) -> CryptoExpr {
    match pat {
        CryptoExpr::Var(x) => {
            if bound.contains(x) {
                CryptoExpr::Var(x.clone())
            } else {
                subst
                    .entry(x.clone())
                    .or_insert_with(|| gen_random_atom(rng))
                    .clone()
            }
        }
        CryptoExpr::Const(c) => CryptoExpr::Const(c.clone()),
        CryptoExpr::UnOp(op, e) => CryptoExpr::UnOp(
            *op,
            Box::new(instantiate_pattern_fresh(e, rng, subst, bound)),
        ),
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(instantiate_pattern_fresh(l, rng, subst, bound)),
            Box::new(instantiate_pattern_fresh(r, rng, subst, bound)),
        ),
        CryptoExpr::LetBind(x, val, body) => {
            let v_inst = instantiate_pattern_fresh(val, rng, subst, bound);
            let inserted = bound.insert(x.clone());
            let b_inst = instantiate_pattern_fresh(body, rng, subst, bound);
            if inserted {
                bound.remove(x);
            }
            CryptoExpr::LetBind(x.clone(), Box::new(v_inst), Box::new(b_inst))
        }
        CryptoExpr::Sample(x, dist, body) => {
            let inserted = bound.insert(x.clone());
            let b_inst = instantiate_pattern_fresh(body, rng, subst, bound);
            if inserted {
                bound.remove(x);
            }
            CryptoExpr::Sample(x.clone(), dist.clone(), Box::new(b_inst))
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| instantiate_pattern_fresh(a, rng, subst, bound))
                .collect(),
        ),
    }
}

/// Wrap `inner` inside a random nested context of depth `depth`, returning `(wrapped, path)`.
fn wrap_in_random_context(
    inner: CryptoExpr,
    depth: usize,
    rng: &mut Rng,
) -> (CryptoExpr, ExprPath) {
    if depth == 0 {
        return (inner, ExprPath::Here);
    }
    let (sub_expr, sub_path) = wrap_in_random_context(inner, depth - 1, rng);
    match rng.gen_range(7) {
        0 => (
            CryptoExpr::UnOp(CryptoUnOp::RoHash, Box::new(sub_expr)),
            ExprPath::un_arg(sub_path),
        ),
        1 => (
            CryptoExpr::BinOp(
                CryptoBinOp::Xor,
                Box::new(sub_expr),
                Box::new(gen_random_atom(rng)),
            ),
            ExprPath::bin_l(sub_path),
        ),
        2 => (
            CryptoExpr::BinOp(
                CryptoBinOp::Gexp,
                Box::new(gen_random_atom(rng)),
                Box::new(sub_expr),
            ),
            ExprPath::bin_r(sub_path),
        ),
        3 => (
            CryptoExpr::LetBind(
                "ctx_v".into(),
                Box::new(sub_expr),
                Box::new(gen_random_atom(rng)),
            ),
            ExprPath::let_val(sub_path),
        ),
        4 => (
            CryptoExpr::LetBind(
                "ctx_v".into(),
                Box::new(gen_random_atom(rng)),
                Box::new(sub_expr),
            ),
            ExprPath::let_body(sub_path),
        ),
        5 => (
            CryptoExpr::Sample("ctx_s".into(), "BitVec".into(), Box::new(sub_expr)),
            ExprPath::sample_body(sub_path),
        ),
        _ => (
            CryptoExpr::App(
                "ctx_fn".into(),
                vec![gen_random_atom(rng), sub_expr, gen_random_atom(rng)],
            ),
            ExprPath::app_arg(1, sub_path),
        ),
    }
}

/// Mutate a single node in `expr` so the resulting AST is strictly different from `expr`.
fn mutate_single_node(expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(s) => CryptoExpr::Var(format!("{s}_tampered")),
        CryptoExpr::Const(CryptoConst::Zero) => CryptoExpr::Const(CryptoConst::One),
        CryptoExpr::Const(_) => CryptoExpr::Const(CryptoConst::Zero),
        CryptoExpr::UnOp(op, e) => CryptoExpr::UnOp(*op, Box::new(mutate_single_node(e))),
        CryptoExpr::BinOp(op, l, r) => {
            CryptoExpr::BinOp(*op, Box::new(mutate_single_node(l)), r.clone())
        }
        CryptoExpr::LetBind(x, v, b) => {
            CryptoExpr::LetBind(x.clone(), Box::new(mutate_single_node(v)), b.clone())
        }
        CryptoExpr::Sample(x, d, b) => {
            CryptoExpr::Sample(x.clone(), d.clone(), Box::new(mutate_single_node(b)))
        }
        CryptoExpr::App(f, args) => {
            let mut new_args = args.clone();
            if let Some(first) = new_args.first_mut() {
                *first = mutate_single_node(first);
            } else {
                new_args.push(CryptoExpr::Const(CryptoConst::Bot));
            }
            CryptoExpr::App(f.clone(), new_args)
        }
    }
}

fn seed_guarded_rule_subst(rule_id: &str, subst: &mut BTreeMap<String, CryptoExpr>) {
    match rule_id {
        "rw_mul_mask_left_elim" => {
            subst.insert("m".into(), CryptoExpr::Const(CryptoConst::One));
        }
        "rw_aead_aad_mismatch_reject" => {
            subst.insert("ad1".into(), CryptoExpr::Const(CryptoConst::Sym("ad1".into())));
            subst.insert("ad2".into(), CryptoExpr::Const(CryptoConst::Sym("ad2".into())));
        }
        "rw_frame_disjoint_table_swap" => {
            subst.insert("k1".into(), CryptoExpr::Const(CryptoConst::Sym("k1".into())));
            subst.insert("k2".into(), CryptoExpr::Const(CryptoConst::Sym("k2".into())));
        }
        "rw_presample_reprogram_disjoint" => {
            subst.insert("kv".into(), CryptoExpr::Const(CryptoConst::Sym("kv".into())));
            subst.insert("k".into(), CryptoExpr::Const(CryptoConst::Sym("k".into())));
        }
        "rw_frame_fresh_comm" => {
            subst.insert("s1".into(), CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Var("fs1".into())]));
            subst.insert("s2".into(), CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Var("fs2".into())]));
        }
        "rw_frame_indep_drop_unused" => {
            subst.insert("s".into(), CryptoExpr::App("unused_frame".into(), vec![CryptoExpr::Var("uf1".into())]));
        }
        "rw_itree_reject_uniform" => {
            subst.insert(
                "k".into(),
                CryptoExpr::App(
                    "indep_reject_param".into(),
                    vec![CryptoExpr::Const(CryptoConst::Nat(1))],
                ),
            );
        }
        "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => {
            subst.insert("pk".into(), CryptoExpr::Var("pk$kp$1".into()));
            subst.insert("td".into(), CryptoExpr::Var("td$kp$1".into()));
        }
        "rw_kem_encaps_decaps_roundtrip"
        | "rw_paillier_rerand_dec"
        | "rw_elgamal_rerand_dec"
        | "rw_gm_rerand_dec" => {
            subst.insert("pk".into(), CryptoExpr::Var("pk$kp$1".into()));
            subst.insert("sk".into(), CryptoExpr::Var("sk$kp$1".into()));
        }
        "rw_effect_sample_swap" => {
            subst.insert("x".into(), CryptoExpr::Var("x_fresh".into()));
            subst.insert("y".into(), CryptoExpr::Var("y_fresh".into()));
            subst.insert("e".into(), CryptoExpr::Var("e_pure".into()));
            subst.insert("D".into(), CryptoExpr::Var("D_pure".into()));
        }
        _ => {}
    }
}

#[test]
fn fuzz_5000_crypto_expr_ast_replay_and_mutation_rejection() {
    let table = canonical_rule_table();
    assert_eq!(table.len(), 153);
    let mut rng = Rng::new(0xC0DE_CAFE_BEEF_1337);

    for i in 0..5_000 {
        let rule = &table[i % table.len()];
        let mut subst = BTreeMap::new();
        seed_guarded_rule_subst(rule.rule_id, &mut subst);
        let mut bound = BTreeSet::new();
        let inst_lhs = instantiate_pattern_fresh(&rule.lhs, &mut rng, &mut subst, &mut bound);
        let ctx_depth = rng.gen_range(5);
        let (lhs, path) = wrap_in_random_context(inst_lhs, ctx_depth, &mut rng);

        // Apply rule forward deterministically
        let rhs_1 = apply_rule_at(rule, RewriteDir::Forward, &path, &lhs)
            .unwrap_or_else(|| panic!("rule {} failed to apply on iteration {}", rule.rule_id, i));
        let rhs_2 = apply_rule_at(rule, RewriteDir::Forward, &path, &lhs).unwrap();
        assert_eq!(rhs_1, rhs_2, "apply_rule_at must be deterministic");

        // Verify Lean index path round-trip
        let indices = path.to_indices().expect("valid path has indices");
        let path_rt = ExprPath::from_indices(&indices, &lhs).expect("round-trip path");
        assert_eq!(path, path_rt);

        // Valid replay MUST accept
        let step = CryptoExprStep {
            rule_id: rule.rule_id.to_string(),
            dir: RewriteDir::Forward,
            path: path.clone(),
        };
        assert!(
            replay_crypto_expr_steps(&lhs, &rhs_1, &[step.clone()], 128, 16_384).is_ok(),
            "valid replay failed for rule {}",
            rule.rule_id
        );

        // Single-node mutation of rhs MUST be rejected!
        let mutated_rhs = mutate_single_node(&rhs_1);
        assert_ne!(mutated_rhs, rhs_1);
        assert_eq!(
            replay_crypto_expr_steps(&lhs, &mutated_rhs, &[step], 128, 16_384),
            Err(ReplayError::FinalExprMismatch),
            "mutated rhs MUST be rejected for rule {}",
            rule.rule_id
        );
    }
}

// ============================================================================
// 3. Exact 152-Rule Bijection Lock vs. CryptoExpr.lean & RewriteSoundness.lean
// ============================================================================

fn repo_root() -> PathBuf {
    // CARGO_MANIFEST_DIR is .../compiler/crates/proofoven-certcheck
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn extract_crypto_expr_lean_rules(src: &str) -> Vec<String> {
    // Extract every `⟨"rw_...", ...⟩` across `rules_s1 .. rules_p6_rest` feeding `canonicalRuleTable`
    let start = src
        .find("def rules_s1")
        .or_else(|| src.find("def canonicalRuleTable"))
        .expect("canonicalRuleTable rules not found in CryptoExpr.lean");
    let end = src[start..]
        .find("theorem canonicalRuleTable_length")
        .expect("canonicalRuleTable_length not found in CryptoExpr.lean");
    let section = &src[start..start + end];

    let mut rules = Vec::new();
    let mut rest = section;
    while let Some(pos) = rest.find("⟨\"rw_") {
        let after_quote = &rest[pos + "⟨\"".len()..];
        let end_quote = after_quote.find('"').expect("unterminated rule string");
        rules.push(after_quote[..end_quote].to_string());
        rest = &after_quote[end_quote + 1..];
    }
    rules
}

fn extract_rewrite_soundness_theorems(src: &str) -> BTreeSet<String> {
    let mut ids = BTreeSet::new();
    for line in src.lines() {
        let trimmed = line.trim();
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        for win in tokens.windows(2) {
            if win[0] == "theorem" {
                let raw: String = win[1]
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.')
                    .collect();
                let leaf = raw.rsplit('.').next().unwrap_or(&raw);
                if let Some(id) = leaf.strip_suffix("_sound") {
                    if id.starts_with("rw_") {
                        ids.insert(id.to_string());
                    }
                }
            }
        }
    }
    ids
}

#[test]
fn exact_152_rule_bijection_lock_against_lean_kernel() {
    let rust_ids: Vec<String> = canonical_rule_ids()
        .into_iter()
        .map(String::from)
        .collect();
    assert_eq!(rust_ids.len(), 153, "Rust canonical table must have 153 rules");

    let rust_set: BTreeSet<String> = rust_ids.iter().cloned().collect();
    assert_eq!(rust_set.len(), 153, "Rust rule IDs must be unique (no duplicates)");

    let root = repo_root();
    let crypto_expr_path = root.join("lean/ProofOven/Kernel/CryptoExpr.lean");
    let soundness_path = root.join("lean/ProofOven/Metatheory/RewriteSoundness.lean");

    let crypto_expr_src = fs::read_to_string(&crypto_expr_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", crypto_expr_path.display()));
    let lean_table_ids = extract_crypto_expr_lean_rules(&crypto_expr_src);

    assert_eq!(
        lean_table_ids.len(),
        153,
        "CryptoExpr.lean must have 153 rules"
    );
    assert_eq!(
        rust_ids, lean_table_ids,
        "proofoven-certcheck canonical_rule_ids() MUST match CryptoExpr.lean 1-to-1 in exact order!"
    );

    let soundness_src = fs::read_to_string(&soundness_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", soundness_path.display()));
    let soundness_ids = extract_rewrite_soundness_theorems(&soundness_src);

    let missing_in_soundness: Vec<&String> = rust_set.difference(&soundness_ids).collect();
    let extra_in_soundness: Vec<&String> = soundness_ids.difference(&rust_set).collect();
    assert!(
        missing_in_soundness.is_empty() && extra_in_soundness.is_empty(),
        "153-rule bijection mismatch vs RewriteSoundness.lean! missing={missing_in_soundness:?}, extra={extra_in_soundness:?}"
    );
    assert_eq!(soundness_ids.len(), 153);
}

// ============================================================================
// 4. Sub-Millisecond Latency Verification (< 1.0 ms median)
// ============================================================================

#[test]
fn performance_check_certificate_median_under_1ms() {
    let mut terms = BTreeMap::new();
    terms.insert("Adv_DDH".to_string(), NonNegRat::one());
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "ElGamal_Perf_Bench".into(),
        theorem_name: "elgamal_perf_l3".into(),
        typed_ir_blake3: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef".into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G4".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: RatBound {
            const_part: NonNegRat::from_u64_ratio(3, 1000).unwrap(),
            terms: BTreeMap::new(),
        },
        hops: vec![
            HopProof {
                from_game: "G0".into(),
                to_game: "G1".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Gexp,
                        Box::new(CryptoExpr::Var("g".into())),
                        Box::new(CryptoExpr::BinOp(
                            CryptoBinOp::ModAdd,
                            Box::new(CryptoExpr::Var("a".into())),
                            Box::new(CryptoExpr::Var("b".into())),
                        )),
                    ),
                    rhs: CryptoExpr::BinOp(
                        CryptoBinOp::Gexp,
                        Box::new(CryptoExpr::Var("g".into())),
                        Box::new(CryptoExpr::BinOp(
                            CryptoBinOp::ModAdd,
                            Box::new(CryptoExpr::Var("b".into())),
                            Box::new(CryptoExpr::Var("a".into())),
                        )),
                    ),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_add_comm".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::bin_r(ExprPath::Here),
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G1".into(),
                to_game: "G2".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Var("m".into())),
                        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
                    ),
                    rhs: CryptoExpr::Var("m".into()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_right".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G2".into(),
                to_game: "G3".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
                        Box::new(CryptoExpr::Var("m".into())),
                    ),
                    rhs: CryptoExpr::Var("m".into()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_left".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G3".into(),
                to_game: "G4".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Var("a".into())),
                        Box::new(CryptoExpr::Var("b".into())),
                    ),
                    rhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Var("b".into())),
                        Box::new(CryptoExpr::Var("a".into())),
                    ),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_comm".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
            },
        ],
        axioms: vec!["propext".into(), "Classical.choice".into(), "Quot.sound".into()],
        lrat_proofs: vec![AttachedLratProof {
            name: "unsat_core".into(),
            cnf: vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]],
            steps: vec![
                LratStep::Add {
                    cid: 5,
                    lits: vec![1],
                    hints: vec![1, 2],
                },
                LratStep::Add {
                    cid: 6,
                    lits: vec![],
                    hints: vec![5, 3, 4],
                },
            ],
        }],
    };
    cert.seal_pure_digest();
    let limits = CheckLimits::default();

    // Warmup
    for _ in 0..10 {
        assert!(check_certificate(&cert, &limits).accepted);
    }

    let mut samples_us = Vec::with_capacity(200);
    for _ in 0..200 {
        let t0 = Instant::now();
        let res = check_certificate(&cert, &limits);
        let dt = t0.elapsed().as_micros();
        assert!(res.accepted);
        samples_us.push(dt);
    }
    samples_us.sort_unstable();
    let median_us = samples_us[samples_us.len() / 2];
    let p95_us = samples_us[(samples_us.len() * 95) / 100];
    eprintln!(
        "proofoven-certcheck latency (4-hop L3 + LRAT): median = {} us ({:.3} ms), p95 = {} us ({:.3} ms)",
        median_us,
        median_us as f64 / 1000.0,
        p95_us,
        p95_us as f64 / 1000.0
    );
    assert!(
        median_us < 1_000,
        "median check_certificate latency {} us exceeded 1.0 ms target!",
        median_us
    );
}
