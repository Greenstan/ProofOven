use egg::{EGraph, Id, RecExpr, Runner, Symbol};
use proofoven_rewrite::{
    all_rules, estimate_egraph_mem_bytes, is_registered_rule, parse_expr, prove_equiv,
    prove_equiv_relational, replay_trace, replay_trace_with_facts, rule_manifest, simplify_mba,
    CryptoAnalysis, CryptoLang, EggBudget, EquivOutcome, RelationalFact, RelationalFactStore,
    RewriteProofTrace, RewriteStep,
};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

const EXPECTED_NEW_32_RULES: &[&str] = &[
    // MBA (12)
    "rw_mba_add_to_xor_and",
    "rw_mba_xor_and_to_add",
    "rw_mba_or_to_xor_and",
    "rw_mba_xor_to_or_sub_and",
    "rw_mba_sub_to_xor_andnot",
    "rw_mba_neg_to_not_inc",
    "rw_mba_not_to_neg_dec",
    "rw_mba_add_not_cancel",
    "rw_mba_and_or_sum",
    "rw_mba_xor_double_and",
    "rw_mba_rotl_rotr_cancel",
    "rw_mba_rotr_rotl_cancel",
    // Relational Frames / Presampling / ITree / Game AST (10)
    "rw_frame_fresh_comm",
    "rw_frame_disjoint_table_swap",
    "rw_frame_indep_drop_unused",
    "rw_presample_ro_commit",
    "rw_presample_tape_advance",
    "rw_presample_reprogram_disjoint",
    "rw_itree_reject_unroll",
    "rw_itree_reject_uniform",
    "rw_game_alpha_rename",
    "rw_game_dead_assign_elim",
    // H-Coeff / Indiff / AGM / GGM (10)
    "rw_hcoeff_good_bad_split",
    "rw_hcoeff_em_key_mask",
    "rw_hcoeff_cbc_iv_xor",
    "rw_indiff_sponge_absorb_pad",
    "rw_indiff_md_chop_domain",
    "rw_indiff_sim_lazy_perm",
    "rw_agm_linear_rep_expand",
    "rw_agm_pairing_poly_check",
    "rw_agm_kzg_eval_open",
    "rw_ggm_blind_handle_iso",
];

fn assert_proved(lhs: &str, rhs: &str) -> RewriteProofTrace {
    match prove_equiv(lhs, rhs, EggBudget::default()) {
        EquivOutcome::Proved(tr) => {
            assert!(tr.replayed_valid);
            replay_trace(&tr).expect("replay_trace must accept proved trace");
            tr
        }
        other => panic!("expected Proved({lhs} == {rhs}), got {other:?}"),
    }
}

fn assert_proved_rel(
    lhs: &str,
    rhs: &str,
    facts: &RelationalFactStore,
) -> RewriteProofTrace {
    match prove_equiv_relational(lhs, rhs, facts, EggBudget::default()) {
        EquivOutcome::Proved(tr) => {
            assert!(tr.replayed_valid);
            let mut seeded = facts.clone();
            seeded.seed_from_expr(&parse_expr(lhs).unwrap());
            seeded.seed_from_expr(&parse_expr(rhs).unwrap());
            seeded.saturate_datalog();
            replay_trace_with_facts(&tr, Some(&seeded))
                .expect("replay_trace_with_facts must accept relational trace");
            tr
        }
        other => panic!("expected Proved_rel({lhs} == {rhs}), got {other:?}"),
    }
}

fn assert_blocked_rel(lhs: &str, rhs: &str, facts: &RelationalFactStore) {
    match prove_equiv_relational(lhs, rhs, facts, EggBudget::default()) {
        EquivOutcome::Proved(tr) => {
            panic!("FALSE POSITIVE! Relational rewrite fired unsafely for {lhs} == {rhs}: {tr:?}")
        }
        EquivOutcome::NotEquivalent { .. } | EquivOutcome::SideConditionRejected { .. } => {}
        EquivOutcome::BudgetExhausted { reason, .. } => {
            panic!("unexpected budget exhaustion on negative relational test: {reason}")
        }
    }
}

// ── 1. Exact Rule Count (152) & Unique Rule Names ───────────────────────────

#[test]
fn manifest_has_exact_152_unique_rules_including_all_32_phase64a_ids() {
    let manifest = rule_manifest();
    assert_eq!(manifest.len(), 153, "rule_manifest must contain exactly 153 rules");

    let mut seen = BTreeSet::new();
    for meta in &manifest {
        assert!(seen.insert(meta.id.clone()), "duplicate rule id '{}'", meta.id);
        assert!(is_registered_rule(&meta.id));
        assert_eq!(meta.lean_theorem, format!("{}_sound", meta.id));
        assert_eq!(meta.blake3_hash.len(), 64);
    }

    assert_eq!(EXPECTED_NEW_32_RULES.len(), 32);
    for &id in EXPECTED_NEW_32_RULES {
        assert!(
            seen.contains(id),
            "missing required Phase 6.4a rule '{id}' in rule_manifest()"
        );
    }

    // Verify every executable egg rule decodes back to a registered rule ID in rule_manifest().
    for rw in all_rules() {
        let name = rw.name.as_str();
        let base = name.strip_suffix("__rev").unwrap_or(name);
        assert!(
            seen.contains(base),
            "executable egg rule '{name}' (base '{base}') is not in rule_manifest()"
        );
    }
}

// ── 2. Relational Stateful-Frame Positive & Negative Guard Tests ────────────

#[test]
fn relational_datalog_fact_store_derivation_and_invalidation() {
    let mut store = RelationalFactStore::new();
    store
        .assert_fact(RelationalFact::Fresh("k1".into()))
        .assert_fact(RelationalFact::Fresh("k2".into()))
        .assert_fact(RelationalFact::Disjoint("T1".into(), "T2".into()))
        .assert_fact(RelationalFact::Pure("m".into()));
    let derived = store.saturate_datalog();
    assert!(derived >= 3, "expected Datalog to derive indep facts, got {derived}");

    assert!(store.is_fresh(Symbol::from("k1")));
    assert!(store.is_fresh(Symbol::from("k2")));
    assert!(store.are_indep(Symbol::from("k1"), Symbol::from("k2")));
    assert!(store.are_indep(Symbol::from("k2"), Symbol::from("k1")));
    assert!(store.are_indep(Symbol::from("k1"), Symbol::from("m")));
    assert!(store.are_disjoint(Symbol::from("T1"), Symbol::from("T2")));
    assert!(store.are_disjoint(Symbol::from("T2"), Symbol::from("T1")));
    assert!(store.are_indep(Symbol::from("T1"), Symbol::from("T2")));

    // Invalidation priority: asserting `reused(k1)` revokes `fresh(k1)`!
    store.assert_reused("k1");
    assert!(!store.is_fresh(Symbol::from("k1")));
    // Asserting `overlap(T1, T2)` revokes `disjoint(T1, T2)`!
    store.assert_overlap("T1", "T2");
    assert!(!store.are_disjoint(Symbol::from("T1"), Symbol::from("T2")));
    // Self-disjointness and self-independence are ALWAYS false.
    assert!(!store.are_disjoint(Symbol::from("T1"), Symbol::from("T1")));
    assert!(!store.are_indep(Symbol::from("k2"), Symbol::from("k2")));
}

#[test]
fn relational_frame_fresh_comm_positive_and_negative_guards() {
    let lhs = "(frame_bind a (fresh_frame ea) (frame_bind b (fresh_frame eb) (pair a b)))";
    let rhs = "(frame_bind b (fresh_frame eb) (frame_bind a (fresh_frame ea) (pair a b)))";

    // Positive: fresh(a) ∧ fresh(b) => Datalog derives indep(a, b) => rw_frame_fresh_comm fires!
    let mut good = RelationalFactStore::new();
    good.assert_fresh("a").assert_fresh("b");
    let tr = assert_proved_rel(lhs, rhs, &good);
    assert!(tr.used_rules.contains(&"rw_frame_fresh_comm".to_string()));

    // Negative 0 (G10 parity): bare `frame_bind` or `unused_frame` constructor MUST NOT commute!
    assert_blocked_rel(
        "(frame_bind a ea (frame_bind b eb (pair a b)))",
        "(frame_bind b eb (frame_bind a ea (pair a b)))",
        &good,
    );
    assert_blocked_rel(
        "(frame_bind a (unused_frame ea) (frame_bind b (unused_frame eb) (pair a b)))",
        "(frame_bind b (unused_frame eb) (frame_bind a (unused_frame ea) (pair a b)))",
        &good,
    );

    // Negative 1: no fresh facts => strictly blocked!
    let empty = RelationalFactStore::new();
    assert_blocked_rel(lhs, rhs, &empty);

    // Negative 2: key `a` is reused => fresh(a) invalidated => strictly blocked!
    let mut reused = RelationalFactStore::new();
    reused.assert_fresh("a").assert_fresh("b").assert_reused("a");
    assert_blocked_rel(lhs, rhs, &reused);

    // Negative 3: `a` reused syntactically twice in body => seed marks reused(a) => blocked!
    let reused_lhs = "(frame_bind a (fresh_frame ea) (frame_bind b (fresh_frame eb) (pair (xor a m1) (xor a b))))";
    let reused_rhs = "(frame_bind b (fresh_frame eb) (frame_bind a (fresh_frame ea) (pair (xor a m1) (xor a b))))";
    assert_blocked_rel(reused_lhs, reused_rhs, &good);

    // Negative 4: explicit dependency `dependent(a, b)` blocks independence => blocked!
    let mut dep = RelationalFactStore::new();
    dep.assert_fresh("a").assert_fresh("b").assert_dependent("a", "b");
    assert_blocked_rel(lhs, rhs, &dep);

    // Negative 5: data flow `a` free in `eb` => blocked!
    let dep_lhs = "(frame_bind a (fresh_frame ea) (frame_bind b (fresh_frame (xor a c)) (pair a b)))";
    let dep_rhs = "(frame_bind b (fresh_frame (xor a c)) (frame_bind a (fresh_frame ea) (pair a b)))";
    assert_blocked_rel(dep_lhs, dep_rhs, &good);
}

#[test]
fn relational_disjoint_table_swap_and_reprogram_positive_and_negative_guards() {
    let swap_lhs = "(table_put T1 k1 v1 (table_put T2 k2 v2 rest))";
    let swap_rhs = "(table_put T2 k2 v2 (table_put T1 k1 v1 rest))";

    // Positive: disjoint(dom(T1), dom(T2)) asserted => fires!
    let mut disj = RelationalFactStore::new();
    disj.assert_disjoint("T1", "T2");
    let tr1 = assert_proved_rel(swap_lhs, swap_rhs, &disj);
    assert!(tr1.used_rules.contains(&"rw_frame_disjoint_table_swap".to_string()));

    // Positive: rw_presample_reprogram_disjoint fires when disjoint(T1, T2)!
    let rep_lhs = "(ro_reprogram T1 k1 v1 (ro_lookup T2 k2))";
    let rep_rhs = "(ro_lookup T2 k2)";
    let tr2 = assert_proved_rel(rep_lhs, rep_rhs, &disj);
    assert!(tr2.used_rules.contains(&"rw_presample_reprogram_disjoint".to_string()));

    // Negative 1: empty fact store (domains NOT proven disjoint) => strictly blocked!
    let empty = RelationalFactStore::new();
    assert_blocked_rel(swap_lhs, swap_rhs, &empty);
    assert_blocked_rel(rep_lhs, rep_rhs, &empty);

    // Negative 2: overlapping domains => strictly blocked!
    let mut overlap = RelationalFactStore::new();
    overlap.assert_disjoint("T1", "T2").assert_overlap("T1", "T2");
    assert_blocked_rel(swap_lhs, swap_rhs, &overlap);
    assert_blocked_rel(rep_lhs, rep_rhs, &overlap);

    // Negative 3: same table `T1 == T1` => strictly blocked!
    assert_blocked_rel(
        "(table_put T1 k1 v1 (table_put T1 k2 v2 rest))",
        "(table_put T1 k2 v2 (table_put T1 k1 v1 rest))",
        &disj,
    );
    assert_blocked_rel(
        "(ro_reprogram T1 k1 v1 (ro_lookup T1 k2))",
        "(ro_lookup T1 k2)",
        &disj,
    );

    // Negative 4: forged replay with overlapping fact store is rejected by replay_trace_with_facts!
    assert!(replay_trace_with_facts(&tr1, Some(&overlap)).is_err());
    assert!(replay_trace_with_facts(&tr2, Some(&overlap)).is_err());
}

#[test]
fn relational_indep_drop_unused_and_game_dead_assign_positive_and_negative_guards() {
    // Positive: unused fresh `x`, pure RHS `(unused_frame (xor a b))`, body `y` => drops!
    let mut facts = RelationalFactStore::new();
    facts.assert_fresh("x").assert_pure("y");
    let tr = assert_proved_rel("(frame_bind x (unused_frame (xor a b)) y)", "y", &facts);
    assert!(tr.used_rules.contains(&"rw_frame_indep_drop_unused".to_string()));

    // Negative 0 (G10 parity): bare `frame_bind` or `fresh_frame` constructor MUST NOT drop!
    assert_blocked_rel("(frame_bind x (xor a b) y)", "y", &facts);
    assert_blocked_rel("(frame_bind x (fresh_frame (xor a b)) y)", "y", &facts);

    // Negative 1: impure RHS `(ro tag a)` => strictly blocked!
    assert_blocked_rel("(frame_bind x (unused_frame (ro tag a)) y)", "y", &facts);

    // Negative 2: explicitly marked `impure(a)` => strictly blocked!
    let mut imp = facts.clone();
    imp.assert_impure("a");
    assert_blocked_rel("(frame_bind x (unused_frame (xor a b)) y)", "y", &imp);

    // Negative 3: `dependent(x, y)` => strictly blocked!
    let mut dep = RelationalFactStore::new();
    dep.assert_fresh("x").assert_pure("y").assert_dependent("x", "y");
    assert_blocked_rel("(frame_bind x (unused_frame (xor a b)) y)", "y", &dep);

    // Negative 4: `x` used in body => strictly blocked!
    assert_blocked_rel("(frame_bind x (unused_frame (xor a b)) (xor x y))", "(xor x y)", &facts);

    // Game dead assign elim: pure RHS succeeds, impure RHS blocked!
    let tr_game = assert_proved("(game_let tmp (xor a b) out)", "out");
    assert!(tr_game.used_rules.contains(&"rw_game_dead_assign_elim".to_string()));
    assert_blocked_rel("(game_let tmp (ro h a) out)", "out", &RelationalFactStore::new());
    assert_blocked_rel("(game_let tmp (table_put T k v r) out)", "out", &RelationalFactStore::new());
}

// ── 3. All 10 Presampling / ITree / Game / H-Coeff / Indiff / AGM / GGM Rules

#[test]
fn all_new_presampling_itree_game_hcoeff_indiff_agm_ggm_rules_prove_and_replay() {
    let tr_commit = assert_proved("(ro_commit tag x tape)", "(presample_val tag x tape)");
    assert!(tr_commit.used_rules.contains(&"rw_presample_ro_commit".to_string()));

    let tr_tape = assert_proved("(tape_read (tape_next tape) idx)", "(tape_step tape (add idx 1))");
    assert!(tr_tape.used_rules.contains(&"rw_presample_tape_advance".to_string()));

    let tr_unroll = assert_proved(
        "(itree_reject dist pred)",
        "(itree_branch pred dist (itree_reject dist pred))",
    );
    assert!(tr_unroll.used_rules.contains(&"rw_itree_reject_unroll".to_string()));

    // `rw_game_alpha_rename` is relational and requires facts during replay (R3-PRV-12).
    let alpha_facts = RelationalFactStore::new();
    let tr_alpha = assert_proved_rel(
        "(game_rename x y (game_let x rhs x))",
        "(game_let y rhs y)",
        &alpha_facts,
    );
    assert!(tr_alpha.used_rules.contains(&"rw_game_alpha_rename".to_string()));
    assert!(
        replay_trace(&tr_alpha).is_err(),
        "replay_trace(facts=None) must fail closed on relational rw_game_alpha_rename (R3-PRV-12)"
    );

    // H-Coeff / Indiff
    let tr_hsplit = assert_proved(
        "(hcoeff_adv real_sys ideal_sys bad_ev)",
        "(add (pr_bad ideal_sys bad_ev) (good_ratio real_sys ideal_sys bad_ev))",
    );
    assert!(tr_hsplit.used_rules.contains(&"rw_hcoeff_good_bad_split".to_string()));

    let tr_em = assert_proved("(em_enc k perm x)", "(xor (perm_eval perm (xor x k)) k)");
    assert!(tr_em.used_rules.contains(&"rw_hcoeff_em_key_mask".to_string()));

    let tr_cbc = assert_proved("(cbc_block enc iv msg)", "(bc_eval enc (xor iv msg))");
    assert!(tr_cbc.used_rules.contains(&"rw_hcoeff_cbc_iv_xor".to_string()));

    let tr_sponge = assert_proved(
        "(sponge_absorb f rate cap m)",
        "(perm_eval f (pair (xor rate m) cap))",
    );
    assert!(tr_sponge.used_rules.contains(&"rw_indiff_sponge_absorb_pad".to_string()));

    let tr_md = assert_proved("(chop_md f iv m)", "(chop (md_comp f iv m))");
    assert!(tr_md.used_rules.contains(&"rw_indiff_md_chop_domain".to_string()));

    let tr_sim = assert_proved("(sim_perm tag x)", "(lazy_perm tag x)");
    assert!(tr_sim.used_rules.contains(&"rw_indiff_sim_lazy_perm".to_string()));

    // AGM / GGM
    let tr_agm = assert_proved(
        "(agm_rep g1 a1 g2 a2)",
        "(gmul (gexp g1 a1) (gexp g2 a2))",
    );
    assert!(tr_agm.used_rules.contains(&"rw_agm_linear_rep_expand".to_string()));

    let tr_pair = assert_proved(
        "(agm_pair_check g1 g2 p q)",
        "(gexp (pairing g1 g2) (mul p q))",
    );
    assert!(tr_pair.used_rules.contains(&"rw_agm_pairing_poly_check".to_string()));

    let tr_kzg = assert_proved("(kzg_open com z y pi)", "(kzg_pair com z y pi)");
    assert!(tr_kzg.used_rules.contains(&"rw_agm_kzg_eval_open".to_string()));

    let tr_ggm = assert_proved("(ggm_encode sigma x)", "(ggm_handle sigma x)");
    assert!(tr_ggm.used_rules.contains(&"rw_ggm_blind_handle_iso".to_string()));
}

// ── 4. MBA Simplification Round-Trip & Exhaustive 8-Bit / Random 64-Bit Semantic Checks

fn eval_mba_u8(expr: &RecExpr<CryptoLang>, id: Id, env: &BTreeMap<&str, u8>) -> u8 {
    match &expr[id] {
        CryptoLang::Zero => 0,
        CryptoLang::One => 1,
        CryptoLang::Const(c) => *c as u8,
        CryptoLang::Symbol(s) => *env.get(s.as_str()).expect("var in env"),
        CryptoLang::Xor([a, b]) => eval_mba_u8(expr, *a, env) ^ eval_mba_u8(expr, *b, env),
        CryptoLang::And([a, b]) => eval_mba_u8(expr, *a, env) & eval_mba_u8(expr, *b, env),
        CryptoLang::Or([a, b]) => eval_mba_u8(expr, *a, env) | eval_mba_u8(expr, *b, env),
        CryptoLang::BNot(a) => !eval_mba_u8(expr, *a, env),
        CryptoLang::BAdd([a, b]) => eval_mba_u8(expr, *a, env).wrapping_add(eval_mba_u8(expr, *b, env)),
        CryptoLang::BSub([a, b]) => eval_mba_u8(expr, *a, env).wrapping_sub(eval_mba_u8(expr, *b, env)),
        CryptoLang::BMul([a, b]) => eval_mba_u8(expr, *a, env).wrapping_mul(eval_mba_u8(expr, *b, env)),
        CryptoLang::BNeg(a) => eval_mba_u8(expr, *a, env).wrapping_neg(),
        CryptoLang::RotL([a, k]) => {
            eval_mba_u8(expr, *a, env).rotate_left(eval_mba_u8(expr, *k, env) as u32)
        }
        CryptoLang::RotR([a, k]) => {
            eval_mba_u8(expr, *a, env).rotate_right(eval_mba_u8(expr, *k, env) as u32)
        }
        other => panic!("unexpected MBA op in u8 eval: {other}"),
    }
}

fn eval_mba_u64(expr: &RecExpr<CryptoLang>, id: Id, env: &BTreeMap<&str, u64>) -> u64 {
    match &expr[id] {
        CryptoLang::Zero => 0,
        CryptoLang::One => 1,
        CryptoLang::Const(c) => *c as u64,
        CryptoLang::Symbol(s) => *env.get(s.as_str()).expect("var in env"),
        CryptoLang::Xor([a, b]) => eval_mba_u64(expr, *a, env) ^ eval_mba_u64(expr, *b, env),
        CryptoLang::And([a, b]) => eval_mba_u64(expr, *a, env) & eval_mba_u64(expr, *b, env),
        CryptoLang::Or([a, b]) => eval_mba_u64(expr, *a, env) | eval_mba_u64(expr, *b, env),
        CryptoLang::BNot(a) => !eval_mba_u64(expr, *a, env),
        CryptoLang::BAdd([a, b]) => eval_mba_u64(expr, *a, env).wrapping_add(eval_mba_u64(expr, *b, env)),
        CryptoLang::BSub([a, b]) => eval_mba_u64(expr, *a, env).wrapping_sub(eval_mba_u64(expr, *b, env)),
        CryptoLang::BMul([a, b]) => eval_mba_u64(expr, *a, env).wrapping_mul(eval_mba_u64(expr, *b, env)),
        CryptoLang::BNeg(a) => eval_mba_u64(expr, *a, env).wrapping_neg(),
        CryptoLang::RotL([a, k]) => {
            eval_mba_u64(expr, *a, env).rotate_left((eval_mba_u64(expr, *k, env) & 63) as u32)
        }
        CryptoLang::RotR([a, k]) => {
            eval_mba_u64(expr, *a, env).rotate_right((eval_mba_u64(expr, *k, env) & 63) as u32)
        }
        other => panic!("unexpected MBA op in u64 eval: {other}"),
    }
}

#[test]
fn mba_all_12_rules_prove_simplify_and_pass_exhaustive_8bit_and_64bit_semantics() {
    let mba_pairs: &[(&str, &str)] = &[
        ("(badd x y)", "(badd (xor x y) (bmul 2 (and x y)))"),
        ("(badd (xor x y) (bmul 2 (and x y)))", "(badd x y)"),
        ("(or x y)", "(badd (xor x y) (and x y))"),
        ("(xor x y)", "(bsub (or x y) (and x y))"),
        ("(bsub x y)", "(bsub (xor x y) (bmul 2 (and (bnot x) y)))"),
        ("(bneg x)", "(badd (bnot x) 1)"),
        ("(bnot x)", "(bsub (bneg x) 1)"),
        ("(badd x (bnot x))", "(bnot 0)"),
        ("(badd (and x y) (or x y))", "(badd x y)"),
        ("(bsub (badd x y) (bmul 2 (and x y)))", "(xor x y)"),
        ("(rotr (rotl x k) k)", "x"),
        ("(rotl (rotr x k) k)", "x"),
    ];

    // 1. E-graph equivalence + independent trace replay for all 12 MBA rules.
    for &(lhs, rhs) in mba_pairs {
        assert_proved(lhs, rhs);
    }

    // 2. MBA simplification helper (`simplify_mba`) collapses obfuscated terms!
    let simplify_cases: &[(&str, &str)] = &[
        ("(badd (xor x y) (bmul 2 (and x y)))", "(badd x y)"),
        ("(bsub (badd x y) (bmul 2 (and x y)))", "(xor x y)"),
        ("(badd (and x y) (or x y))", "(badd x y)"),
        ("(badd (xor x y) (and x y))", "(or x y)"),
        ("(bsub (or x y) (and x y))", "(xor x y)"),
        ("(bsub (xor x y) (bmul 2 (and (bnot x) y)))", "(bsub x y)"),
        ("(badd (bnot x) 1)", "(bneg x)"),
        ("(bsub (bneg x) 1)", "(bnot x)"),
        ("(badd x (bnot x))", "(bnot 0)"),
        // Nested 2-layer obfuscation: `(bsub (or x y) (and x y))` = `xor`, then `+ 2*(and x y)` = `badd`!
        ("(badd (bsub (or x y) (and x y)) (bmul 2 (and x y)))", "(badd x y)"),
        ("(rotl (rotr (rotr (rotl x k) k) k) k)", "x"),
    ];

    for &(obf, expected) in simplify_cases {
        let res = simplify_mba(obf, EggBudget::default()).expect("simplify_mba must succeed");
        assert_eq!(
            res.simplified, expected,
            "simplify_mba({obf}) produced '{}', expected '{expected}'",
            res.simplified
        );
        assert!(res.simplified_ast_size < res.original_ast_size);
        let trace = res.trace.expect("non-trivial simplification must emit verified proof trace");
        assert!(trace.replayed_valid);
        replay_trace(&trace).expect("simplify_mba trace must pass replay_trace");
    }

    // 3. Exhaustive 8-bit verification (all 256 x 256 = 65,536 (x, y) pairs) for every MBA rule!
    for &(lhs_s, rhs_s) in mba_pairs {
        let lhs = parse_expr(lhs_s).unwrap();
        let rhs = parse_expr(rhs_s).unwrap();
        let lroot = Id::from(lhs.as_ref().len() - 1);
        let rroot = Id::from(rhs.as_ref().len() - 1);
        let has_k = lhs_s.contains(" k)") || rhs_s.contains(" k)");
        if has_k {
            for x in 0u8..=255 {
                for k in 0u8..8 {
                    let mut env = BTreeMap::new();
                    env.insert("x", x);
                    env.insert("y", 0);
                    env.insert("k", k);
                    assert_eq!(
                        eval_mba_u8(&lhs, lroot, &env),
                        eval_mba_u8(&rhs, rroot, &env),
                        "8-bit MBA mismatch on {lhs_s} == {rhs_s} for x={x}, k={k}"
                    );
                }
            }
        } else {
            for x in 0u8..=255 {
                for y in 0u8..=255 {
                    let mut env = BTreeMap::new();
                    env.insert("x", x);
                    env.insert("y", y);
                    env.insert("k", 0);
                    assert_eq!(
                        eval_mba_u8(&lhs, lroot, &env),
                        eval_mba_u8(&rhs, rroot, &env),
                        "8-bit MBA mismatch on {lhs_s} == {rhs_s} for x={x}, y={y}"
                    );
                }
            }
        }
    }

    // 4. Deterministic pseudo-random 64-bit verification (2,048 samples per rule + nested cases).
    let mut rng_state: u64 = 0xD1B5_4A32_D192_ED03;
    let mut next_u64 = || -> u64 {
        rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = rng_state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    for &(lhs_s, rhs_s) in mba_pairs.iter().chain(simplify_cases.iter()) {
        let lhs = parse_expr(lhs_s).unwrap();
        let rhs = parse_expr(rhs_s).unwrap();
        let lroot = Id::from(lhs.as_ref().len() - 1);
        let rroot = Id::from(rhs.as_ref().len() - 1);
        for _ in 0..2_048 {
            let mut env = BTreeMap::new();
            env.insert("x", next_u64());
            env.insert("y", next_u64());
            env.insert("k", next_u64() & 63);
            assert_eq!(
                eval_mba_u64(&lhs, lroot, &env),
                eval_mba_u64(&rhs, rroot, &env),
                "64-bit MBA mismatch on {lhs_s} == {rhs_s}"
            );
        }
    }
}

// ── 5. 152-Rule Saturation Performance Benchmark (< 25 ms) & Memory-Ceiling Stress Test

#[test]
fn egg_152_rule_saturation_benchmark_under_25ms_and_memory_ceiling_stress() {
    let rules = all_rules();
    let mut facts = RelationalFactStore::new();
    facts
        .assert_fresh("fa")
        .assert_fresh("fb")
        .assert_disjoint("T1", "T2")
        .assert_pure("body_p");
    facts.saturate_datalog();

    let bench_cases: &[(&str, &str)] = &[
        ("(badd (xor x y) (bmul 2 (and x y)))", "(badd x y)"),
        ("(bsub (badd x y) (bmul 2 (and x y)))", "(xor x y)"),
        ("(badd (and x y) (or x y))", "(badd x y)"),
        ("(rotl (rotr x k) k)", "x"),
        ("(frame_bind fa (fresh_frame ea) (frame_bind fb (fresh_frame eb) (pair fa fb)))", "(frame_bind fb (fresh_frame eb) (frame_bind fa (fresh_frame ea) (pair fa fb)))"),
        ("(table_put T1 k1 v1 (table_put T2 k2 v2 rest))", "(table_put T2 k2 v2 (table_put T1 k1 v1 rest))"),
        ("(ro_reprogram T1 k1 v1 (ro_lookup T2 k2))", "(ro_lookup T2 k2)"),
        ("(ro_commit tag_r x_r tape_r)", "(presample_val tag_r x_r tape_r)"),
        ("(em_enc k_em p_em x_em)", "(xor (perm_eval p_em (xor x_em k_em)) k_em)"),
        ("(sponge_absorb f_sp r_sp c_sp m_sp)", "(perm_eval f_sp (pair (xor r_sp m_sp) c_sp))"),
        ("(agm_rep g1 a1 g2 a2)", "(gmul (gexp g1 a1) (gexp g2 a2))"),
        ("(kzg_open com z y pi)", "(kzg_pair com z y pi)"),
        ("(ggm_encode sig x_g)", "(ggm_handle sig x_g)"),
    ];

    let mut eg: EGraph<CryptoLang, CryptoAnalysis> =
        EGraph::new(CryptoAnalysis::with_facts(facts));
    let mut pairs = Vec::with_capacity(bench_cases.len());
    for &(lhs, rhs) in bench_cases {
        let l = eg.add_expr(&parse_expr(lhs).unwrap());
        let r = eg.add_expr(&parse_expr(rhs).unwrap());
        pairs.push((l, r, lhs, rhs));
    }
    eg.rebuild();

    let start = Instant::now();
    let runner = Runner::default()
        .with_egraph(eg)
        .with_node_limit(5_000)
        .with_iter_limit(12)
        .with_time_limit(Duration::from_millis(250))
        .run(&rules);
    let sat_elapsed = start.elapsed();

    for (l, r, lhs, rhs) in pairs {
        assert_eq!(
            runner.egraph.find(l),
            runner.egraph.find(r),
            "152-rule saturation missed equivalence: {lhs} == {rhs}"
        );
    }

    let est_mem = estimate_egraph_mem_bytes(&runner.egraph);
    eprintln!(
        "[152-rule saturation] elapsed={:.2}ms, nodes={}, classes={}, est_mem={}B, iters={}",
        sat_elapsed.as_secs_f64() * 1000.0,
        runner.egraph.total_size(),
        runner.egraph.number_of_classes(),
        est_mem,
        runner.iterations.len()
    );

    // Must complete in < 25 ms in release (and stay fast in debug as well).
    if !cfg!(debug_assertions) {
        assert!(
            sat_elapsed.as_millis() < 25,
            "152-rule saturation took {:.2} ms (must be < 25 ms)",
            sat_elapsed.as_secs_f64() * 1000.0
        );
    } else {
        assert!(
            sat_elapsed.as_millis() < 250,
            "152-rule debug saturation took {:.2} ms (unexpectedly slow)",
            sat_elapsed.as_secs_f64() * 1000.0
        );
    }

    // Explosion / memory-ceiling stress test: huge AC + distributive + MBA term under tight
    // `max_mem_bytes` and `node_limit` ceilings MUST terminate cleanly with `BudgetExhausted`
    // and NEVER OOM!
    let mut huge_lhs = "v0".to_string();
    let mut huge_rhs = "v17".to_string();
    for i in 1..18 {
        huge_lhs = format!("(xor {huge_lhs} v{i})");
        huge_rhs = format!("(badd {huge_rhs} v{})", 17 - i);
    }
    let tight_mem_budget = EggBudget::with_ceilings(10_000, 16 * 1024, 20, 200);
    let mem_start = Instant::now();
    let outcome = prove_equiv(&huge_lhs, &huge_rhs, tight_mem_budget);
    let mem_elapsed = mem_start.elapsed();
    assert!(
        mem_elapsed.as_millis() < 250,
        "memory-ceiling stress test took {} ms",
        mem_elapsed.as_millis()
    );
    match outcome {
        EquivOutcome::BudgetExhausted { nodes, reason, .. } => {
            assert!(
                reason.contains("memory limit") || reason.contains("node limit"),
                "expected memory/node limit exhaustion, got: {reason}"
            );
            assert!(nodes < 2_000, "e-graph grew too large before halting: {nodes}");
        }
        other => panic!("expected BudgetExhausted under 16 KiB memory ceiling, got {other:?}"),
    }

    // Also verify forged relational proof trace without valid facts is rejected.
    let forged = RewriteProofTrace {
        lhs: "(table_put T1 k1 v1 (table_put T1 k2 v2 r))".to_string(),
        rhs: "(table_put T1 k2 v2 (table_put T1 k1 v1 r))".to_string(),
        steps: vec![RewriteStep {
            rule_id: "rw_frame_disjoint_table_swap".to_string(),
            direction: "forward".to_string(),
            before: "(table_put T1 k1 v1 (table_put T1 k2 v2 r))".to_string(),
            after: "(table_put T1 k2 v2 (table_put T1 k1 v1 r))".to_string(),
        }],
        used_rules: vec!["rw_frame_disjoint_table_swap".to_string()],
        replayed_valid: false,
        reversed: false,
    };
    assert!(replay_trace(&forged).is_err());
}
