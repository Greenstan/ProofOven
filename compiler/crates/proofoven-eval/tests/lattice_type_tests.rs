use proofoven_eval::{
    roast_file, roast_file_ast_only, EvalOptions, EvalReport, EvalSession, LatticeVal,
    ReductionState, Value,
};
use proofoven_syntax::parse;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn eval_parity(label: &str, src: &str, opts: EvalOptions) -> EvalReport {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, opts.clone())
        .unwrap_or_else(|e| panic!("[{label}] VM eval failed: {e}"));
    let ast_only = roast_file_ast_only(&ast, opts)
        .unwrap_or_else(|e| panic!("[{label}] AST eval failed: {e}"));
    assert_eq!(
        vm.last_value, ast_only.last_value,
        "[{label}] VM vs AST last_value mismatch"
    );
    assert_eq!(
        vm.prints, ast_only.prints,
        "[{label}] VM vs AST prints mismatch"
    );
    assert_eq!(
        vm.warnings, ast_only.warnings,
        "[{label}] VM vs AST warnings mismatch"
    );
    vm
}

fn eval_err_parity(label: &str, src: &str, expected_substr: &str) {
    let ast = parse_ok(src);
    let vm_err = roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected VM error containing '{expected_substr}'"));
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected AST error containing '{expected_substr}'"));
    assert!(
        vm_err.contains(expected_substr),
        "[{label}] VM error '{vm_err}' missing '{expected_substr}'"
    );
    assert!(
        ast_err.contains(expected_substr),
        "[{label}] AST error '{ast_err}' missing '{expected_substr}'"
    );
}

#[test]
fn test_imports_constructors_and_properties_parity() {
    let src = r#"

fn run_all() -> Tuple:
  // 1. Direct Lattice(rows) and Lattice(Matrix(rows))
  L1 = Lattice([[1, 2], [3, 5]])
  M = Matrix([[1, 2], [3, 5]])
  L2 = Lattice(M)
  assert(L1 == L2)
  assert(L1.rank == 2)
  assert(L1.dim == 2)
  assert(L1.modulus == None)
  assert(L1.basis == [[1, 2], [3, 5]])
  assert(L1.basis[0] == [1, 2])
  assert(L1.basis[1] == [3, 5])
  assert(len(L1.basis) == 2)
  assert(L1.basis.rows == 2)
  assert(L1.basis.cols == 2)

  // 2. Rectangular full-rank lattice (m = 2 < n = 3)
  Lrect = Lattice([[1, 0, 2], [0, 3, 1]])
  assert(Lrect.rank == 2)
  assert(Lrect.dim == 3)
  assert(Lrect.modulus == None)

  // 3. from_generating_set collapses rank-deficient generators to canonical HNF
  Lg1 = Lattice.from_generating_set([[6], [10]])
  Lg2 = Lattice.from_generating_set([[6], [10]])
  assert(Lg1 == Lg2)
  assert(Lg1.rank == 1)
  assert(Lg1.dim == 1)
  assert(Lg1.basis == [[2]])

  Lg3 = Lattice.from_generating_set([[1, 2], [2, 4], [0, 0]])
  assert(Lg3.rank == 1)
  assert(Lg3.dim == 2)
  assert(Lg3.basis == [[1, 2]])

  // 4. q_ary_perp and q_ary_image
  A = [[1, 2, 3], [4, 5, 6]]
  Lp = Lattice.q_ary_perp(A, 17)
  Lp2 = Lattice.q_ary_perp(Matrix(A), 17)
  assert(Lp == Lp2)
  assert(Lp.rank == 3)
  assert(Lp.dim == 3)
  assert(Lp.modulus == 17)
  assert([17, 0, 0] in Lp)
  assert([0, 17, 0] in Lp)
  assert([0, 0, 17] in Lp)
  // Every basis row x satisfies A * x == 0 (mod 17)
  for r in 0..3:
    row = Lp.basis[r]
    assert((1 * row[0] + 2 * row[1] + 3 * row[2]) % 17 == 0)
    assert((4 * row[0] + 5 * row[1] + 6 * row[2]) % 17 == 0)

  Li = Lattice.q_ary_image(A, 17)
  Li2 = Lattice.q_ary_image(A, 17)
  assert(Li == Li2)
  assert(Li.rank == 2)
  assert(Li.dim == 2)
  assert(Li.modulus == 17)
  assert([1, 4] in Li)
  assert([2, 5] in Li)
  assert([3, 6] in Li)
  assert([17, 0] in Li)

  // 5. NTRU lattice (2N x 2N)
  Lntru = Lattice.ntru([3, 5, 7, 11], 97)
  Lntru2 = Lattice.ntru([3, 5, 7, 11], 97)
  assert(Lntru == Lntru2)
  assert(Lntru.rank == 8)
  assert(Lntru.dim == 8)
  assert(Lntru.modulus == 97)

  // 6. Knapsack (CJLOSS) lattice
  Lknap = Lattice.knapsack([3, 7, 11, 23, 47], 3 + 11 + 47)
  Lknap2 = Lattice.knapsack([3, 7, 11, 23, 47], 61)
  assert(Lknap == Lknap2)
  assert(Lknap.rank == 6)
  assert(Lknap.dim == 6)
  assert(Lknap.modulus == None)

  // 7. Kannan embedding (from Lattice and from raw rows, default and explicit weight)
  Lk1 = Lattice.kannan(L1, [4, 7])
  Lk2 = Lattice.kannan([[1, 2], [3, 5]], [4, 7], 1)
  Lk3 = Lattice.kannan(L1, [4, 7], 5)
  assert(Lk1 == Lk2)
  assert(Lk1.rank == 3)
  assert(Lk1.dim == 3)
  assert(Lk3.basis[2] == [4, 7, 5])

  // 8. HNP lattice (3-tuples and 2-tuples with default leaked_bits=1)
  Lhnp3 = Lattice.hnp(101, [(13, 27, 2), (41, 55, 2), (73, 19, 2)])
  Lhnp2 = Lattice.hnp(101, [(13, 27), (41, 55)])
  assert(Lhnp3.rank == 5)
  assert(Lhnp3.dim == 5)
  assert(Lhnp3.modulus == 101)
  assert(Lhnp2.rank == 4)
  assert(Lhnp2.dim == 4)
  assert(Lhnp2.modulus == 101)

  return (L1, Lg1, Lp, Li, Lntru, Lknap, Lk1, Lhnp3)

run_all()
"#;
    let rep = eval_parity("imports_constructors_and_properties", src, EvalOptions::default());
    let Value::Tuple(items) = rep.last_value else {
        panic!("expected Tuple");
    };
    assert_eq!(items.len(), 8);
    assert!(matches!(items[0], Value::Lattice(_)));
    assert!(matches!(
        &items[1],
        Value::Lattice(l) if l.reduced == ReductionState::Hnf && l.rank == 1 && l.dim == 1
    ));
    assert!(matches!(
        &items[2],
        Value::Lattice(l) if l.reduced == ReductionState::Hnf && l.modulus.is_some()
    ));

    // Confirm run_all compiled to VM bytecode (not silently AST-fallback!)
    let ast = parse_ok(src);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();
    let id = *sess.vm_fn_ids.get("run_all").unwrap();
    assert!(
        sess.vm_chunks[id].is_some(),
        "run_all should compile to VM bytecode"
    );
}

#[test]
fn test_equality_membership_and_set_dedup_parity() {
    let src = r#"
fn check_eq_and_in() -> Bool:
  // Unimodularly equivalent bases: [[1, 0], [0, 1]] and [[1, 1], [2, 3]] (det = 1)
  A = Lattice([[1, 0], [0, 1]])
  B = Lattice([[1, 1], [2, 3]])
  C = Lattice([[2, 0], [0, 1]])
  D = Lattice([[1, 0, 0], [0, 1, 0]])

  assert(A == B)
  assert(!(A != B))
  assert(A != C)
  assert(A != D)
  assert(B == B.hnf())
  assert(B == B.lll())
  assert(B == B.bkz(2, 2))

  // Set dedup respects basis-independent equality
  S = {A, B, C}
  assert(len(S) == 2)

  // Exact membership `v in L`
  L = Lattice([[2, 1], [0, 3]])
  assert([0, 0] in L)
  assert([2, 1] in L)
  assert([4, 5] in L)       // 2*[2,1] + 1*[0,3]
  assert([-2, 2] in L)      // -1*[2,1] + 1*[0,3]
  assert((4, 5) in L)       // Tuple vector also works
  assert(!([1, 0] in L))
  assert(!([2, 2] in L))
  assert(!([2, 1, 0] in L)) // wrong length -> false
  assert(!([2] in L))       // wrong length -> false

  // Rectangular membership (m=2 < n=3)
  R = Lattice([[1, 2, 0], [0, 1, 3]])
  assert([2, 5, 3] in R)    // 2*[1,2,0] + 1*[0,1,3]
  assert(!([2, 5, 4] in R))
  assert(!([2, 5] in R))

  return true

check_eq_and_in()
"#;
    let rep = eval_parity("equality_membership_and_set_dedup", src, EvalOptions::default());
    assert_eq!(rep.last_value, Value::Bool(true));

    let ast = parse_ok(src);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();
    let id = *sess.vm_fn_ids.get("check_eq_and_in").unwrap();
    assert!(
        sess.vm_chunks[id].is_some(),
        "check_eq_and_in should compile to VM bytecode"
    );
}

#[test]
fn test_all_17_methods_positional_vm_and_ast_parity() {
    let src = r#"
fn exercise_methods() -> Tuple:
  // Skewed 3D basis with known determinant = 1 * 2 * 3 = 6 (after unimodular mixing)
  L = Lattice([[1, 10, 100], [0, 2, 21], [0, 0, 3]])

  // 1. is_lll_reduced (before and after LLL)
  was_red = L.is_lll_reduced()
  assert(!was_red)

  // 2. lll
  L_lll = L.lll()
  L_lll75 = L.lll(0.75)
  assert(L_lll == L)
  assert(L_lll75 == L)
  assert(L_lll.is_lll_reduced())
  assert(L_lll.is_lll_reduced(0.99))
  assert(L_lll75.is_lll_reduced(0.75))

  // 3. lll_with_transform
  (L_lll_t, U_lll) = L.lll_with_transform(0.99)
  assert(L_lll_t == L)
  assert(U_lll * L.basis == L_lll_t.basis)
  assert(abs(det(U_lll)) == 1)

  // 4. bkz
  L_bkz = L.bkz(3, 4, 10000)
  assert(L_bkz == L)
  assert(L_bkz.is_lll_reduced())

  // 5. bkz_with_transform
  (L_bkz_t, U_bkz) = L.bkz_with_transform(3, 4, 10000)
  assert(L_bkz_t == L)
  assert(U_bkz * L.basis == L_bkz_t.basis)
  assert(abs(det(U_bkz)) == 1)

  // 6. hnf
  L_hnf = L.hnf()
  assert(L_hnf == L)
  assert(L_hnf.basis[0][0] > 0)
  assert(L_hnf.basis[1][0] == 0)
  assert(L_hnf.basis[2][0] == 0)
  assert(L_hnf.basis[2][1] == 0)

  // 7. cvp (Babai nearest plane)
  target = [3, 5, 7]
  v_babai = L_lll.cvp(target)
  assert(v_babai in L)

  // 8. cvp_exact (exact CVP)
  v_exact = L.cvp_exact(target)
  assert(v_exact in L)
  d_babai = (v_babai[0] - target[0])^2 + (v_babai[1] - target[1])^2 + (v_babai[2] - target[2])^2
  d_exact = (v_exact[0] - target[0])^2 + (v_exact[1] - target[1])^2 + (v_exact[2] - target[2])^2
  assert(d_exact <= d_babai)
  // Exact CVP on an exact lattice point returns that exact point
  assert(L.cvp_exact([1, 10, 100]) == [1, 10, 100])

  // 9. svp (exact shortest nonzero vector)
  v_svp = L.svp()
  assert(v_svp in L)
  svp_nsq = v_svp[0]^2 + v_svp[1]^2 + v_svp[2]^2
  assert(svp_nsq > 0)
  // On Z^3-like lattice [[2, 0], [0, 3]] shortest vector has norm^2 = 4
  L2d = Lattice([[2, 0], [6, 3]])
  sv2 = L2d.svp()
  assert(sv2 in L2d)
  assert(sv2[0]^2 + sv2[1]^2 == 4)

  // 10. sample_gaussian (deterministic under --seed)
  g1 = L_lll.sample_gaussian([0, 0, 0], 4.0)
  assert(g1 in L)

  // 11. det_sq
  assert(L.det_sq() == 36)
  assert(L_lll.det_sq() == 36)

  // 12. covolume
  cov = L.covolume()
  assert(cov > 5.999 && cov < 6.001)

  // 13. gso
  (mu, b_star, norm_sq) = L_lll.gso()
  assert(mu.rows == 3 && mu.cols == 3)
  assert(b_star.rows == 3 && b_star.cols == 3)
  assert(len(norm_sq) == 3)
  assert(mu[0][0] == 1.0 && mu[1][1] == 1.0 && mu[2][2] == 1.0)
  prod_nsq = norm_sq[0] * norm_sq[1] * norm_sq[2]
  assert(prod_nsq > 35.99 && prod_nsq < 36.01)

  // 14. dual
  (L_dual, scale) = L_lll.dual()
  assert(scale > 0)
  prod_dual = L_dual.basis * L_lll.basis.T
  assert(prod_dual == [[scale, 0, 0], [0, scale, 0], [0, 0, scale]])

  // 15. gh (Gaussian heuristic)
  gh_val = L_lll.gh()
  assert(gh_val > 0.0)

  // 16. rhf (root Hermite factor)
  L_id = Lattice([[5, 0, 0], [0, 5, 0], [0, 0, 5]])
  rhf_id = L_id.rhf()
  assert(rhf_id > 0.9999 && rhf_id < 1.0001)
  rhf_red = L_lll.rhf()
  assert(rhf_red > 0.0)

  // 17. orthogonality_defect
  od_id = L_id.orthogonality_defect()
  assert(od_id > 0.9999 && od_id < 1.0001)
  od_skew = L.orthogonality_defect()
  od_red = L_lll.orthogonality_defect()
  assert(od_skew > od_red)
  assert(od_red >= 0.9999)

  return (L_lll, U_lll, L_bkz, U_bkz, L_hnf, v_babai, v_exact, v_svp, g1, cov, gh_val, rhf_red, od_red, L_dual, scale)

exercise_methods()
"#;
    let rep = eval_parity("all_17_methods_positional", src, EvalOptions::default());
    assert!(matches!(rep.last_value, Value::Tuple(ref xs) if xs.len() == 15));

    // Verify exercise_methods ran as compiled VM bytecode!
    let ast = parse_ok(src);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();
    let id = *sess.vm_fn_ids.get("exercise_methods").unwrap();
    assert!(
        sess.vm_chunks[id].is_some(),
        "exercise_methods should compile to VM bytecode"
    );
}

#[test]
fn test_named_arguments_and_global_lattice_methods_parity() {
    let src = r#"
G = Lattice([[1, 13, 170], [0, 3, 41], [0, 0, 5]])

fn call_global_lattice() -> Lattice:
  return G.lll(0.99)

L_named_lll = G.lll(delta = 0.99)
(L_named_lllt, U_named_lll) = G.lll_with_transform(delta = 0.99)
L_named_bkz = G.bkz(block_size = 3, max_tours = 4, max_nodes = 5000)
(L_named_bkzt, U_named_bkz) = G.bkz_with_transform(block_size = 3, max_tours = 4)
v_cvp = L_named_lll.cvp(target = [4, 7, 9])
v_cvp_ex = G.cvp_exact(target = [4, 7, 9], max_nodes = 5000)
v_svp = G.svp(max_nodes = 5000)
v_gauss = L_named_lll.sample_gaussian(center = [0, 0, 0], sigma = 5.0)
ok_red = L_named_lll.is_lll_reduced(delta = 0.99)
Lk = Lattice.kannan(basis = G, target = [1, 2, 3], weight = 2)
Lg_fn = call_global_lattice()

assert(L_named_lll == Lg_fn)
assert(U_named_lll * G.basis == L_named_lllt.basis)
assert(U_named_bkz * G.basis == L_named_bkzt.basis)
assert(L_named_bkz == G)
assert(v_cvp in G)
assert(v_cvp_ex in G)
assert(v_svp in G)
assert(v_gauss in G)
assert(ok_red)
assert(Lk.basis[3] == [1, 2, 3, 2])
(L_named_lll, v_cvp_ex, v_svp, v_gauss)
"#;
    eval_parity("named_args_and_global_lattice", src, EvalOptions::default());
}

#[test]
fn test_sample_gaussian_seed_determinism_and_parity() {
    let src = r#"
fn draw_samples() -> List:
  L = Lattice([[2, 1, 0], [0, 3, 1], [0, 0, 5]]).lll()
  out = []
  for i in 0..8:
    v = L.sample_gaussian([1, -2, 3], 6.0)
    assert(v in L)
    out = push(out, v)
  return out

draw_samples()
"#;
    let opts_a = EvalOptions {
        seed: 0x1234_5678_9ABC_DEF0,
        ..EvalOptions::default()
    };
    let opts_b = EvalOptions {
        seed: 0xFEDC_BA98_7654_3210,
        ..EvalOptions::default()
    };

    let rep_a1 = eval_parity("gauss_seed_a1", src, opts_a.clone());
    let rep_a2 = eval_parity("gauss_seed_a2", src, opts_a);
    let rep_b = eval_parity("gauss_seed_b", src, opts_b);

    assert_eq!(
        rep_a1.last_value, rep_a2.last_value,
        "identical --seed must produce identical Gaussian samples"
    );
    assert_ne!(
        rep_a1.last_value, rep_b.last_value,
        "different --seed should produce different Gaussian samples"
    );
}

#[test]
fn test_error_codes_rank_deficient_and_dim_mismatch() {
    // E_LATTICE_RANK_DEFICIENT
    eval_err_parity("empty_basis", "Lattice([])", "E_LATTICE_RANK_DEFICIENT");
    eval_err_parity("empty_row", "Lattice([[]])", "E_LATTICE_RANK_DEFICIENT");
    eval_err_parity(
        "jagged_basis",
        "Lattice([[1, 2], [3]])",
        "E_LATTICE_RANK_DEFICIENT",
    );
    eval_err_parity(
        "dependent_rows",
        "Lattice([[1, 2], [2, 4]])",
        "E_LATTICE_RANK_DEFICIENT",
    );
    eval_err_parity(
        "zero_row",
        "Lattice([[0, 0]])",
        "E_LATTICE_RANK_DEFICIENT",
    );
    eval_err_parity(
        "from_generating_set_all_zero",
        "Lattice.from_generating_set([[0, 0], [0, 0]])",
        "E_LATTICE_RANK_DEFICIENT",
    );

    // E_LATTICE_DIM_MISMATCH
    eval_err_parity(
        "cvp_dim_mismatch",
        "Lattice([[1, 0], [0, 1]]).cvp([1, 2, 3])",
        "E_LATTICE_DIM_MISMATCH",
    );
    eval_err_parity(
        "cvp_exact_dim_mismatch",
        "Lattice([[1, 0], [0, 1]]).cvp_exact([1])",
        "E_LATTICE_DIM_MISMATCH",
    );
    eval_err_parity(
        "sample_gaussian_dim_mismatch",
        "Lattice([[1, 0], [0, 1]]).sample_gaussian([1, 2, 3], 2.0)",
        "E_LATTICE_DIM_MISMATCH",
    );
    eval_err_parity(
        "kannan_dim_mismatch",
        "Lattice.kannan(Lattice([[1, 0], [0, 1]]), [1, 2, 3])",
        "E_LATTICE_DIM_MISMATCH",
    );

    // Invalid sigma
    eval_err_parity(
        "sample_gaussian_zero_sigma",
        "Lattice([[1, 0], [0, 1]]).sample_gaussian([0, 0], 0.0)",
        "sigma",
    );
    eval_err_parity(
        "sample_gaussian_neg_sigma",
        "Lattice([[1, 0], [0, 1]]).sample_gaussian([0, 0], -1.5)",
        "sigma",
    );
}

#[test]
fn test_budget_hit_warnings_parity() {
    // 1. LLL swap budget hit
    let lll_src = r#"
L = Lattice([[1, 0, 0, 1000003], [0, 1, 0, 2000003], [0, 0, 1, 3000007], [0, 0, 0, 4000037]])
L.lll(delta = 0.99, max_swaps = 1)
"#;
    let rep_lll = eval_parity("lll_budget_hit", lll_src, EvalOptions::default());
    assert!(
        rep_lll
            .warnings
            .iter()
            .any(|w| w.contains("W_LATTICE_BUDGET_HIT")),
        "expected W_LATTICE_BUDGET_HIT in LLL warnings: {:?}",
        rep_lll.warnings
    );

    // 2. SVP node budget hit
    let svp_src = r#"
fn run_svp_budget() -> List:
  L = Lattice([[1, 0, 0, 0, 10007], [0, 1, 0, 0, 20011], [0, 0, 1, 0, 30013], [0, 0, 0, 1, 40009], [0, 0, 0, 0, 50021]])
  return L.svp(1)
run_svp_budget()
"#;
    let rep_svp = eval_parity("svp_budget_hit", svp_src, EvalOptions::default());
    assert!(
        rep_svp
            .warnings
            .iter()
            .any(|w| w.contains("W_LATTICE_BUDGET_HIT")),
        "expected W_LATTICE_BUDGET_HIT in SVP warnings: {:?}",
        rep_svp.warnings
    );

    // 3. CVP exact node budget hit
    let cvp_src = r#"
fn run_cvp_budget() -> List:
  L = Lattice([[3, 1, 0, 0], [0, 3, 1, 0], [0, 0, 3, 1], [1, 0, 0, 3]])
  return L.cvp_exact([1, 2, 1, 2], 1)
run_cvp_budget()
"#;
    let rep_cvp = eval_parity("cvp_budget_hit", cvp_src, EvalOptions::default());
    assert!(
        rep_cvp
            .warnings
            .iter()
            .any(|w| w.contains("W_LATTICE_BUDGET_HIT")),
        "expected W_LATTICE_BUDGET_HIT in CVP warnings: {:?}",
        rep_cvp.warnings
    );

    // 4. BKZ node budget hit
    let bkz_src = r#"
fn run_bkz_budget() -> Lattice:
  L = Lattice([[1, 0, 0, 0, 10007], [0, 1, 0, 0, 20011], [0, 0, 1, 0, 30013], [0, 0, 0, 1, 40009], [0, 0, 0, 0, 50021]])
  return L.bkz(5, 2, 1)
run_bkz_budget()
"#;
    let rep_bkz = eval_parity("bkz_budget_hit", bkz_src, EvalOptions::default());
    assert!(
        rep_bkz
            .warnings
            .iter()
            .any(|w| w.contains("W_LATTICE_BUDGET_HIT")),
        "expected W_LATTICE_BUDGET_HIT in BKZ warnings: {:?}",
        rep_bkz.warnings
    );
}

#[test]
fn test_lattice_display_and_vmval_size() {
    assert!(
        std::mem::size_of::<proofoven_eval::vm::VmVal>() <= 16,
        "VmVal size {} > 16",
        std::mem::size_of::<proofoven_eval::vm::VmVal>()
    );
    let lv = LatticeVal::from_rows(
        vec![
            vec![num_bigint::BigInt::from(1), num_bigint::BigInt::from(0)],
            vec![num_bigint::BigInt::from(0), num_bigint::BigInt::from(1)],
        ],
        Some(num_bigint::BigInt::from(17)),
        ReductionState::Hnf,
    );
    let v = Value::Lattice(Box::new(lv));
    assert_eq!(v.type_name(), "Lattice");
    let s = v.to_display_string();
    assert!(s.contains("Lattice(rank=2, dim=2"), "display: {s}");
    assert!(s.contains("q=17"), "display: {s}");
    assert!(s.contains("HNF"), "display: {s}");
}

#[test]
fn test_rt_l1_reject_bool_and_conflicting_basis_args() {
    eval_err_parity(
        "matrix_bool_rejected",
        "Lattice([[true, false], [false, true]])",
        "Bool",
    );
    eval_err_parity(
        "vec_bool_rejected",
        "Lattice([[1, 0], [0, 1]]).cvp([true, false])",
        "Bool",
    );
    eval_err_parity(
        "pos_and_rows_conflict",
        "Lattice([[1, 0], [0, 1]], rows = [[1, 0], [0, 1]])",
        "both positionally and by name",
    );
    eval_err_parity(
        "pos_and_basis_conflict",
        "Lattice([[1, 0], [0, 1]], basis = [[1, 0], [0, 1]])",
        "both positionally and by name",
    );
    eval_err_parity(
        "rows_and_basis_conflict",
        "Lattice(rows = [[1, 0], [0, 1]], basis = [[1, 0], [0, 1]])",
        "cannot pass both 'rows' and 'basis'",
    );
    let dup_err = proofoven_syntax::parse("Lattice(rows = [[1, 0], [0, 1]], rows = [[2, 0], [0, 1]])")
        .expect_err("duplicate named argument rows must fail parse");
    assert!(
        dup_err
            .iter()
            .any(|e| e.message.contains("duplicate named argument")),
        "expected duplicate named argument parse error, got: {dup_err:?}"
    );
    eval_parity(
        "named_rows_ok",
        "Lattice(rows = [[1, 0], [0, 1]]).rank",
        EvalOptions::default(),
    );
    eval_parity(
        "named_basis_ok",
        "Lattice(basis = [[1, 0], [0, 1]]).dim",
        EvalOptions::default(),
    );
}
