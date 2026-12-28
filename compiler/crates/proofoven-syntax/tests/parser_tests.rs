use std::time::Instant;

use proofoven_syntax::*;

fn must_parse(src: &str) -> SourceFile {
    match parse(src) {
        Ok(sf) => sf,
        Err(errs) => panic!(
            "expected source to parse cleanly, got {} error(s):\n{:#?}\n--- source ---\n{}",
            errs.len(),
            errs,
            src
        ),
    }
}

fn must_parse_expr(src: &str) -> Spanned<Expr> {
    match parse_expr(src) {
        Ok(e) => e,
        Err(errs) => panic!(
            "expected expr `{}` to parse cleanly, got:\n{:#?}",
            src, errs
        ),
    }
}

#[test]
fn test_lexer_literals_comments_and_unicode() {
    let src = r#"
// line comment
/* outer /* nested */ comment */
a = 10_000
b = 0x63
c = 0b10110
d = 0x1b:8
e = 0b10110:5
f = 0.25
s = "hello\n\"world\"\x41\u{03bb}"
g = a ⊕ b
h ←$ uniform(Z_q)
k = (x) => x
fn id_u(x: Int) → Int: return x
ok = a ≤ b ∧ b ≥ 0 ∧ a ≠ c ∧ x ∈ S
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 12);

    // Check explicit bitwidth suffix 0x1b:8 and 0b10110:5
    match &sf.items[3].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => match &value.node {
            Expr::Bits { raw, width } => {
                assert_eq!(raw, "0x1b");
                assert_eq!(*width, Some(8));
            }
            other => panic!("expected Bits, got {other:?}"),
        },
        other => panic!("expected Assign, got {other:?}"),
    }
    match &sf.items[4].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => match &value.node {
            Expr::Bits { raw, width } => {
                assert_eq!(raw, "0b10110");
                assert_eq!(*width, Some(5));
            }
            other => panic!("expected Bits, got {other:?}"),
        },
        other => panic!("expected Assign, got {other:?}"),
    }
    // Check float 0.25
    match &sf.items[5].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => assert_eq!(value.node, Expr::Float(0.25)),
        other => panic!("expected Assign, got {other:?}"),
    }
    // Check escaped string
    match &sf.items[6].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => {
            assert_eq!(value.node, Expr::Str("hello\n\"world\"Aλ".to_string()));
        }
        other => panic!("expected Assign, got {other:?}"),
    }
    // Check Unicode xor and sample arrow
    match &sf.items[7].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => {
            assert!(matches!(value.node, Expr::Binary { op: BinOp::Xor, .. }));
        }
        other => panic!("expected Xor assign, got {other:?}"),
    }
    assert!(matches!(sf.items[8].node, TopDecl::Stmt(Stmt::Sample { .. })));
}

#[test]
fn test_precedence_and_associativity() {
    // a * g^x => a * (g^x)
    let e = must_parse_expr("a * g^x");
    match e.node {
        Expr::Binary {
            op: BinOp::Mul,
            rhs,
            ..
        } => {
            assert!(matches!(
                rhs.node,
                Expr::Binary {
                    op: BinOp::Pow,
                    ..
                }
            ));
        }
        other => panic!("expected Mul(_, Pow), got {other:?}"),
    }

    // 2^3^4 => 2^(3^4) (right-assoc)
    let e = must_parse_expr("2^3^4");
    match e.node {
        Expr::Binary {
            op: BinOp::Pow,
            rhs,
            ..
        } => {
            assert!(matches!(
                rhs.node,
                Expr::Binary {
                    op: BinOp::Pow,
                    ..
                }
            ));
        }
        other => panic!("expected right-assoc Pow, got {other:?}"),
    }

    // 2^-128 => Pow(2, Neg(128))
    let e = must_parse_expr("2^-128");
    match e.node {
        Expr::Binary {
            op: BinOp::Pow,
            rhs,
            ..
        } => {
            assert!(matches!(
                rhs.node,
                Expr::Unary {
                    op: UnaryOp::Neg,
                    ..
                }
            ));
        }
        other => panic!("expected Pow(2, Neg(128)), got {other:?}"),
    }

    // a || b xor c & d | e == f and g or h ==> i
    let e = must_parse_expr("a || b xor c & d | e == f and g or h ==> i");
    assert!(matches!(
        e.node,
        Expr::Binary {
            op: BinOp::Implies,
            ..
        }
    ));

    // Bitwise shifts, rotates, clmul, inter, union, tensor, after, indist
    let _ = must_parse_expr("((x <<< 3) >>> 1) << 2 >> 1");
    let _ = must_parse_expr("a clmul b");
    let _ = must_parse_expr("A inter B union C");
    let _ = must_parse_expr("P tensor Q after R");
    let _ = must_parse_expr("Real ~= Ideal");
    let _ = must_parse_expr("x ^^ y");
    let _ = must_parse_expr("x in 0..=delta");
    let _ = must_parse_expr("|X_r inter gamma|");
    let _ = must_parse_expr("|a| | |b|");
    let _ = must_parse_expr("Pr[bad_event] <= 2^-128");
}

#[test]
fn test_curried_arrow_functions_and_blocks() {
    let e1 = must_parse_expr("(k) => (m) => Caesar.enc(m, k)");
    match e1.node {
        Expr::Lambda { params, body } => {
            assert_eq!(params.len(), 1);
            assert_eq!(params[0].name, "k");
            match body {
                LambdaBody::Expr(inner) => {
                    assert!(matches!(inner.node, Expr::Lambda { .. }));
                }
                other => panic!("expected curried expr body, got {other:?}"),
            }
        }
        other => panic!("expected Lambda, got {other:?}"),
    }

    let e2 = must_parse_expr("() => 42");
    assert!(matches!(e2.node, Expr::Lambda { params, .. } if params.is_empty()));

    let e3 = must_parse_expr("(k, m) => { y = m xor k; return y }");
    match e3.node {
        Expr::Lambda { params, body } => {
            assert_eq!(params.len(), 2);
            assert!(matches!(body, LambdaBody::Block(stmts) if stmts.len() == 2));
        }
        other => panic!("expected block lambda, got {other:?}"),
    }

    let src = r#"
f = (x) =>:
  y = x + 1
  return y
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 1);
}

#[test]
fn test_comprehensions_maps_sets_slices_and_using() {
    let e = must_parse_expr("[[ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4]");
    match e.node {
        Expr::ListComp { elem, .. } => {
            assert!(matches!(elem.node, Expr::ListComp { .. }));
        }
        other => panic!("expected nested ListComp, got {other:?}"),
    }

    let _ = must_parse_expr("[x * 2 | x in xs, x > 0]");
    let _ = must_parse_expr("{ SHA256(r || i) | i in 0..(r * 8) }");
    let _ = must_parse_expr("{ 1: 2, 0x03: 0x04 }");
    let _ = must_parse_expr("{ 1, 2, 3 }");
    let _ = must_parse_expr("{}");
    let _ = must_parse_expr("a[1..4]");
    let _ = must_parse_expr("a[..4]");
    let _ = must_parse_expr("a[1..]");
    let _ = must_parse_expr("[|s| | s in sets]");
    let _ = must_parse_expr("AES128.encrypt(pt, <-$ uniform(Bits(128)))");

    // `using` primitive swap + dotted named call args
    let call = must_parse_expr("PSI_CA(using H = SHA256)(S.InitSet = {1, 2}, L.RoundUpdate = [{2}])");
    match call.node {
        Expr::Call { using, args, .. } => {
            assert_eq!(using.len(), 1);
            assert_eq!(using[0].0, "H");
            assert_eq!(args.len(), 2);
            assert_eq!(args[0].name.as_deref(), Some("S.InitSet"));
            assert_eq!(args[1].name.as_deref(), Some("L.RoundUpdate"));
        }
        other => panic!("expected Call with using & dotted args, got {other:?}"),
    }
}

#[test]
fn test_caesar_vigenere_feistel_aes_and_crt_script() {
    let src = r#"
// Caesar & Vigenère
fn caesar_enc(msg, k):
  return [(ch + k) % 26 | ch in msg]

fn vigenere_enc(msg, key):
  return [(msg[i] + key[i % |key|]) % 26 | i in 0..|msg|]

// Feistel network with arrow closure F
fn feistel(l, r, rounds, F):
  for i in 0..rounds:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

round_fn = (x, i) => ((x <<< 3) + i) xor 0x9e

// AES-128 S-box and shift_rows 2D comprehension
sbox AES_SBox(x: Byte) -> Byte [constant_time, ddt, lat] = [0x63, 0x7c, 0x77, 0x7b]

fn shift_rows(s):
  return [[ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4]

// Standalone CRT / P256 script statements
x = crt([2, 3, 2], [3, 5, 7]); print(x)
p = P256.base()
q = 7 * p
print("done", q)
"#;
    let sf = must_parse(src);
    assert!(sf.items.len() >= 10);
}

#[test]
fn test_schnorr_manual_3_round_protocol() {
    let src = r#"
protocol SchnorrID(G: PrimeOrderGroup(lambda)):
  round 1:
    P: r <-$ Z_q; A = g^r
    P -> V: A
  round 2:
    V: c <-$ Z_q
    V -> P: c
  round 3:
    P: z = r + c * sk
    P -> V: z
    V: verify g^z == A * pk^c else abort("bad_response")
       output true
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 1);
    match &sf.items[0].node {
        TopDecl::Protocol { name, body, .. } => {
            assert_eq!(name, "SchnorrID");
            assert_eq!(body.len(), 3);
            match &body[2].node {
                ProtoStmt::ManualRound { round_num: 3, body } => {
                    assert_eq!(body.len(), 3);
                    match &body[2].node {
                        ProtoStmt::PartyBlock { party, body } => {
                            assert_eq!(party, "V");
                            assert_eq!(body.len(), 2);
                            assert!(matches!(body[0].node, Stmt::Verify { .. }));
                            assert!(matches!(body[1].node, Stmt::Output(_)));
                        }
                        other => panic!("expected PartyBlock V, got {other:?}"),
                    }
                }
                other => panic!("expected ManualRound 3, got {other:?}"),
            }
        }
        other => panic!("expected Protocol, got {other:?}"),
    }
}

#[test]
fn test_full_psi_ca_from_spec() {
    let src = r#"
level L3
import std.pk.ElGamal, std.zk.SigmaBullets, std.oracle.ROM
import std.assump.{DDH, DLOG}

module PSI_CA_Suite(secparam lambda = 128, delta, m_max):
  algebra G : PrimeOrderGroup(lambda)
  type Elem = Bits(256)

  functionality F_PSI_CA:
    parties: S, L
    state:   gamma = empty_set, round_idx = 0
    leakage: round_sizes: (Nat, Nat)

    on input(S, InitSet(Y)):
      gamma = Y
      leak(round_sizes = (|Y|, 0))

    on input(L, RoundUpdate(X_r)) when round_idx < delta:
      round_idx = round_idx + 1
      card_r = |X_r inter gamma|
      leak(round_sizes = (|gamma|, |X_r|))
      deliver(L, RoundCard(round_idx, card_r))

  @latex(fig = "fig:psi-ca", style = "cryptocode")
  protocol PSI_CA(ZKP: SigmaBullets)
    realizes F_PSI_CA
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT)
    oracles  H: ROM("psi_ca/w")
  :
    enc = ElGamal.ThresholdExp(G, 2-of-2)
    state: last_round = 0, acc = enc.zero()

    round r in 1..=delta:
      L: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
         pi_L       <-$ ZKP.prove("psi_ca/l", (r, C_r), wit)
      L -> S: (r, C_r, pi_L)

      S: verify r == last_round + 1                      else abort("replay")
         verify ZKP.verify("psi_ca/l", (r, C_r), pi_L)   else abort("bad_zkp_l")
         w = H(r, C_r)
         acc = enc.hom_add(acc, enc.rerand_mul(pk, C_r, w))
         last_round = r
         (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, acc)
      S -> L: (r, d_r, pi_S)

      L: verify ZKP.verify("psi_ca/s", (r, d_r), pi_S)   else abort("bad_zkp_s")
         output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, m_max))

  scenario "psi_ca_replay_check" for PSI_CA(ZKP = SigmaBullets.Default) [seed = 0xC0FFEE]:
    inputs:
      S.InitSet             = { 0x01, 0x02, 0x03 }
      L.RoundUpdate[1]     <-$ uniform(Set(Elem, 8))
      L.RoundUpdate[2..=4] <-$ uniform(Set(Elem, 8))
                               where |L.RoundUpdate inter S.InitSet| == 2
      L.coins("zkp_nonce", round = 2) = 0x0000_0001
    parties: L malicious(replay_r2), S semi-honest
    attack replay_r2:
      on msg(from = L, round = 2) as cap:
        forward cap
        inject cap into (to = S, round = 3)
    step round 1
    for r in 2..=4: step round r
    expect: no_nonce_reuse, abort_on_replay(S, round = 3)

  lemma ro_collision_bound(q_H)
    bound: Pr[RO_Collision(H, q_H + delta)] <= (q_H + delta)^2 / 2^(lambda + 1)
  proof:
    by stat_tvd (birthday_bound)

  lemma single_round_ddh_rerand
    assuming DDH(G)
    claim:   Real_Rerand(enc) ~= Ideal_DummyCt(enc)
    bound:   Adv(DDH(G))
  proof:
    Real_Rerand
      ~> H_blind       by egg (group_exp_comm, bijective_reparam)
      ~> Ideal_DummyCt by reduce DDH(G) using Red_ElGamalRerand

  theorem psi_ca_malicious_security
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT) in ROM(H)
    claim:   PSI_CA realizes F_PSI_CA
    bound:   delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda
  proof:
    case honest(S, L):
      by egg (elgamal_hom_correct, zkp_complete)

    case corrupt(L) using Sim_L:
      game H1 = Real(PSI_CA) with:
        replace H by LazyRO(H)
      game H2 = H1 with:
        on recv(l2s, (r, C_r, pi_L)):
          X_hat = ZKP.extract(pi_L)
          if not valid_witness(C_r, X_hat): bad_extract = true
      game H3 = H2 with:
        on query H(r, C_r):
          if (r, C_r) in ro_tab: bad_coll = true

      Real(PSI_CA)
        ~> H1            by egg (rw_ro_lazy_eager)
        ~> H2            by reduce ZKP.KnowledgeSoundness using Extract_L  | loss: Adv(DLOG(G))
        ~> H3            by bad_event(bad_coll) using ro_collision_bound   | loss: (q_H + delta)^2 / 2^(lambda + 1)
        ~> Ideal(Sim_L)  by hybrid r in 1..=delta using single_round_ddh_rerand | loss: delta * Adv(DDH(G))

    case corrupt(S) using Sim_S:
      game G1 = Real(PSI_CA) with:
        replace L.prove by ZKP.sim_prove
      game G2 = G1 with:
        replace L.encrypt_batch(X_r) by [ enc.encrypt(pk, 0) | _ in 1..=|X_r| ]

      Real(PSI_CA)
        ~> G1            by hybrid r in 1..=delta using ZKP.HVZK               | loss: 0
        ~> G2            by hybrid r in 1..=delta using single_round_ddh_rerand | loss: delta * Adv(DDH(G))
        ~> Ideal(Sim_S)  by reduce ZKP.KnowledgeSoundness using Extract_S      | loss: Adv(DLOG(G))

    check_bound max(case corrupt(L), case corrupt(S)) <= claimed_bound

  refine psi_ca_malicious_security:
    profile: delta = 1024, m_max = 64, q_H = 2^40, metric = br-fixed
    target:  classical 128 bits
    params:  G = Curve.P384
    estimators:
      DDH(G)  = PollardRho
      DLOG(G) = PollardRho
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 4);
    assert_eq!(sf.items[0].node, TopDecl::Level(Level::L3));
    match &sf.items[3].node {
        TopDecl::Module { name, body, .. } => {
            assert_eq!(name, "PSI_CA_Suite");
            assert_eq!(body.len(), 9);
            // Verify Scenario seed parsed properly
            match &body[4].node {
                TopDecl::Scenario { seed, inputs, expects, .. } => {
                    assert_eq!(*seed, Some(0xC0FFEE));
                    assert_eq!(inputs.len(), 4);
                    assert_eq!(expects.len(), 2);
                }
                other => panic!("expected Scenario, got {other:?}"),
            }
            // Verify Theorem proof cases
            match &body[7].node {
                TopDecl::Theorem { name, proof, .. } => {
                    assert_eq!(name, "psi_ca_malicious_security");
                    assert_eq!(proof.len(), 4); // 3 cases + check_bound
                }
                other => panic!("expected Theorem, got {other:?}"),
            }
        }
        other => panic!("expected Module PSI_CA_Suite, got {other:?}"),
    }
}

#[test]
fn test_zk_tx_stub_bench_test_property_and_loops() {
    let src = r#"
stub H_ideal : Bits(*) -> Bits(256) as RandomOracle

zk_tx ShieldedTransfer(root: Field, nullifier: Field, new_commit: Field)
  private: (sk: Field, note: Note, path: MerklePath)
  require:
    merkle_verify(root, commit(note), path)
    nullifier == Poseidon2(sk || note.nonce)
    new_commit == commit(note.value, note.recipient)

@device(gpu)
fn batch_exp(xs: Elem[*], a: Z_q) -> G[*]:
  [ H(x)^a | x in xs ]

fn rejection_sample(max_val) @ Cost { time: O(1) } decreases max_val:
  while not ok (@ expected_iters(2)):
    r <-$ uniform(Bits(32))
    if r < max_val:
      ok = true
      break r
    else if r == max_val:
      continue
    else:
      ok = false
  return r

bench "Caesar & PSI-CA":
  time(enc3(Alpha26("HELLO")), iters = 10_000)
  time(batch_exp(big_set, a), device = gpu)
  bigo(PSI_CA, vary = (delta: 1..32, n: 16..256))
  plot(xs = [16, 32, 64, 128], ys = sweep_times)

test "AES-128 NIST FIPS 197":
  vecs = io.read_json("vectors/fips197.json")
  for v in vecs: assert(AES128.encrypt(Hex(v.pt), Hex(v.k)) == Hex(v.ct))

property "Shamir reconstructs any t shares" (trials = 5_000):
  s <-$ F_p; shares = Shamir.split(s, t = 3, n = 5)
  assert(Shamir.reconstruct(choose(shares, 3)) == s)
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 7);
    match &sf.items[6].node {
        TopDecl::Property { trials, .. } => assert_eq!(*trials, 5000),
        other => panic!("expected Property, got {other:?}"),
    }
}

#[test]
fn test_contextual_keywords_as_identifiers() {
    let src = r#"
fn use_all(round, key, state, proof, nonce, party, tag, share, bound, cost, time, bigo, plot, stub, test, property, bench, zk_tx, contract, input, inputs, output, leak, deliver, expect, attack, step, with, using, replace, case, by, loss, claim, refine, check_bound, print, log, assert, yield):
  result = round + key + state + proof + nonce + party + tag + share
  bound = cost + time + bigo + plot + stub + test + property + bench
  output = input + inputs + leak + deliver + expect + attack + step
  yield = with + using + replace + case + by + loss + claim + refine + check_bound
  return result + bound + output + yield + print + log + assert + zk_tx + contract
round = 1
key = 2
state = 3
proof = 4
time = 5
output = 6
stub = 7
type = 8
test = 9
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 10);
}

#[test]
fn test_braced_blocks_and_indentation_equivalence() {
    let braced = r#"fn f(x) { y = x + 1; if y > 2 { return y } else { return 0 } }"#;
    let indented = r#"
fn f(x):
  y = x + 1
  if y > 2:
    return y
  else:
    return 0
"#;
    let sf_b = must_parse(braced);
    let sf_i = must_parse(indented);
    assert_eq!(sf_b.items.len(), 1);
    assert_eq!(sf_i.items.len(), 1);
    // Structurally identical ignoring spans.
    match (&sf_b.items[0].node, &sf_i.items[0].node) {
        (
            TopDecl::Fn { name: n1, body: b1, .. },
            TopDecl::Fn { name: n2, body: b2, .. },
        ) => {
            assert_eq!(n1, n2);
            assert_eq!(b1.len(), b2.len());
        }
        other => panic!("expected two Fn decls, got {other:?}"),
    }
}

#[test]
fn test_syntax_errors_report_accurate_spans() {
    let bad = "x = 1\ny = (2 + \nz = 3\n";
    let errs = parse(bad).expect_err("expected syntax error");
    assert!(!errs.is_empty());
    assert_eq!(errs[0].code, "E_SYN_UNEXPECTED_TOKEN");
    assert!(errs[0].span.line >= 2);

    let bad_str = "x = 1\ns = \"unterminated\n";
    let errs = parse(bad_str).expect_err("expected unterminated string error");
    assert_eq!(errs[0].span.line, 2);
    assert_eq!(errs[0].span.col, 5);

    let bad_char = "a = 1\nb = $foo\n";
    let errs = parse(bad_char).expect_err("expected unexpected char error");
    assert_eq!(errs[0].span.line, 2);
    assert_eq!(errs[0].span.col, 5);
}

#[test]
fn test_formatter_idempotent_and_preserves_comments() {
    let src = "\r\n\r\n// header comment   \r\nfn foo(x):   \r\n\t// inner /* keep */  \r\n\ty = x + 1  \r\n\r\n\r\n\r\n\treturn y\r\n";
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2, "formatter must be idempotent");
    assert!(f1.contains("// header comment"));
    assert!(f1.contains("// inner /* keep */"));
    assert!(!f1.contains('\r'));
    assert!(!f1.contains("\n\n\n"));
    let _ = must_parse(&f1);
}

#[test]
fn test_parse_performance_1500_lines() {
    let mut src = String::with_capacity(64 * 1024);
    for i in 0..300 {
        src.push_str(&format!(
            "fn f_{i}(x: Bits(256), k: Bits(256)) -> Bits(256):\n  a = (x xor k) <<< 3\n  b = (a + {i}) * 0x1b:8\n  c = [b xor j | j in 0..4]\n  return c[0]\n"
        ));
    }
    assert!(src.lines().count() >= 1500);
    let start = Instant::now();
    let sf = must_parse(&src);
    let elapsed = start.elapsed();
    assert_eq!(sf.items.len(), 300);
    assert!(
        elapsed.as_millis() < 50,
        "parsing 1500 lines took {} ms (budget: < 50 ms)",
        elapsed.as_millis()
    );
}

#[test]
fn test_remaining_decls_stmts_and_psi_ca_format_idempotence() {
    let src = r#"
secparam lambda = 128
const BLOCK_LEN: Int = 16
type Digest = Bits(256)
struct KeyPair:
  pk: Bits(256)
  sk: Bits(256)
enum Outcome:
  Ok(Int)
  Fail
scheme ToyMAC(K: Bits(128)):
  fn tag(k, m): return m
impl Add for ToyMAC:
  fn add(a, b): return a + b
oracle RO(x: Bits(*)): Bits(256)
assumption LWE(n, q):
  a = 1
simulator SimToy for ToyMAC realizing IdealMAC by synthesize
detector NonceReuse on ProtoIR:
  a = 1
attack_model MitM on ProtoIR:
  a = 1
sketch helper(x: Int) -> Int
fn control_flow(items, ch):
  let mut acc: Int = 0
  for (k, v) in items:
    acc = acc + k + v
  x <- recv ch
  send x to Peer
  loop:
    break acc
  match x:
    Ok(v) => v + 1
    Fail => 0
  return if acc > 0 then acc else 0
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 14);
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    let _ = must_parse(&f1);
}

#[test]
fn test_hex_byte_literals_valid_and_formatter() {
    let src = r#"
empty = hex""
key = hex"00112233445566778899aabbccddeeff"
upper = HEX"DE AD_BE EF"
multi = hex"00 11 22 33
            44_55 66 77"
hex = 42
y = hex(255)
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 6);

    match &sf.items[0].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => {
            assert_eq!(value.node, Expr::HexBytes(vec![]));
        }
        other => panic!("expected empty HexBytes assign, got {other:?}"),
    }
    match &sf.items[1].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => {
            assert_eq!(
                value.node,
                Expr::HexBytes(vec![
                    0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
                    0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
                ])
            );
        }
        other => panic!("expected 16-byte HexBytes assign, got {other:?}"),
    }
    // Note: raw string above has literal `\t`, so test actual tab separately below.
    let tab_expr = must_parse_expr("HEX\"DE AD_BE\tEF\"");
    assert_eq!(tab_expr.node, Expr::HexBytes(vec![0xde, 0xad, 0xbe, 0xef]));

    match &sf.items[3].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => {
            assert_eq!(
                value.node,
                Expr::HexBytes(vec![0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77])
            );
        }
        other => panic!("expected multiline HexBytes assign, got {other:?}"),
    }
    // `hex` remains a normal identifier when not immediately followed by `"`
    match &sf.items[4].node {
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Ident(name),
            value,
            ..
        }) => {
            assert_eq!(name, "hex");
            assert_eq!(value.node, Expr::Int(42));
        }
        other => panic!("expected `hex = 42`, got {other:?}"),
    }
    // Whitespace between `hex` and `"` does NOT form a hex literal
    let toks = lexer::tokenize(r#"hex "dead""#).expect("should tokenize");
    assert_eq!(toks[0].kind, lexer::TokenKind::Ident("hex".to_string()));
    assert_eq!(toks[1].kind, lexer::TokenKind::Str("dead".to_string()));

    // Canonical lowercase hex byte formatting
    assert_eq!(fmt::format_hex_bytes(&[]), r#"hex"""#);
    assert_eq!(
        fmt::format_hex_bytes(&[0xde, 0xad, 0x0f, 0x00]),
        r#"hex"dead0f00""#
    );

    // Formatter round-trip & idempotence on valid hex byte literals (including multiline)
    let fmt_src = "fn k():\n  a = hex\"00 11 22 33\n           44_55 66 77\"\n  b = HEX\"DE AD\"\n  return a\n";
    let f1 = format_source(fmt_src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    let _ = must_parse(&f1);
}

#[test]
fn test_hex_byte_literals_errors() {
    // Odd number of hex digits
    let errs = parse(r#"x = hex"abc""#).expect_err("odd length hex literal must fail");
    assert_eq!(errs[0].code, "E_SYN_UNEXPECTED_TOKEN");
    assert!(errs[0].message.contains("odd"));
    assert_eq!(errs[0].span.line, 1);
    assert_eq!(errs[0].span.col, 5);

    // Invalid character inside hex literal
    let errs = parse(r#"x = hex"00zz""#).expect_err("invalid hex char must fail");
    assert!(errs[0].message.contains("invalid character 'z'"));
    assert_eq!(errs[0].span.line, 1);
    assert_eq!(errs[0].span.col, 11);

    // Invalid UTF-8 character inside hex literal
    let errs = parse("x = hex\"00λ1\"").expect_err("non-ascii char in hex literal must fail");
    assert!(errs[0].message.contains("invalid character 'λ'"));

    // Unterminated hex literal
    let errs = parse("a = 1\nb = hex\"0011\n").expect_err("unterminated hex literal must fail");
    assert!(errs[0].message.contains("unterminated hex byte literal"));
    assert_eq!(errs[0].span.line, 2);
    assert_eq!(errs[0].span.col, 5);
}

#[test]
fn test_pipe_operator_chaining_xor_and_precedence() {
    // Simple pipe to identifier: x |> f  ==>  f(x)
    let e = must_parse_expr("x |> f");
    match e.node {
        Expr::Call { callee, args, .. } => {
            assert_eq!(callee.node, Expr::Ident("f".to_string()));
            assert_eq!(args.len(), 1);
            assert_eq!(args[0].value.node, Expr::Ident("x".to_string()));
        }
        other => panic!("expected Call(f, [x]), got {other:?}"),
    }

    // Pipe to existing call prepends lhs as first arg: x |> f(a, b)  ==>  f(x, a, b)
    let e = must_parse_expr("x |> f(a, b)");
    match e.node {
        Expr::Call { callee, args, .. } => {
            assert_eq!(callee.node, Expr::Ident("f".to_string()));
            assert_eq!(args.len(), 3);
            assert_eq!(args[0].value.node, Expr::Ident("x".to_string()));
            assert_eq!(args[1].value.node, Expr::Ident("a".to_string()));
            assert_eq!(args[2].value.node, Expr::Ident("b".to_string()));
        }
        other => panic!("expected Call(f, [x, a, b]), got {other:?}"),
    }

    // AES round pipeline with `|> xor(rks[rnd])`
    let e = must_parse_expr("st.map(sbox) |> shift_rows |> mix_columns |> xor(rks[rnd])");
    match e.node {
        Expr::Binary {
            op: BinOp::Xor,
            lhs,
            rhs,
        } => {
            assert!(matches!(rhs.node, Expr::Index { .. }));
            match lhs.node {
                Expr::Call { callee, args, .. } => {
                    assert_eq!(callee.node, Expr::Ident("mix_columns".to_string()));
                    assert_eq!(args.len(), 1);
                    match &args[0].value.node {
                        Expr::Call { callee, args, .. } => {
                            assert_eq!(callee.node, Expr::Ident("shift_rows".to_string()));
                            assert_eq!(args.len(), 1);
                            assert!(matches!(args[0].value.node, Expr::Call { .. }));
                        }
                        other => panic!("expected shift_rows call, got {other:?}"),
                    }
                }
                other => panic!("expected mix_columns call, got {other:?}"),
            }
        }
        other => panic!("expected Binary(Xor, mix_columns(...), rks[rnd]), got {other:?}"),
    }

    // Precedence: strictly higher than comparisons (`==`, `!=`, `<`, `in`, `~=`)
    let sf = must_parse("assert(x |> f == y)");
    match &sf.items[0].node {
        TopDecl::Stmt(Stmt::Assert { cond, .. }) => match &cond.node {
            Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } => {
                assert!(matches!(lhs.node, Expr::Call { .. }));
                assert_eq!(rhs.node, Expr::Ident("y".to_string()));
            }
            other => panic!("expected Eq(f(x), y), got {other:?}"),
        },
        other => panic!("expected Assert, got {other:?}"),
    }

    // Precedence: strictly lower than BitOr (`|`), `xor`, `&`, `+`, `*`, `^`
    for src in ["a | b |> f", "a xor b |> f", "a & b |> f", "a + b |> f", "a * b |> f", "a^2 |> f"] {
        let e = must_parse_expr(src);
        match e.node {
            Expr::Call { callee, args, .. } => {
                assert_eq!(callee.node, Expr::Ident("f".to_string()));
                assert_eq!(args.len(), 1);
                assert!(
                    matches!(args[0].value.node, Expr::Binary { .. }),
                    "expected binary op inside f(...) for `{src}`, got {:?}",
                    args[0].value.node
                );
            }
            other => panic!("expected Call(f, [Binary]) for `{src}`, got {other:?}"),
        }
    }

    // Pipe inside list comprehension
    let comp = must_parse_expr("[x |> f |> g | x in xs]");
    match comp.node {
        Expr::ListComp { elem, .. } => {
            assert!(matches!(elem.node, Expr::Call { .. }));
        }
        other => panic!("expected ListComp, got {other:?}"),
    }

    // `|> and(y)` and `|> or(y)` also desugar cleanly
    assert!(matches!(
        must_parse_expr("a |> and(b)").node,
        Expr::Binary { op: BinOp::And, .. }
    ));
    assert!(matches!(
        must_parse_expr("a |> or(b)").node,
        Expr::Binary { op: BinOp::Or, .. }
    ));
}

#[test]
fn test_compound_assignment_operators() {
    let src = r#"
x += 1
x -= 2
x *= 3
x /= 4
x %= 5
x xor= 0x1B
x &= 0xff
x |= 0x80
x <<= 1
x >>= 2
a[i] xor= k
m[c][r] += 1
s.count += 1
output += 1
f = (v) => { v += 1; return v }
// ensure comments and neighbors still work
ok = (a <= b) and (a >= 0) and (a == b) and (a != c)
sh = (x << 1) + (x >> 1) + (x <<< 2) + (x >>> 2)
cat = p || q
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 18);

    let expected_ops = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Mod,
        BinOp::Xor,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::Shl,
        BinOp::Shr,
    ];
    for (idx, exp_op) in expected_ops.iter().enumerate() {
        match &sf.items[idx].node {
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(name),
                ty: None,
                value,
            }) => {
                assert_eq!(name, "x");
                match &value.node {
                    Expr::Binary { op, lhs, .. } => {
                        assert_eq!(op, exp_op);
                        assert_eq!(lhs.node, Expr::Ident("x".to_string()));
                    }
                    other => panic!("expected Binary({exp_op:?}), got {other:?}"),
                }
            }
            other => panic!("expected ident compound Assign at {idx}, got {other:?}"),
        }
    }

    // Index target: `a[i] xor= k`
    match &sf.items[10].node {
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Index { base, index },
            value,
            ..
        }) => {
            assert_eq!(base, "a");
            assert_eq!(index.node, Expr::Ident("i".to_string()));
            match &value.node {
                Expr::Binary {
                    op: BinOp::Xor,
                    lhs,
                    rhs,
                } => {
                    assert!(matches!(lhs.node, Expr::Index { .. }));
                    assert_eq!(rhs.node, Expr::Ident("k".to_string()));
                }
                other => panic!("expected Xor binary, got {other:?}"),
            }
        }
        other => panic!("expected index Assign, got {other:?}"),
    }

    // Nested index target: `m[c][r] += 1`
    match &sf.items[11].node {
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Index { index, .. },
            value,
            ..
        }) => {
            assert_eq!(index.node, Expr::Ident("r".to_string()));
            match &value.node {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs,
                    rhs,
                } => {
                    assert!(matches!(lhs.node, Expr::Index { .. }));
                    assert_eq!(rhs.node, Expr::Int(1));
                }
                other => panic!("expected Add binary, got {other:?}"),
            }
        }
        other => panic!("expected nested index Assign, got {other:?}"),
    }

    // Field target: `s.count += 1`
    match &sf.items[12].node {
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Field { base, field },
            value,
            ..
        }) => {
            assert_eq!(base, "s");
            assert_eq!(field, "count");
            match &value.node {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs,
                    rhs,
                } => {
                    assert!(matches!(lhs.node, Expr::Field { .. }));
                    assert_eq!(rhs.node, Expr::Int(1));
                }
                other => panic!("expected Add binary, got {other:?}"),
            }
        }
        other => panic!("expected field Assign, got {other:?}"),
    }

    // `xor =` with whitespace is NOT `XorEq`
    assert!(parse("x xor = 1").is_err());

    // Invalid target for compound assignment fails cleanly
    assert!(parse("1 += 2").is_err());
}

#[test]
fn test_contextual_field_decl_and_gf2_poly_folding() {
    let src = r#"
field F1 = GF(2^8, 0x11B)
field F2 = GF(2^8, X^8 + X^4 + X^3 + X + 1)
field F3 = GF(2^8, x^8 xor x^4 xor x^3 xor x xor 1)
field F4 = GF(2^8, poly)
field = 42
fn foo(field: Int) -> Int:
  field F_local = GF(2^4, X^4 + X + 1)
  field += 1
  return field
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 6);

    // Top-level `field F1 = GF(2^8, 0x11B)` -> TopDecl::Const
    match &sf.items[0].node {
        TopDecl::Const {
            name,
            ty: None,
            value,
        } => {
            assert_eq!(name, "F1");
            match &value.node {
                Expr::Call { callee, args, .. } => {
                    assert_eq!(callee.node, Expr::Ident("GF".to_string()));
                    assert_eq!(args.len(), 2);
                    assert_eq!(args[1].value.node, Expr::Int(0x11b));
                }
                other => panic!("expected GF call, got {other:?}"),
            }
        }
        other => panic!("expected TopDecl::Const for F1, got {other:?}"),
    }

    // Top-level `field F2 = GF(2^8, X^8 + X^4 + X^3 + X + 1)` folds poly to 0x11b
    match &sf.items[1].node {
        TopDecl::Const {
            name,
            ty: None,
            value,
        } => {
            assert_eq!(name, "F2");
            match &value.node {
                Expr::Call { args, .. } => {
                    assert_eq!(args[1].value.node, Expr::Int(0x11b));
                }
                other => panic!("expected GF call, got {other:?}"),
            }
        }
        other => panic!("expected TopDecl::Const for F2, got {other:?}"),
    }

    // Lowercase `x` and `xor` also fold to 0x11b
    match &sf.items[2].node {
        TopDecl::Const { value, .. } => match &value.node {
            Expr::Call { args, .. } => assert_eq!(args[1].value.node, Expr::Int(0x11b)),
            other => panic!("expected GF call, got {other:?}"),
        },
        other => panic!("expected TopDecl::Const for F3, got {other:?}"),
    }

    // Variable second argument `poly` is left untouched
    match &sf.items[3].node {
        TopDecl::Const { value, .. } => match &value.node {
            Expr::Call { args, .. } => {
                assert_eq!(args[1].value.node, Expr::Ident("poly".to_string()));
            }
            other => panic!("expected GF call, got {other:?}"),
        },
        other => panic!("expected TopDecl::Const for F4, got {other:?}"),
    }

    // `field = 42` still parses as a normal assignment to variable `field`
    match &sf.items[4].node {
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Ident(name),
            value,
            ..
        }) => {
            assert_eq!(name, "field");
            assert_eq!(value.node, Expr::Int(42));
        }
        other => panic!("expected `field = 42` Assign, got {other:?}"),
    }

    // Inside fn: `field` param, local `field F_local = ...`, and `field += 1`
    match &sf.items[5].node {
        TopDecl::Fn { params, body, .. } => {
            assert_eq!(params[0].name, "field");
            match &body[0].node {
                Stmt::Assign {
                    pattern: Pattern::Ident(name),
                    ty: None,
                    value,
                } => {
                    assert_eq!(name, "F_local");
                    match &value.node {
                        Expr::Call { args, .. } => assert_eq!(args[1].value.node, Expr::Int(0x13)),
                        other => panic!("expected GF call, got {other:?}"),
                    }
                }
                other => panic!("expected local field Assign, got {other:?}"),
            }
        }
        other => panic!("expected Fn foo, got {other:?}"),
    }

    // Edge cases: exponent > 63 left untouched; bare `x` variable left untouched; duplicate terms cancel
    let big = must_parse_expr("GF(2^128, X^128 + X^7 + X^2 + X + 1)");
    match big.node {
        Expr::Call { args, .. } => assert!(matches!(args[1].value.node, Expr::Binary { .. })),
        other => panic!("expected GF call, got {other:?}"),
    }
    let var_x = must_parse_expr("GF(2^8, x)");
    match var_x.node {
        Expr::Call { args, .. } => assert_eq!(args[1].value.node, Expr::Ident("x".to_string())),
        other => panic!("expected GF call, got {other:?}"),
    }
    let cancel = must_parse_expr("GF(2^8, X^8 + X^4 + X^4 + 1)");
    match cancel.node {
        Expr::Call { args, .. } => assert_eq!(args[1].value.node, Expr::Int(0x101)),
        other => panic!("expected GF call, got {other:?}"),
    }
}

#[test]
fn test_inline_if_then_else_expressions() {
    // `b = if x == 0 then 0 else F(x)^-1`
    let sf = must_parse("b = if x == 0 then 0 else F(x)^-1");
    assert_eq!(sf.items.len(), 1);
    match &sf.items[0].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => match &value.node {
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                assert!(matches!(cond.node, Expr::Binary { op: BinOp::Eq, .. }));
                assert_eq!(then_expr.node, Expr::Int(0));
                match &else_expr.node {
                    Expr::Binary {
                        op: BinOp::Pow,
                        lhs,
                        rhs,
                    } => {
                        assert!(matches!(lhs.node, Expr::Call { .. }));
                        assert!(matches!(
                            rhs.node,
                            Expr::Unary {
                                op: UnaryOp::Neg,
                                ..
                            }
                        ));
                    }
                    other => panic!("expected Pow(F(x), Neg(1)), got {other:?}"),
                }
            }
            other => panic!("expected IfExpr, got {other:?}"),
        },
        other => panic!("expected Assign, got {other:?}"),
    }

    // Inline `if ... then ... else ...` inside list comprehension (must NOT swallow `| x in ...`)
    let comp = must_parse_expr("[if x == 0 then 0 else F(x)^-1 | x in 0..256]");
    match comp.node {
        Expr::ListComp { elem, .. } => {
            assert!(matches!(elem.node, Expr::IfExpr { .. }));
        }
        other => panic!("expected ListComp with IfExpr elem, got {other:?}"),
    }

    // Chained inline `if ... then ... else if ... then ... else ...` and binary ops
    let chained = must_parse_expr("1 + if x == 0 then 0 else if x == 1 then 1 else F(x)^-1");
    match chained.node {
        Expr::Binary {
            op: BinOp::Add,
            rhs,
            ..
        } => match rhs.node {
            Expr::IfExpr { else_expr, .. } => {
                assert!(matches!(else_expr.node, Expr::IfExpr { .. }));
            }
            other => panic!("expected nested IfExpr, got {other:?}"),
        },
        other => panic!("expected Add(1, IfExpr), got {other:?}"),
    }

    // Formatter round-trip across all new syntax constructs together
    let combined = r#"
field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)

fn aes_round(st, rk):
  k = hex"00 11 22 33 44 55 66 77 88 99 aa bb cc dd ee ff"
  b = if x == 0 then 0 else F(x)^-1
  st xor= k
  return st.map(sbox) |> shift_rows |> mix_columns |> xor(rk)
"#;
    let f1 = format_source(combined).expect("format combined should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    let _ = must_parse(&f1);
}

#[test]
fn test_cohort_declarations_and_idempotent_formatting() {
    let src = r#"
protocol ProactiveCommittee
  threat: Mobile(threshold: 2)
:
  cohort   Validators(n, threshold: t)
  cohort Committee(size: 7, threshold: 2)
  cohort Reversed(threshold: 1, size: 4)
  cohort Quorum[5]
  cohort Dynamic[n]

functionality F_Committee:
  cohort Signers(3, threshold: 1)
  cohort Observers[m]
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 2);

    match &sf.items[0].node {
        TopDecl::Protocol {
            name, threat, body, ..
        } => {
            assert_eq!(name, "ProactiveCommittee");
            assert_eq!(threat.as_deref(), Some("Mobile(threshold: 2)"));
            assert_eq!(body.len(), 5);

            // 1. cohort Validators(n, threshold: t)
            match &body[0].node {
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    guard,
                    body: hbody,
                } => {
                    assert_eq!(trigger, "cohort");
                    assert!(guard.is_none());
                    assert!(hbody.is_empty());
                    assert_eq!(args.len(), 3);
                    assert_eq!(args[0].node, Expr::Ident("Validators".to_string()));
                    assert_eq!(args[1].node, Expr::Ident("n".to_string()));
                    assert_eq!(args[2].node, Expr::Ident("t".to_string()));
                }
                other => panic!("expected cohort OnHandler, got {other:?}"),
            }

            // 2. cohort Committee(size: 7, threshold: 2)
            match &body[1].node {
                ProtoStmt::OnHandler { trigger, args, .. } => {
                    assert_eq!(trigger, "cohort");
                    assert_eq!(args.len(), 3);
                    assert_eq!(args[0].node, Expr::Ident("Committee".to_string()));
                    assert_eq!(args[1].node, Expr::Int(7));
                    assert_eq!(args[2].node, Expr::Int(2));
                }
                other => panic!("expected cohort OnHandler, got {other:?}"),
            }

            // 3. cohort Reversed(threshold: 1, size: 4)
            match &body[2].node {
                ProtoStmt::OnHandler { trigger, args, .. } => {
                    assert_eq!(trigger, "cohort");
                    assert_eq!(args.len(), 3);
                    assert_eq!(args[0].node, Expr::Ident("Reversed".to_string()));
                    assert_eq!(args[1].node, Expr::Int(4));
                    assert_eq!(args[2].node, Expr::Int(1));
                }
                other => panic!("expected cohort OnHandler, got {other:?}"),
            }

            // 4. cohort Quorum[5]
            match &body[3].node {
                ProtoStmt::OnHandler { trigger, args, .. } => {
                    assert_eq!(trigger, "cohort");
                    assert_eq!(args.len(), 2);
                    assert_eq!(args[0].node, Expr::Ident("Quorum".to_string()));
                    assert_eq!(args[1].node, Expr::Int(5));
                }
                other => panic!("expected cohort OnHandler, got {other:?}"),
            }

            // 5. cohort Dynamic[n]
            match &body[4].node {
                ProtoStmt::OnHandler { trigger, args, .. } => {
                    assert_eq!(trigger, "cohort");
                    assert_eq!(args.len(), 2);
                    assert_eq!(args[0].node, Expr::Ident("Dynamic".to_string()));
                    assert_eq!(args[1].node, Expr::Ident("n".to_string()));
                }
                other => panic!("expected cohort OnHandler, got {other:?}"),
            }
        }
        other => panic!("expected Protocol, got {other:?}"),
    }

    match &sf.items[1].node {
        TopDecl::Functionality { name, body, .. } => {
            assert_eq!(name, "F_Committee");
            assert_eq!(body.len(), 2);
            match &body[0].node {
                ProtoStmt::OnHandler { trigger, args, .. } => {
                    assert_eq!(trigger, "cohort");
                    assert_eq!(args[0].node, Expr::Ident("Signers".to_string()));
                    assert_eq!(args[1].node, Expr::Int(3));
                    assert_eq!(args[2].node, Expr::Int(1));
                }
                other => panic!("expected functionality cohort, got {other:?}"),
            }
            match &body[1].node {
                ProtoStmt::OnHandler { trigger, args, .. } => {
                    assert_eq!(trigger, "cohort");
                    assert_eq!(args[0].node, Expr::Ident("Observers".to_string()));
                    assert_eq!(args[1].node, Expr::Ident("m".to_string()));
                }
                other => panic!("expected functionality cohort, got {other:?}"),
            }
        }
        other => panic!("expected Functionality, got {other:?}"),
    }

    // Canonical & idempotent formatting
    let f1 = format_source(src).expect("format cohort src should succeed");
    assert!(
        f1.contains("cohort Validators(n, threshold: t)"),
        "expected normalized cohort spacing in:\n{f1}"
    );
    assert!(f1.contains("cohort Quorum[5]"));
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    let _ = must_parse(&f1);
}

#[test]
fn test_mobile_threat_and_on_heal_hooks() {
    let src = r#"
protocol ProactiveSS:
  threat: Mobile(threshold: 2)
  cohort Validators(7, threshold: 2)
  on_heal(v):
    sk[v] <-$ Z_q
  on heal(v, epoch) if epoch > 0:
    delta <-$ Z_q
    sk[v] = sk[v] + delta

protocol SimpleMobile
  threat: Mobile(t)
:
  on_heal(p) when p in Validators:
    sk[p] <-$ Z_q

functionality F_Proactive:
  on_heal(v):
    sk[v] <-$ Z_q

game H1 = Real(ProactiveSS) with:
  on_heal(v):
    sk[v] <-$ Z_q

game H2:
  on_heal(v) if ready:
    sk[v] <-$ Z_q

lemma mobile_epoch
  threat: Mobile
  claim: ProactiveSS realizes F_Proactive
proof:
  by sim_synth

theorem mobile_security
  threat: Mobile(threshold: t)
  claim: ProactiveSS realizes F_Proactive
proof:
  by sim_synth
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 7);

    // 1. Inline threat + both on_heal and `on heal` with `if` guard
    match &sf.items[0].node {
        TopDecl::Protocol { threat, body, .. } => {
            assert_eq!(threat.as_deref(), Some("Mobile(threshold: 2)"));
            assert_eq!(body.len(), 3);
            match &body[1].node {
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    guard,
                    body: hbody,
                } => {
                    assert_eq!(trigger, "heal");
                    assert_eq!(args.len(), 1);
                    assert_eq!(args[0].node, Expr::Ident("v".to_string()));
                    assert!(guard.is_none());
                    assert_eq!(hbody.len(), 1);
                    assert!(matches!(hbody[0].node, Stmt::Sample { .. }));
                }
                other => panic!("expected heal handler, got {other:?}"),
            }
            match &body[2].node {
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    guard,
                    body: hbody,
                } => {
                    assert_eq!(trigger, "heal");
                    assert_eq!(args.len(), 2);
                    assert!(guard.is_some());
                    assert_eq!(hbody.len(), 2);
                }
                other => panic!("expected `on heal` handler, got {other:?}"),
            }
        }
        other => panic!("expected Protocol, got {other:?}"),
    }

    // 2. SimpleMobile with `threat: Mobile(t)` and `when` guard
    match &sf.items[1].node {
        TopDecl::Protocol { threat, body, .. } => {
            assert_eq!(threat.as_deref(), Some("Mobile(t)"));
            assert!(matches!(
                &body[0].node,
                ProtoStmt::OnHandler { trigger, guard: Some(_), .. } if trigger == "heal"
            ));
        }
        other => panic!("expected Protocol SimpleMobile, got {other:?}"),
    }

    // 3. Functionality with on_heal
    match &sf.items[2].node {
        TopDecl::Functionality { body, .. } => {
            assert!(matches!(
                &body[0].node,
                ProtoStmt::OnHandler { trigger, .. } if trigger == "heal"
            ));
        }
        other => panic!("expected Functionality, got {other:?}"),
    }

    // 4 & 5. Games with on_heal (both patched and direct)
    match &sf.items[3].node {
        TopDecl::Game { patches, .. } => {
            assert!(matches!(
                &patches[0].node,
                GamePatch::OnHandler { trigger, .. } if trigger == "heal"
            ));
        }
        other => panic!("expected Game H1, got {other:?}"),
    }
    match &sf.items[4].node {
        TopDecl::Game { patches, .. } => {
            assert!(matches!(
                &patches[0].node,
                GamePatch::OnHandler { trigger, guard: Some(_), .. } if trigger == "heal"
            ));
        }
        other => panic!("expected Game H2, got {other:?}"),
    }

    // 6 & 7. Lemma & Theorem `threat: Mobile` and `threat: Mobile(threshold: t)`
    match &sf.items[5].node {
        TopDecl::Lemma { headers, .. } => {
            assert_eq!(headers.threat.as_deref(), Some("Mobile"));
        }
        other => panic!("expected Lemma, got {other:?}"),
    }
    match &sf.items[6].node {
        TopDecl::Theorem { headers, .. } => {
            assert_eq!(headers.threat.as_deref(), Some("Mobile(threshold: t)"));
        }
        other => panic!("expected Theorem, got {other:?}"),
    }

    // Canonical formatting turns `on heal(...)` into `on_heal(...)` idempotently
    // without touching strings or comments.
    let fmt_input = r#"
protocol FmtTest
  threat: Mobile(threshold: 2)
:
  // on heal(v): stays untouched in comment
  cohort Validators(7, threshold: 2)
  on heal(v):
    msg = "on heal(v): stays untouched in string"
    sk[v] <-$ Z_q
"#;
    let f1 = format_source(fmt_input).expect("format should succeed");
    assert!(
        f1.contains("  on_heal(v):\n"),
        "expected `on heal(v):` to canonicalize to `on_heal(v):`, got:\n{f1}"
    );
    assert!(f1.contains("// on heal(v): stays untouched in comment"));
    assert!(f1.contains("msg = \"on heal(v): stays untouched in string\""));
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    let _ = must_parse(&f1);
}

#[test]
fn test_cohort_mobile_on_heal_contextual_keywords() {
    let src = r#"
cohort = 7
mobile = 2
on_heal = 1
threshold = 3

fn helper(cohort, mobile, on_heal, threshold):
  x = cohort + mobile + on_heal + threshold
  y = cohort[0]
  return x + y

protocol NormalVars:
  cohort = 4
  mobile = 1
  threshold = 2
  on_heal = helper(cohort, mobile, 0, threshold)
  on_heal(cohort)
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 6);

    // Top-level assignments use contextual keywords as ordinary variable names
    for (idx, expected) in [(0, "cohort"), (1, "mobile"), (2, "on_heal"), (3, "threshold")] {
        match &sf.items[idx].node {
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(name),
                ..
            }) => assert_eq!(name, expected),
            other => panic!("expected Assign to {expected}, got {other:?}"),
        }
    }

    // Function parameters
    match &sf.items[4].node {
        TopDecl::Fn { params, .. } => {
            let names: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
            assert_eq!(names, vec!["cohort", "mobile", "on_heal", "threshold"]);
        }
        other => panic!("expected Fn helper, got {other:?}"),
    }

    // Inside protocol: assignments and plain `on_heal(cohort)` call must NOT parse as cohort/handler
    match &sf.items[5].node {
        TopDecl::Protocol { body, .. } => {
            assert_eq!(body.len(), 5);
            assert!(matches!(
                &body[0].node,
                ProtoStmt::Stmt(Stmt::Assign { pattern: Pattern::Ident(n), .. }) if n == "cohort"
            ));
            assert!(matches!(
                &body[1].node,
                ProtoStmt::Stmt(Stmt::Assign { pattern: Pattern::Ident(n), .. }) if n == "mobile"
            ));
            assert!(matches!(
                &body[2].node,
                ProtoStmt::Stmt(Stmt::Assign { pattern: Pattern::Ident(n), .. }) if n == "threshold"
            ));
            assert!(matches!(
                &body[3].node,
                ProtoStmt::Stmt(Stmt::Assign { pattern: Pattern::Ident(n), .. }) if n == "on_heal"
            ));
            assert!(matches!(
                &body[4].node,
                ProtoStmt::Stmt(Stmt::Expr(Spanned { node: Expr::Call { .. }, .. }))
            ));
        }
        other => panic!("expected Protocol NormalVars, got {other:?}"),
    }
}

#[test]
fn test_pillar65_h_coeff_tactic_and_format_roundtrip() {
    let src = r#"
theorem sponge_prp_bound
  assuming IdealPerm(P)
  threat: Unbounded
  claim: RealWorld ~= IdealWorld
  bound: q^2 / 2^c
proof:
  RealWorld ~> IdealWorld by h_coeff (bad_transcripts) | loss: q^2 / 2^c
  G1 ~> G2 by h_coeff (bad_events, ratio_eps) | loss: eps
  G2 ~> G3 by h_coeff (bad: bad_tx, ratio: eps_ratio) using Sim | loss: delta
  by h_coeff (bad_transcripts) | loss: q^2 / 2^n
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 1);
    match &sf.items[0].node {
        TopDecl::Theorem { name, proof, .. } => {
            assert_eq!(name, "sponge_prp_bound");
            assert_eq!(proof.len(), 4);

            // Hop 1: `by h_coeff (bad_transcripts) | loss: q^2 / 2^c`
            match &proof[0].node {
                ProofItem::HopChain { hops, .. } => {
                    assert_eq!(hops.len(), 1);
                    assert_eq!(hops[0].strategy.kind, "h_coeff");
                    assert_eq!(hops[0].strategy.detail, "bad_transcripts");
                    assert_eq!(hops[0].strategy.args.len(), 1);
                    assert!(hops[0].loss.is_some());
                }
                other => panic!("expected HopChain, got {other:?}"),
            }

            // Hop 2: `by h_coeff (bad_events, ratio_eps)`
            match &proof[1].node {
                ProofItem::HopChain { hops, .. } => {
                    assert_eq!(hops[0].strategy.kind, "h_coeff");
                    assert_eq!(hops[0].strategy.detail, "bad_events, ratio_eps");
                    assert_eq!(hops[0].strategy.args.len(), 2);
                    assert!(hops[0].loss.is_some());
                }
                other => panic!("expected HopChain, got {other:?}"),
            }

            // Hop 3: named args + `using Sim`
            match &proof[2].node {
                ProofItem::HopChain { hops, .. } => {
                    assert_eq!(hops[0].strategy.kind, "h_coeff");
                    assert!(hops[0].strategy.detail.contains("bad=bad_tx"));
                    assert!(hops[0].strategy.detail.contains("ratio=eps_ratio"));
                    assert_eq!(hops[0].strategy.args.len(), 3); // 2 args + Sim
                    assert!(hops[0].loss.is_some());
                }
                other => panic!("expected HopChain, got {other:?}"),
            }

            // Standalone `by h_coeff (bad_transcripts) | loss: q^2 / 2^n`
            match &proof[3].node {
                ProofItem::ByStrategy(strat) => {
                    assert_eq!(strat.kind, "h_coeff");
                    assert_eq!(strat.detail, "bad_transcripts");
                    assert_eq!(strat.args.len(), 1);
                    assert!(strat.loss.is_some());
                }
                other => panic!("expected ByStrategy, got {other:?}"),
            }
        }
        other => panic!("expected Theorem, got {other:?}"),
    }

    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    let _ = must_parse(&f1);
}

#[test]
fn test_pillar65_indiff_claim_and_agm_ggm_threat_models() {
    let src = r#"
// Indifferentiability in ROM/AGM/GGM
theorem sponge_indiff
  threat: PPT in ROM(H)
  claim: Sponge(P) indiff IdealRO using Sim
  bound: q^2 / 2^c
proof:
  by h_coeff (bad_events, ratio_eps)

theorem schnorr_agm
  threat: malicious (PPT) in AGM(G), ROM(H)
  claim: SchnorrSig indiff IdealSig
  bound: Adv(DLOG(G)) + q_H / q
proof:
  by reduce DLOG(G)

protocol GenericGroupProto
  threat: PPT in GGM(G)
{
  party P:
    x <-$ Z_q
    output x
}
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 3);

    // 1. `Construction indiff IdealPrimitive using Sim`
    match &sf.items[0].node {
        TopDecl::Theorem { headers, .. } => {
            assert_eq!(
                parse_threat_models(headers.threat.as_deref().unwrap()),
                vec![IdealizedModel::Rom("H".to_string())]
            );
            match headers.claim.as_ref().map(|c| &c.node) {
                Some(Expr::Indiff {
                    construction,
                    ideal,
                    simulator,
                }) => {
                    assert!(matches!(construction.node, Expr::Call { .. }));
                    assert_eq!(ideal.node, Expr::Ident("IdealRO".to_string()));
                    assert_eq!(
                        simulator.as_ref().map(|s| &s.node),
                        Some(&Expr::Ident("Sim".to_string()))
                    );
                }
                other => panic!("expected Expr::Indiff with simulator, got {other:?}"),
            }
        }
        other => panic!("expected Theorem, got {other:?}"),
    }

    // 2. `in AGM(G), ROM(H)` + `indiff` without `using`
    match &sf.items[1].node {
        TopDecl::Theorem { headers, .. } => {
            assert_eq!(
                parse_threat_models(headers.threat.as_deref().unwrap()),
                vec![
                    IdealizedModel::Agm("G".to_string()),
                    IdealizedModel::Rom("H".to_string()),
                ]
            );
            match headers.claim.as_ref().map(|c| &c.node) {
                Some(Expr::Indiff {
                    construction,
                    ideal,
                    simulator,
                }) => {
                    assert_eq!(construction.node, Expr::Ident("SchnorrSig".to_string()));
                    assert_eq!(ideal.node, Expr::Ident("IdealSig".to_string()));
                    assert!(simulator.is_none());
                }
                other => panic!("expected Expr::Indiff without simulator, got {other:?}"),
            }
        }
        other => panic!("expected Theorem, got {other:?}"),
    }

    // 3. `protocol` with `in GGM(G)`
    match &sf.items[2].node {
        TopDecl::Protocol { threat, .. } => {
            assert_eq!(
                parse_threat_models(threat.as_deref().unwrap()),
                vec![IdealizedModel::Ggm("G".to_string())]
            );
        }
        other => panic!("expected Protocol, got {other:?}"),
    }

    // Also test QROM parsing helper
    assert_eq!(
        parse_threat_models("QPT in QROM(H) + AGM(G)"),
        vec![
            IdealizedModel::Qrom("H".to_string()),
            IdealizedModel::Agm("G".to_string()),
        ]
    );

    // Format round-trip preserves comments, indiff, AGM/GGM
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    assert!(f1.contains("Sponge(P) indiff IdealRO using Sim"));
    assert!(f1.contains("in AGM(G), ROM(H)"));
    assert!(f1.contains("in GGM(G)"));
    let _ = must_parse(&f1);

    // Contextual keyword safety: `indiff` and `h_coeff` remain usable as variable names
    let ctx_sf = must_parse("indiff = 1\nh_coeff = 2\n");
    assert_eq!(ctx_sf.items.len(), 2);
}

#[test]
fn test_pillar66_queryable_stub_and_backward_compatibility() {
    let src = r#"
// Existing classic stub MUST remain 100% backward compatible
stub H_ideal : Bits(*) -> Bits(256) as RandomOracle

// Indented Pillar 6.6 queryable stub with all constraint clauses & laws
stub SecureChannel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  forbid: [QUANTUM_BROKEN]
  threat: QPT
  min_bits: classical 256, quantum 128
  law roundtrip(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m
  law nonce_bound: nonce_len == 96

// Braced Pillar 6.6 queryable stub with shorthand min_bits
stub FastHash {
  properties: [COLLISION_RESISTANT, LENGTH_EXTENSION_IMMUNE]
  view: [stateless, unkeyed]
  forbid: [QUANTUM_BROKEN]
  threat: PPT
  min_bits: 128
  law deterministic(m): hash(m) == hash(m)
}

// Contextual keywords remain usable as identifiers outside stub blocks
properties = 1
view = 2
forbid = 3
min_bits = 4
law = 5
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 8);

    // 1. Classic stub
    match &sf.items[0].node {
        TopDecl::Stub {
            name,
            ty,
            as_ideal,
            constraints,
            body,
            ..
        } => {
            assert_eq!(name, "H_ideal");
            assert!(ty.is_some());
            assert!(as_ideal.is_some());
            assert!(constraints.is_empty());
            assert!(body.is_empty());
        }
        other => panic!("expected classic Stub, got {other:?}"),
    }

    // 2. Indented constrained stub
    match &sf.items[1].node {
        TopDecl::Stub {
            name,
            ty,
            constraints,
            body,
            ..
        } => {
            assert_eq!(name, "SecureChannel");
            assert!(ty.is_some());
            assert!(body.is_empty());
            let props: Vec<&str> = constraints.properties.iter().map(|p| p.node.as_str()).collect();
            assert_eq!(props, vec!["AEAD", "IND_CCA2", "CONSTANT_TIME"]);
            let views: Vec<&str> = constraints.view.iter().map(|v| v.node.as_str()).collect();
            assert_eq!(views, vec!["stateless", "public_nonce"]);
            let forbids: Vec<&str> = constraints.forbid.iter().map(|f| f.node.as_str()).collect();
            assert_eq!(forbids, vec!["QUANTUM_BROKEN"]);
            assert_eq!(
                constraints.threat.as_ref().map(|t| t.node.as_str()),
                Some("QPT")
            );
            assert_eq!(
                constraints.min_bits,
                Some(StubMinBits {
                    classical: Some(256),
                    quantum: Some(128),
                })
            );
            assert_eq!(constraints.laws.len(), 2);
            assert_eq!(constraints.laws[0].name, "roundtrip");
            assert_eq!(constraints.laws[0].params.len(), 4);
            assert_eq!(constraints.laws[1].name, "nonce_bound");
            assert_eq!(constraints.laws[1].params.len(), 0);
        }
        other => panic!("expected indented constrained Stub, got {other:?}"),
    }

    // 3. Braced constrained stub
    match &sf.items[2].node {
        TopDecl::Stub {
            name,
            ty,
            constraints,
            ..
        } => {
            assert_eq!(name, "FastHash");
            assert!(ty.is_none());
            assert_eq!(constraints.properties.len(), 2);
            assert_eq!(constraints.view.len(), 2);
            assert_eq!(constraints.forbid.len(), 1);
            assert_eq!(
                constraints.min_bits,
                Some(StubMinBits {
                    classical: Some(128),
                    quantum: None,
                })
            );
            assert_eq!(constraints.laws.len(), 1);
            assert_eq!(constraints.laws[0].name, "deterministic");
        }
        other => panic!("expected braced constrained Stub, got {other:?}"),
    }

    // Formatter round-trip & comment preservation
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    assert!(f1.contains("properties: [AEAD, IND_CCA2, CONSTANT_TIME]"));
    assert!(f1.contains("min_bits: classical 256, quantum 128"));
    assert!(f1.contains("law roundtrip(k, n, m, ad):"));
    assert!(f1.contains("// Existing classic stub MUST remain 100% backward compatible"));
    let _ = must_parse(&f1);
}

#[test]
fn test_wave1a_typed_indistinguishability_operators() {
    use proofoven_syntax::lexer::{tokenize, TokenKind};

    // Lexer check for ASCII, Unicode, and lookahead boundaries
    let toks = tokenize("A ~=_c B\nA ~=_s B\nA === B\nA ~= B\nA ≈_c B\nA ≈_s B\nA ≡ B\nA ≈ B\nA ~=_cat\nA ≈_stat\nA == B\nA ==> B\n")
        .expect("tokenize should succeed");
    let kinds: Vec<&TokenKind> = toks.iter().map(|t| &t.kind).collect();
    assert!(kinds.contains(&&TokenKind::IndistComp));
    assert!(kinds.contains(&&TokenKind::IndistStat));
    assert!(kinds.contains(&&TokenKind::IndistPerf));
    assert!(kinds.contains(&&TokenKind::Indist));
    assert!(kinds.contains(&&TokenKind::EqEq));
    assert!(kinds.contains(&&TokenKind::Implies));
    assert!(kinds.contains(&&TokenKind::Ident("_cat".to_string())));
    assert!(kinds.contains(&&TokenKind::Ident("_stat".to_string())));

    assert_eq!(TokenKind::IndistComp.describe(), "'~=_c'");
    assert_eq!(TokenKind::IndistStat.describe(), "'~=_s'");
    assert_eq!(TokenKind::IndistPerf.describe(), "'==='");

    // Parse & AST check for both ASCII and Unicode forms
    let src = r#"
theorem T1
  claim: G0 ~=_c G1

theorem T2
  claim: G0 ~=_s G1

theorem T3
  claim: G0 === G1

theorem T4
  claim: G0 ~= G1

theorem T5
  claim: G0 ≈_c G1

theorem T6
  claim: G0 ≈_s G1

theorem T7
  claim: G0 ≡ G1

theorem T8
  claim: G0 ≈ G1
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 8);

    let expected_ops = [
        BinOp::IndistComp,
        BinOp::IndistStat,
        BinOp::IndistPerf,
        BinOp::Indist,
        BinOp::IndistComp,
        BinOp::IndistStat,
        BinOp::IndistPerf,
        BinOp::Indist,
    ];
    for (item, expected_op) in sf.items.iter().zip(expected_ops.iter()) {
        match &item.node {
            TopDecl::Theorem { headers, .. } => match headers.claim.as_ref().map(|c| &c.node) {
                Some(Expr::Binary { op, lhs, rhs }) => {
                    assert_eq!(op, expected_op);
                    assert_eq!(lhs.node, Expr::Ident("G0".to_string()));
                    assert_eq!(rhs.node, Expr::Ident("G1".to_string()));
                }
                other => panic!("expected Binary claim, got {other:?}"),
            },
            other => panic!("expected Theorem, got {other:?}"),
        }
    }

    // Round-trip format check
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    assert!(f1.contains("G0 ~=_c G1"));
    assert!(f1.contains("G0 ~=_s G1"));
    assert!(f1.contains("G0 === G1"));
    assert!(f1.contains("G0 ≈_c G1"));
    assert!(f1.contains("G0 ≈_s G1"));
    assert!(f1.contains("G0 ≡ G1"));
    let _ = must_parse(&f1);
}

#[test]
fn test_wave1a_algebra_named_type_bounds() {
    let src = r#"
algebra G : PrimeOrderGroup(order_bits = 192)
algebra H : PrimeOrderGroup(secparam = lambda)
algebra P : PrimeOrderGroup(order_bits = 192, secparam = lambda)
type GroupAlias = PrimeOrderGroup(order_bits = 192, secparam = lambda)
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 4);

    match &sf.items[0].node {
        TopDecl::Algebra { name, bounds, .. } => {
            assert_eq!(name, "G");
            assert_eq!(bounds, &vec!["PrimeOrderGroup(order_bits = 192)".to_string()]);
        }
        other => panic!("expected Algebra G, got {other:?}"),
    }

    match &sf.items[1].node {
        TopDecl::Algebra { name, bounds, .. } => {
            assert_eq!(name, "H");
            assert_eq!(bounds, &vec!["PrimeOrderGroup(secparam = lambda)".to_string()]);
        }
        other => panic!("expected Algebra H, got {other:?}"),
    }

    match &sf.items[2].node {
        TopDecl::Algebra { name, bounds, .. } => {
            assert_eq!(name, "P");
            assert_eq!(
                bounds,
                &vec!["PrimeOrderGroup(order_bits = 192, secparam = lambda)".to_string()]
            );
        }
        other => panic!("expected Algebra P, got {other:?}"),
    }

    match &sf.items[3].node {
        TopDecl::TypeAlias { name, target, .. } => {
            assert_eq!(name, "GroupAlias");
            match target {
                Some(TypeExpr::Named { path, args }) => {
                    assert_eq!(path, &vec!["PrimeOrderGroup".to_string()]);
                    assert_eq!(args.len(), 2);
                    assert!(matches!(
                        &args[0],
                        TypeArg::Named { name, value }
                            if name == "order_bits"
                                && matches!(value.as_ref(), TypeArg::Expr(e) if e.node == Expr::Int(192))
                    ));
                    assert!(matches!(
                        &args[1],
                        TypeArg::Named { name, value }
                            if name == "secparam"
                                && matches!(
                                    value.as_ref(),
                                    TypeArg::Type(TypeExpr::Named { path, args })
                                        if path == &vec!["lambda".to_string()] && args.is_empty()
                                )
                    ));
                }
                other => panic!("expected Named TypeExpr, got {other:?}"),
            }
        }
        other => panic!("expected TypeAlias, got {other:?}"),
    }

    // Round-trip format check
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    assert!(f1.contains("algebra G : PrimeOrderGroup(order_bits = 192)"));
    assert!(f1.contains("algebra H : PrimeOrderGroup(secparam = lambda)"));
    let _ = must_parse(&f1);
}

#[test]
fn test_wave1a_reduction_decl_and_assumption_games() {
    let src = r#"
assumption DDH(G):
  game Real:
    a <-$ Z_q
    b <-$ Z_q
    return (G.gen^a, G.gen^b, G.gen^(a * b))
  game Ideal:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    return (G.gen^a, G.gen^b, G.gen^c)
  Real ~=_c Ideal

reduction Red_ElGamal_DDH(ch) for DDH(G):
  (X, Y, Z) = ch
  return (Y, Z)

module ElGamalProof(G):
  reduction Red_Inner(ch) for DDH(G):
    return ch
  reduction Red_Braced(ch) {
    return ch
  }

// Contextual keyword safety: `reduction` remains usable as a normal identifier
reduction = 42
y = reduction(1)
"#;
    let sf = must_parse(src);
    assert_eq!(sf.items.len(), 5);

    // 1. Assumption with nested game Real and game Ideal + statement
    match &sf.items[0].node {
        TopDecl::Assumption {
            name,
            params,
            body,
            games,
            ..
        } => {
            assert_eq!(name, "DDH");
            assert_eq!(params.len(), 1);
            assert_eq!(params[0].name, "G");
            assert_eq!(games.len(), 2);
            match &games[0].node {
                TopDecl::Game { name, body, .. } => {
                    assert_eq!(name, "Real");
                    assert_eq!(body.len(), 3);
                }
                other => panic!("expected Game Real, got {other:?}"),
            }
            match &games[1].node {
                TopDecl::Game { name, body, .. } => {
                    assert_eq!(name, "Ideal");
                    assert_eq!(body.len(), 4);
                }
                other => panic!("expected Game Ideal, got {other:?}"),
            }
            assert_eq!(body.len(), 1);
            assert!(matches!(
                &body[0].node,
                Stmt::Expr(e) if matches!(e.node, Expr::Binary { op: BinOp::IndistComp, .. })
            ));
        }
        other => panic!("expected Assumption DDH, got {other:?}"),
    }

    // 2. Top-level reduction
    match &sf.items[1].node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            ..
        } => {
            assert_eq!(name, "Red_ElGamal_DDH");
            assert_eq!(params.len(), 1);
            assert_eq!(params[0].name, "ch");
            assert!(matches!(
                assumption.as_ref().map(|a| &a.node),
                Some(Expr::Call { .. })
            ));
            assert_eq!(body.len(), 2);
        }
        other => panic!("expected top-level Reduction, got {other:?}"),
    }

    // 3. Module containing indented + braced reductions (with and without `for`)
    match &sf.items[2].node {
        TopDecl::Module { name, body, .. } => {
            assert_eq!(name, "ElGamalProof");
            assert_eq!(body.len(), 2);
            match &body[0].node {
                TopDecl::Reduction {
                    name,
                    assumption,
                    body,
                    ..
                } => {
                    assert_eq!(name, "Red_Inner");
                    assert!(assumption.is_some());
                    assert_eq!(body.len(), 1);
                }
                other => panic!("expected Red_Inner Reduction, got {other:?}"),
            }
            match &body[1].node {
                TopDecl::Reduction {
                    name,
                    assumption,
                    body,
                    ..
                } => {
                    assert_eq!(name, "Red_Braced");
                    assert!(assumption.is_none());
                    assert_eq!(body.len(), 1);
                }
                other => panic!("expected Red_Braced Reduction, got {other:?}"),
            }
        }
        other => panic!("expected Module ElGamalProof, got {other:?}"),
    }

    // 4 & 5. Contextual keyword safety
    assert!(matches!(&sf.items[3].node, TopDecl::Stmt(Stmt::Assign { .. })));
    assert!(matches!(&sf.items[4].node, TopDecl::Stmt(Stmt::Assign { .. })));

    // Round-trip format check
    let f1 = format_source(src).expect("format should succeed");
    let f2 = format_source(&f1).expect("second format should succeed");
    assert_eq!(f1, f2);
    assert!(f1.contains("reduction Red_ElGamal_DDH(ch) for DDH(G):"));
    assert!(f1.contains("assumption DDH(G):"));
    assert!(f1.contains("  game Real:"));
    assert!(f1.contains("  game Ideal:"));
    let _ = must_parse(&f1);
}

#[test]
fn test_unsupported_quantifier_error_forall_and_exists() {
    let src_forall = r#"
theorem bad_quant
  claim: forall x: P(x) == Q(x)
proof:
  by egg (refl)
"#;
    let errs = parse(src_forall).expect_err("forall in claim should fail");
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_UNSUPPORTED_QUANTIFIER"),
        "expected E_SYN_UNSUPPORTED_QUANTIFIER, got: {errs:?}"
    );
    assert!(
        errs.iter()
            .find(|e| e.code == "E_SYN_UNSUPPORTED_QUANTIFIER")
            .and_then(|e| e.hint.as_deref())
            .is_some_and(|h| h.contains("lemma") || h.contains("theorem")),
        "expected helpful hint pointing to parameterized lemma/theorem, got: {errs:?}"
    );

    let src_exists = "assert(exists y: y > 0)\n";
    let errs2 = parse(src_exists).expect_err("exists in assert should fail");
    assert!(
        errs2.iter().any(|e| e.code == "E_SYN_UNSUPPORTED_QUANTIFIER"),
        "expected E_SYN_UNSUPPORTED_QUANTIFIER for exists, got: {errs2:?}"
    );

    let src_unicode = "x = ∀ a: a == a\n";
    let errs3 = parse(src_unicode).expect_err("unicode forall should fail");
    assert!(
        errs3.iter().any(|e| e.code == "E_SYN_UNSUPPORTED_QUANTIFIER"),
        "expected E_SYN_UNSUPPORTED_QUANTIFIER for unicode ∀, got: {errs3:?}"
    );
}

#[test]
fn test_stmt_recv_from_recv_flag() {
    let src = r#"
fn demo():
  (a, b) <- recv Alice
  let c <- recv Bob
  (x, y) <- gen_pair()
"#;
    let sf = must_parse(src);
    let TopDecl::Fn { body, .. } = &sf.items[0].node else {
        panic!("expected Fn");
    };
    assert_eq!(body.len(), 3);
    match &body[0].node {
        Stmt::Recv { from_recv, .. } => assert!(*from_recv, "expected from_recv=true"),
        other => panic!("expected Stmt::Recv, got {other:?}"),
    }
    match &body[1].node {
        Stmt::Recv { from_recv, .. } => assert!(*from_recv, "expected from_recv=true on let"),
        other => panic!("expected Stmt::Recv, got {other:?}"),
    }
    match &body[2].node {
        Stmt::Recv { from_recv, .. } => assert!(!*from_recv, "expected from_recv=false for gen_pair"),
        other => panic!("expected Stmt::Recv, got {other:?}"),
    }
}





