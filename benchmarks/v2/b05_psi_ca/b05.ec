(* EasyCrypt Reference B5: Multi-Round Reactive PSI-CA over Ristretto255/ECDH *)
require import AllCore Int List FSet Distr.

type group, scalar, elem, ct, proof.
op g : group.
op ( * ) : group -> group -> group.
op ( ^ ) : group -> scalar -> group.
op dscalar : scalar distr.
op H_elem : elem -> group.
op H_ro : int * ct list -> scalar.
op enc_batch : group -> elem fset -> (ct list * scalar list) distr.
op hom_add : ct -> ct -> ct.
op rerand_mul : group -> ct list -> scalar -> ct.
op zero_ct : ct.
op zkp_prove : string -> int * ct list -> scalar list -> proof distr.
op zkp_verify : string -> int * ct list -> proof -> bool.
op partial_dec : scalar -> ct -> (ct * proof) distr.
op combine_dlog : scalar -> ct -> int -> int.

module type F_PSI_CA_T = {
  proc init_set(y : elem fset) : unit
  proc round_update(x_r : elem fset) : int * int
}.

module F_PSI_CA : F_PSI_CA_T = {
  var gamma : elem fset
  var round_idx : int

  proc init_set(y : elem fset) : unit = {
    gamma <- y;
    round_idx <- 0;
  }

  proc round_update(x_r : elem fset) : int * int = {
    var card_r : int;
    round_idx <- round_idx + 1;
    card_r <- card (x_r `&` gamma);
    return (round_idx, card_r);
  }
}.

module PSI_CA = {
  var last_round : int
  var acc : ct
  var sk_s, sk_l : scalar
  var aby : group fset

  proc init(y : elem fset) : unit = {
    last_round <- 0;
    acc <- zero_ct;
    sk_s <$ dscalar;
    sk_l <$ dscalar;
    aby <- image (fun e => (H_elem e ^ sk_s) ^ sk_l) y;
  }

  proc run_round(r : int, pk : group, x_r : elem fset, m_max : int) : (int * int) option = {
    var c_r : ct list;
    var wit : scalar list;
    var pi_l, pi_s : proof;
    var w : scalar;
    var d_r : ct;
    var bax : group fset;
    var out : (int * int) option;
    (c_r, wit) <$ enc_batch pk x_r;
    pi_l <$ zkp_prove "psi_ca/l" (r, c_r) wit;
    if (r = last_round + 1 /\ zkp_verify "psi_ca/l" (r, c_r) pi_l) {
      w <- H_ro (r, c_r);
      acc <- hom_add acc (rerand_mul pk c_r w);
      last_round <- r;
      (d_r, pi_s) <$ partial_dec sk_s acc;
      bax <- image (fun e => (H_elem e ^ sk_l) ^ sk_s) x_r;
      if (zkp_verify "psi_ca/s" (r, [d_r]) pi_s) {
        out <- Some (r, card (aby `&` bax));
      } else {
        out <- None;
      }
    } else {
      out <- None;
    }
    return out;
  }
}.

module DDH_Real = {
  proc main() : group * group * group = {
    var a, b : scalar;
    a <$ dscalar;
    b <$ dscalar;
    return (g ^ a, g ^ b, g ^ (a * b));
  }
}.

module DDH_Rand = {
  proc main() : group * group * group = {
    var a, b, c : scalar;
    a <$ dscalar;
    b <$ dscalar;
    c <$ dscalar;
    return (g ^ a, g ^ b, g ^ c);
  }
}.
