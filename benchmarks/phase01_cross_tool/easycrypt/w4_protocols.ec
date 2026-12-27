(* EasyCrypt Reference W4: Schnorr 3-Round + Multi-Round I-PSI-CA-E Spec (LOC & Char Reference) *)
require import AllCore Int List FSet Distr.

type group, scalar, elem, ct, proof.
op g : group.
op ( * ) : group -> group -> group.
op ( ^ ) : group -> scalar -> group.
op (+) : scalar -> scalar -> scalar.
op ( *s ) : scalar -> scalar -> scalar.
op dscalar : scalar distr.
op H : int * ct list -> scalar.
op enc_batch : group -> elem fset -> (ct list * scalar list) distr.
op hom_add : ct -> ct -> ct.
op rerand_mul : group -> ct list -> scalar -> ct.
op zero_ct : ct.
op zkp_prove : string -> int * ct list -> scalar list -> proof distr.
op zkp_verify : string -> int * ct list -> proof -> bool.
op partial_dec : scalar -> ct -> (ct * proof) distr.
op combine_dlog : scalar -> ct -> int -> int.

module SchnorrID = {
  proc run(sk : scalar, pk : group) : bool = {
    var r, c, z : scalar;
    var a : group;
    r <$ dscalar;
    a <- g ^ r;
    c <$ dscalar;
    z <- r + (c *s sk);
    return (g ^ z = a * (pk ^ c));
  }
}.

module type F_I_PSI_CA_T = {
  proc init_set(y : elem fset) : unit
  proc round_update(x_r : elem fset) : int * int
}.

module F_I_PSI_CA : F_I_PSI_CA_T = {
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

module I_PSI_CA_E = {
  var last_round : int
  var acc : ct

  proc init() : unit = {
    last_round <- 0;
    acc <- zero_ct;
  }

  proc run_round(r : int, pk : group, sk_s : scalar, sk_l : scalar, x_r : elem fset) : (int * int) option = {
    var c_r : ct list;
    var wit : scalar list;
    var pi_l, pi_s : proof;
    var w : scalar;
    var d_r : ct;
    var out : (int * int) option;
    (c_r, wit) <$ enc_batch pk x_r;
    pi_l <$ zkp_prove "ipsica/l" (r, c_r) wit;
    if (r = last_round + 1 /\ zkp_verify "ipsica/l" (r, c_r) pi_l) {
      w <- H (r, c_r);
      acc <- hom_add acc (rerand_mul pk c_r w);
      last_round <- r;
      (d_r, pi_s) <$ partial_dec sk_s acc;
      if (zkp_verify "ipsica/s" (r, [d_r]) pi_s) {
        out <- Some (r, combine_dlog sk_l d_r 64);
      } else {
        out <- None;
      }
    } else {
      out <- None;
    }
    return out;
  }
}.
