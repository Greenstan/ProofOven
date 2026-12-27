(* EasyCrypt Reference B7: BLS12-381 Aggregate Signatures + RFC 9591 FROST (t, n) *)
require import AllCore Distr Int List FMap.

type g1, g2, gt, scalar, msg, party.

op g1_gen : g1.
op g2_gen : g2.
op ( +1 ) : g1 -> g1 -> g1.
op ( +2 ) : g2 -> g2 -> g2.
op ( *1 ) : scalar -> g1 -> g1.
op ( *2 ) : scalar -> g2 -> g2.
op ( *t ) : gt -> gt -> gt.
op ( ^t ) : gt -> scalar -> gt.
op pair : g1 -> g2 -> gt.
op H_g1 : msg -> g1.
op H_rho : int * msg * (int * g1 * g1) list -> scalar.
op H_chal : g1 * g1 * msg -> scalar.
op lagrange : int -> int list -> scalar.
op dscalar : scalar distr.

axiom pairing_bilinear (a b : scalar) (P : g1) (Q : g2) :
  pair (a *1 P) (b *2 Q) = (pair P Q) ^t (a * b).

module BLS12_381_Agg = {
  proc keygen() : scalar * g2 = {
    var sk : scalar;
    sk <$ dscalar;
    return (sk, sk *2 g2_gen);
  }

  proc sign(sk : scalar, m : msg) : g1 = {
    return sk *1 (H_g1 m);
  }

  proc verify(pk : g2, m : msg, sig : g1) : bool = {
    return pair sig g2_gen = pair (H_g1 m) pk;
  }

  proc aggregate(sigs : g1 list, pks : g2 list) : g1 * g2 = {
    var acc_s : g1;
    var acc_p : g2;
    var i : int;
    acc_s <- 0 *1 g1_gen;
    acc_p <- 0 *2 g2_gen;
    i <- 0;
    while (i < size sigs) {
      acc_s <- acc_s +1 nth (0 *1 g1_gen) sigs i;
      acc_p <- acc_p +2 nth (0 *2 g2_gen) pks i;
      i <- i + 1;
    }
    return (acc_s, acc_p);
  }
}.

module FROST_Threshold = {
  var gpk : g1
  var shares : (int, scalar) fmap
  var nonces : (int, scalar * scalar) fmap

  proc nonce_commit(uid : int) : int * g1 * g1 = {
    var d, e : scalar;
    d <$ dscalar;
    e <$ dscalar;
    nonces.[uid] <- (d, e);
    return (uid, d *1 g1_gen, e *1 g1_gen);
  }

  proc sign_share(uid : int, comms : (int * g1 * g1) list, m : msg) : scalar = {
    var d, e, s_i, rho, c, lam : scalar;
    var r_grp : g1;
    (d, e) <- oget nonces.[uid];
    s_i <- oget shares.[uid];
    rho <- H_rho (uid, m, comms);
    r_grp <- (d + e * rho) *1 g1_gen;
    c <- H_chal (r_grp, gpk, m);
    lam <- lagrange uid (map (fun x : int * g1 * g1 => x.`1) comms);
    return d + e * rho + lam * s_i * c;
  }

  proc verify(pk : g1, m : msg, sig : g1 * scalar) : bool = {
    var r_grp : g1;
    var z, c : scalar;
    (r_grp, z) <- sig;
    c <- H_chal (r_grp, pk, m);
    return (z *1 g1_gen) = (r_grp +1 (c *1 pk));
  }
}.
