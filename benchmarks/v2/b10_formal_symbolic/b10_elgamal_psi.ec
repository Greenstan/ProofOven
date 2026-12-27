(* EasyCrypt Canonical Spec Reference B10: ElGamal IND-CPA + Multi-Round PSI-CA + Double Ratchet *)
require import AllCore Int List FSet Distr.

type group, scalar, key, elem, msg, ct.
op g : group.
op ( * ) : group -> group -> group.
op ( ^ ) : group -> scalar -> group.
op (+) : scalar -> scalar -> scalar.
op ( *s ) : scalar -> scalar -> scalar.
op dscalar : scalar distr.
op dkey : key distr.
op H_kdf : key * group * int -> key.
op aead_enc : key -> msg -> ct.
op aead_dec : key -> ct -> msg option.

module ElGamal = {
  proc keygen() : group * scalar = {
    var sk : scalar;
    sk <$ dscalar;
    return (g ^ sk, sk);
  }

  proc enc(pk : group, m : group) : group * group = {
    var r : scalar;
    r <$ dscalar;
    return (g ^ r, m * (pk ^ r));
  }

  proc dec(sk : scalar, c : group * group) : group = {
    var c1, c2 : group;
    (c1, c2) <- c;
    return c2 * (c1 ^ sk);
  }
}.

module type Adv_DDH = {
  proc distinguish(ga : group, gb : group, gz : group) : bool
}.

module DDH_Game(A : Adv_DDH) = {
  proc main(b : bool) : bool = {
    var x, y, z : scalar;
    var gz : group;
    var b' : bool;
    x <$ dscalar;
    y <$ dscalar;
    z <$ dscalar;
    gz <- if b then g ^ (x *s y) else g ^ z;
    b' <@ A.distinguish(g ^ x, g ^ y, gz);
    return b' = b;
  }
}.

module PSI_CA_Round = {
  var last_round : int

  proc init() : unit = {
    last_round <- 0;
  }

  proc blind_eval(r : int, alpha : scalar, beta : scalar, xs : group list, ys : group list) : int = {
    var dx, dy : group list;
    var acc : int;
    last_round <- r;
    dx <- map (fun p : group => (p ^ alpha) ^ beta) xs;
    dy <- map (fun p : group => (p ^ beta) ^ alpha) ys;
    acc <- count (fun p : group => p \in dy) dx;
    return acc;
  }
}.

module SignalDoubleRatchet = {
  var rk : key
  var epoch : int

  proc init(rk0 : key) : unit = {
    rk <- rk0;
    epoch <- 0;
  }

  proc ratchet_send(dh_peer : group, pt : msg) : group * ct = {
    var a : scalar;
    var dh_pub, dh_shared : group;
    var mk : key;
    epoch <- epoch + 1;
    a <$ dscalar;
    dh_pub <- g ^ a;
    dh_shared <- dh_peer ^ a;
    rk <- H_kdf (rk, dh_shared, epoch);
    mk <- H_kdf (rk, dh_shared, epoch + 1000);
    return (dh_pub, aead_enc mk pt);
  }

  proc ratchet_recv(sk_local : scalar, dh_pub : group, c : ct) : msg option = {
    var dh_shared : group;
    var mk : key;
    dh_shared <- dh_pub ^ sk_local;
    rk <- H_kdf (rk, dh_shared, epoch);
    mk <- H_kdf (rk, dh_shared, epoch + 1000);
    return aead_dec mk c;
  }
}.
