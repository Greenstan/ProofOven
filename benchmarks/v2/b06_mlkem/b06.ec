(* EasyCrypt / Jasmin Reference B6: FIPS 203 ML-KEM-768 IND-CCA2 & FO Transform Spec *)
require import AllCore Distr Int List FMap.

const q : int = 3329.
const n : int = 256.
const k : int = 3.

type seed, msg, key, poly, polyvec, polymat, ek_t, dk_t, ct_t.

op dseed : seed distr.
op dmsg  : msg distr.
op dkey  : key distr.
op dcbd  : polyvec distr.
op dcbd1 : poly distr.

op H_hash : ek_t -> seed.
op G_hash : msg * seed -> key * seed.
op J_hash : seed * ct_t -> key.
op expand_A : seed -> polymat.
op ntt_vec : polyvec -> polyvec.
op intt_vec : polyvec -> polyvec.
op mat_vec_mul : polymat -> polyvec -> polyvec.
op mat_t_vec_mul : polymat -> polyvec -> polyvec.
op vec_dot : polyvec -> polyvec -> poly.
op vec_add : polyvec -> polyvec -> polyvec.
op poly_add : poly -> poly -> poly.
op poly_sub : poly -> poly -> poly.
op encode_msg : msg -> poly.
op decode_msg : poly -> msg.
op compress_u : polyvec -> polyvec.
op compress_v : poly -> poly.
op pack_ek : polyvec * seed -> ek_t.
op unpack_ek : ek_t -> polyvec * seed.
op pack_ct : polyvec * poly -> ct_t.
op unpack_ct : ct_t -> polyvec * poly.

module KPKE_768 = {
  proc keygen(rho : seed) : ek_t * polyvec = {
    var a : polymat;
    var s, e, t : polyvec;
    a <- expand_A rho;
    s <$ dcbd;
    e <$ dcbd;
    t <- vec_add (mat_vec_mul a (ntt_vec s)) (ntt_vec e);
    return (pack_ek (t, rho), ntt_vec s);
  }

  proc enc(ek : ek_t, m : msg, r_seed : seed) : ct_t = {
    var t, r, e1, u : polyvec;
    var rho : seed;
    var a : polymat;
    var e2, v : poly;
    (t, rho) <- unpack_ek ek;
    a <- expand_A rho;
    r <$ dcbd;
    e1 <$ dcbd;
    e2 <$ dcbd1;
    u <- vec_add (intt_vec (mat_t_vec_mul a (ntt_vec r))) e1;
    v <- poly_add (poly_add (vec_dot t (ntt_vec r)) e2) (encode_msg m);
    return pack_ct (compress_u u, compress_v v);
  }

  proc dec(s_hat : polyvec, ct : ct_t) : msg = {
    var u : polyvec;
    var v, w : poly;
    (u, v) <- unpack_ct ct;
    w <- poly_sub v (vec_dot s_hat (ntt_vec u));
    return decode_msg w;
  }
}.

module MLKEM_768 = {
  proc keygen() : ek_t * (polyvec * ek_t * seed * seed) = {
    var rho, z : seed;
    var ek : ek_t;
    var sk_pke : polyvec;
    rho <$ dseed;
    z <$ dseed;
    (ek, sk_pke) <@ KPKE_768.keygen(rho);
    return (ek, (sk_pke, ek, H_hash ek, z));
  }

  proc encaps(ek : ek_t) : ct_t * key = {
    var m : msg;
    var ss : key;
    var r : seed;
    var ct : ct_t;
    m <$ dmsg;
    (ss, r) <- G_hash (m, H_hash ek);
    ct <@ KPKE_768.enc(ek, m, r);
    return (ct, ss);
  }

  proc decaps(dk : polyvec * ek_t * seed * seed, ct : ct_t) : key = {
    var sk_pke : polyvec;
    var ek : ek_t;
    var h_ek, z, r' : seed;
    var m' : msg;
    var k', k_rej : key;
    var ct' : ct_t;
    (sk_pke, ek, h_ek, z) <- dk;
    m' <@ KPKE_768.dec(sk_pke, ct);
    (k', r') <- G_hash (m', h_ek);
    k_rej <- J_hash (z, ct);
    ct' <@ KPKE_768.enc(ek, m', r');
    return if ct = ct' then k' else k_rej;
  }
}.

module type Adv_IND_CCA = {
  proc choose(ek : ek_t) : unit
  proc guess(ct_star : ct_t, k_star : key) : bool
}.

module IND_CCA_MLKEM(A : Adv_IND_CCA) = {
  proc main(b : bool) : bool = {
    var ek : ek_t;
    var dk : polyvec * ek_t * seed * seed;
    var ct_star : ct_t;
    var k0, k1, k_star : key;
    var b' : bool;
    (ek, dk) <@ MLKEM_768.keygen();
    A.choose(ek);
    (ct_star, k0) <@ MLKEM_768.encaps(ek);
    k1 <$ dkey;
    k_star <- if b then k0 else k1;
    b' <@ A.guess(ct_star, k_star);
    return b' = b;
  }
}.
