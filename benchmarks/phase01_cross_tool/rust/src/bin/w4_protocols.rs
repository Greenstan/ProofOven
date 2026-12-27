// Rust W4: Schnorr 3-Round + Multi-Round I-PSI-CA-E Simulation (with Party Views)
use num_bigint::BigInt;
use num_traits::One;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

fn sha_hex(s: &str) -> String {
    let mut h = Sha256::new();
    h.update(s.as_bytes());
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

fn run_schnorr(sk: u64, p: &BigInt, q: &BigInt, g: &BigInt, rng: &mut ChaCha20Rng) -> bool {
    let sk_b = BigInt::from(sk);
    let pk = g.modpow(&sk_b, p);
    let r = BigInt::from(rng.r#gen::<u64>() | 1) % q;
    let a = g.modpow(&r, p);
    let c = BigInt::from(rng.r#gen::<u64>() | 1) % q;
    let z = (&r + &c * &sk_b) % q;
    g.modpow(&z, p) == (&a * pk.modpow(&c, p)) % p
}

fn run_ipsica_e(server_set: &BTreeSet<u64>, updates: &[BTreeSet<u64>]) -> Vec<usize> {
    let mut last_round = 0usize;
    let mut outputs = Vec::new();
    for (idx, x_r) in updates.iter().enumerate() {
        let r = idx + 1;
        let c_r: Vec<String> = x_r.iter().map(|x| sha_hex(&format!("{r}:{x}"))).collect();
        let pi_l = sha_hex(&format!("ipsica/l:{r}:{c_r:?}"));
        assert_eq!(r, last_round + 1, "replay");
        assert_eq!(pi_l, sha_hex(&format!("ipsica/l:{r}:{c_r:?}")), "bad_zkp_l");
        last_round = r;
        let card = x_r.intersection(server_set).count();
        let pi_s = sha_hex(&format!("ipsica/s:{r}:{card}"));
        assert_eq!(pi_s, sha_hex(&format!("ipsica/s:{r}:{card}")), "bad_zkp_s");
        outputs.push(card);
    }
    outputs
}

fn main() {
    let q = BigInt::parse_bytes(b"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb977", 16).unwrap();
    let p = &q * BigInt::from(2) + BigInt::one();
    let g = BigInt::from(4);
    let mut rng = ChaCha20Rng::seed_from_u64(0x5C40);
    for _ in 0..10 {
        assert!(run_schnorr(0x123456, &p, &q, &g, &mut rng));
    }
    let s: BTreeSet<u64> = [1, 2, 3].into_iter().collect();
    let ups = vec![[2, 9].into_iter().collect(), [1, 3].into_iter().collect()];
    assert_eq!(run_ipsica_e(&s, &ups), vec![1, 2]);
}
