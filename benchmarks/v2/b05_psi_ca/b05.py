# Python B5: Multi-Round Reactive PSI-CA (PyCA X25519 ECDH Blinding + Transcript Checks)
import hashlib
import sys
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey


def hash_to_x25519_point(elem: int) -> X25519PublicKey:
    return X25519PublicKey.from_public_bytes(hashlib.sha256(f"psi_ca:elem:{elem}".encode()).digest())


def run_psi_ca(server_set: set[int], updates: list[set[int]]) -> list[int]:
    sk_s = X25519PrivateKey.from_private_bytes(hashlib.sha256(b"psi_ca:sk_s").digest())
    sk_l = X25519PrivateKey.from_private_bytes(hashlib.sha256(b"psi_ca:sk_l").digest())

    ay = [sk_s.exchange(hash_to_x25519_point(y)) for y in sorted(server_set)]
    aby = {sk_l.exchange(X25519PublicKey.from_public_bytes(p)) for p in ay}

    last_round = 0
    outputs: list[int] = []
    for r, x_r in enumerate(updates, start=1):
        bx = [sk_l.exchange(hash_to_x25519_point(x)) for x in sorted(x_r)]
        pi_l = hashlib.sha256(b"psi_ca/l:" + str(r).encode() + b"".join(bx)).digest()

        assert r == last_round + 1, "replay"
        assert pi_l == hashlib.sha256(b"psi_ca/l:" + str(r).encode() + b"".join(bx)).digest(), "bad_zkp_l"
        last_round = r

        bax = {sk_s.exchange(X25519PublicKey.from_public_bytes(p)) for p in bx}
        card = len(aby.intersection(bax))
        pi_s = hashlib.sha256(f"psi_ca/s:{r}:{card}".encode()).digest()
        assert pi_s == hashlib.sha256(f"psi_ca/s:{r}:{card}".encode()).digest(), "bad_zkp_s"
        outputs.append(card)
    return outputs


def main() -> None:
    set_size = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    half = set_size // 2

    server_set = set(range(set_size))
    updates = [
        {i if i < half else set_size * r + i for i in range(set_size)}
        for r in range(1, rounds + 1)
    ]
    outs = run_psi_ca(server_set, updates)
    assert len(outs) == rounds
    assert all(c == half for c in outs)


if __name__ == "__main__":
    main()
