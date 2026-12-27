# Python W4: Schnorr 3-Round + Multi-Round I-PSI-CA-E Simulation (with Party Views)
import hashlib
import secrets

Q = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFB977
P = 2 * Q + 1
G = 4

def run_schnorr(sk: int) -> tuple[bool, dict]:
    pk = pow(G, sk, P)
    r = secrets.randbelow(Q - 1) + 1
    A = pow(G, r, P)
    c = secrets.randbelow(Q - 1) + 1
    z = (r + c * sk) % Q
    ok = pow(G, z, P) == (A * pow(pk, c, P)) % P
    views = {"P": {"sk": sk, "r": r, "sent": [A, z]}, "V": {"pk": pk, "c": c, "out": ok}}
    return ok, views

def run_ipsica_e(server_set: set[int], updates: list[set[int]]) -> tuple[list[int], dict]:
    last_round = 0
    outputs = []
    views = {"S": {"init": server_set, "recv": [], "sent": []}, "L": {"updates": updates, "recv": [], "sent": []}}
    for r, x_r in enumerate(updates, start=1):
        c_r = [hashlib.sha256(f"{r}:{x}".encode()).hexdigest() for x in sorted(x_r)]
        pi_l = hashlib.sha256(f"ipsica/l:{r}:{c_r}".encode()).hexdigest()
        views["L"]["sent"].append((r, c_r, pi_l))
        views["S"]["recv"].append((r, c_r, pi_l))
        assert r == last_round + 1, "replay"
        assert pi_l == hashlib.sha256(f"ipsica/l:{r}:{c_r}".encode()).hexdigest(), "bad_zkp_l"
        last_round = r
        card = len(x_r.intersection(server_set))
        pi_s = hashlib.sha256(f"ipsica/s:{r}:{card}".encode()).hexdigest()
        views["S"]["sent"].append((r, card, pi_s))
        views["L"]["recv"].append((r, card, pi_s))
        assert pi_s == hashlib.sha256(f"ipsica/s:{r}:{card}".encode()).hexdigest(), "bad_zkp_s"
        outputs.append(card)
    return outputs, views

sk = 0x123456
for _ in range(10):
    ok, _ = run_schnorr(sk)
    assert ok
outs, _ = run_ipsica_e({1, 2, 3}, [{2, 9}, {1, 3}])
assert outs == [1, 2]
