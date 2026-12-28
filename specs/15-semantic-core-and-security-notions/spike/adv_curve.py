# Exact advantage of the same simple adversary (M0=g^0, M1=g^1, guess b=[c2==g^1]) as the group grows.
from fractions import Fraction as F
def adv(q, mutant):
    wins = 0
    for a in range(q):
        for b in range(q):
            for beta in (0, 1):
                m = beta
                c2 = m % q if mutant == "nomask" else (m + a*b) % q
                if mutant == "leaksk": c2_dec = (c2 - a*b) % q; guess = int(c2_dec == 1)
                else: guess = int(c2 == 1)
                wins += (guess == beta)
    return abs(F(wins, 2*q*q) - F(1, 2))
for q in (5, 11, 23, 47, 97):
    print(f"q={q:3d}  honest={float(adv(q,'honest')):.4f}  nomask={float(adv(q,'nomask')):.4f}  leaksk={float(adv(q,'leaksk')):.4f}")
