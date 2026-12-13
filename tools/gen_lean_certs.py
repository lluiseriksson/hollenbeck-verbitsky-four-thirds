"""Export outward-rounded rational enclosures (denominator 10^40) of the three terms
K, L, E of Phi at each witness, for the Lean certificate re-check."""
import json, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, 'verify')
import core

DEN = 10 ** 40


def dyadic(x):
    m, e = x.man_exp()
    m, e = int(m), int(e)
    return Fr(m) * (Fr(2) ** e)


def lo(x):
    q = dyadic(x.lower()) * DEN
    return q.numerator // q.denominator


def hi(x):
    q = dyadic(x.upper()) * DEN
    return -((-q.numerator) // q.denominator)


W = json.load(open('verify/witnesses.json'))
rows = []
for i, w in enumerate(W):
    K, L, E = core.Phi_terms(Fr(w["p"]), Fr(w["s"]), Fr(w["r"]), Fr(w["t"]))
    rows.append((w, lo(K), hi(K), lo(L), hi(L), lo(E), hi(E)))
json.dump([{"p": w["p"], "s": w["s"], "r": w["r"], "t": w["t"], "K": [a, b], "L": [c, d], "E": [e, f]}
           for (w, a, b, c, d, e, f) in rows], open('lean/witness_certs.json', 'w'), indent=1)
print(len(rows), "certificates")
