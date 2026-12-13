"""Generate rational witness points (uses floats; output is re-certified in Arb by
verify/verify_zero_float.py, so nothing here is trusted)."""
import json, sys
import numpy as np
from fractions import Fraction
from scipy.optimize import minimize
sys.path.insert(0, 'verify')
import core

def Phi(p, s, r, t):
    return (-((1+r**s)/2)**(p/s) + (1+r*r+2*r*np.cos(t))**(p/2)/(2*np.cos(np.pi/(2*p)))**p
            - r**(p/2)*np.tan(np.pi/(2*p))*np.cos(t*p/2))

PS = ["27/20", "11/8", "7/5", "29/20", "3/2", "31/20", "8/5", "33/20", "17/10",
      "7/4", "9/5", "37/20", "19/10", "39/20"]
STAR = {"27/20": 6.373136, "11/8": 5.788584, "7/5": 5.298748, "29/20": 4.529008,
        "3/2": 3.957350, "31/20": 3.520803, "8/5": 3.180069, "33/20": 2.909516,
        "17/10": 2.692304, "7/4": 2.518371, "9/5": 2.376502, "37/20": 2.258564,
        "19/10": 2.158968, "39/20": 2.073747}
out = []
for ps in PS:
    p = float(Fraction(ps)); sec2 = 1/np.cos(np.pi/(2*p))**2
    s = STAR[ps] + 0.5*(sec2 - STAR[ps])
    sq = Fraction(s).limit_denominator(10000)
    if not sq < Fraction(sec2): raise SystemExit("bad s")
    sf = float(sq)
    R = np.linspace(0, 0.999, 1000)[:, None]; T = np.linspace(0, np.pi, 1001)[None, :]
    V = Phi(p, sf, R, T); i = np.unravel_index(np.argmin(V), V.shape)
    res = minimize(lambda z: Phi(p, sf, min(max(z[0], 1e-9), 0.9999), z[1]),
                   [R[i[0], 0], T[0, i[1]]], method='Nelder-Mead', options={'xatol': 1e-12, 'fatol': 1e-16})
    r = Fraction(min(max(res.x[0], 1e-6), 0.9999)).limit_denominator(10000)
    t = Fraction(abs(res.x[1])).limit_denominator(10000)
    val = core.Phi(Fraction(ps), sq, r, t)
    print(ps, sq, r, t, val.upper(), flush=True)
    out.append({"p": ps, "s": str(sq), "r": str(r), "t": str(t), "s_star_numeric": "%.6f" % STAR[ps]})
json.dump(out, open('verify/witnesses.json', 'w'), indent=1)
