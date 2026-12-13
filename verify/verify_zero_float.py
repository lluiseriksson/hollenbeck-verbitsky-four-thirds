#!/usr/bin/env python3
"""YM-290 layer (a): exact rational and Arb ball verification, zero floating point.

Prints one line per check and ALL_PASS at the end, then the AST audit line
"AST (0, 0, 0)" = (float literals, float() calls, disallowed imports) over
verify/core.py and this file.
"""
import ast
import json
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core  # noqa: E402
from core import A, PI, arb  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def read_text(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()
NCHECK = 0


def ok(cond, msg):
    global NCHECK
    if not cond:
        raise SystemExit("FAIL: " + msg)
    NCHECK += 1
    print("PASS", msg)


# ------------------------------------------------ 1. exact rational value at p = 3/2
# k = 3/4, C^2 = cos^2(pi/3) = 1/4, S^2 = 3/4, cos(pi/p) = -1/2.
k, X = Fr(3, 4), Fr(1, 4)
S2, c1 = 1 - X, 2 * X - 1
D = 2 * (k - 1) * S2 - c1
Acoef = k / (4 * X) * D
a2 = k * k * (k - 1) ** 2 * S2 / (16 * X ** 3)          # a^2 (a itself is irrational)
bcoef = -k * c1 * S2 / (96 * X ** 3)
Qex = bcoef - a2 / (4 * Acoef)
ok(D == Fr(1, 8) and Acoef == Fr(3, 32) and bcoef == Fr(3, 16) and a2 == Fr(27, 256),
   "p=3/2: D=1/8, A=3/32, b=3/16, a^2=27/256 (exact)")
ok(Qex == Fr(-3, 32), "p=3/2: Q = b - a^2/(4A) = -3/32 exactly")
ok(Qex == -k * S2 / (16 * X * X) * (c1 / (6 * X) + (k - 1) ** 2 / D),
   "p=3/2: factored closed form of Q agrees exactly")


# ------------------------------------------------ 2. exact Q(sqrt 2) arithmetic at p = 4/3
class Q2:
    """a + b sqrt(2) with rational a, b."""
    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q2) else Q2(o)))

    def __rsub__(self, o):
        return Q2(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def is_pos(self):
        # sign of a + b sqrt2 decided exactly
        a, b = self.a, self.b
        if b == 0:
            return a > 0
        if a >= 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        if a > 0:          # b < 0: a > |b| sqrt2  iff a^2 > 2 b^2
            return a * a > 2 * b * b
        return 2 * b * b > a * a   # a < 0 < b


# p = 4/3: u = 1 - p/2 = 1/3, c = cos(pi/p) = cos(3 pi/4) = -sqrt2/2, v = -c/u.
u = Fr(1, 3)
c = Q2(0, Fr(-1, 2))
v = Q2(0, Fr(3, 2))
ok((u * v + c).is_zero(), "p=4/3: v = -c/u = 3 sqrt2/2")
Fq = 3 * (1 + c) * (u * u) - c * (1 - c) * u - c * c
ok(Fq.is_zero(), "p=4/3: F = 3(1+c)u^2 - c(1-c)u - c^2 = 0 exactly (Q(4/3)=0)")
gq = 3 * (1 - u * v) + v * (1 + u * v) - v * v
ok(gq.is_zero(), "p=4/3: g(1/3) = F/u^2 = 0 exactly")
dq = v - 1 - u * v
ok(dq.is_pos() and (dq - Q2(-1, 1)).is_zero(), "p=4/3: D/u = v - 1 - u v = sqrt2 - 1 > 0")

# ------------------------------------------------ 3. exact polynomial identities (algebra of Lemma 4.1)
pts = [(Fr(2, 3) + Fr(j, 37), Fr(1, 7) + Fr(j, 53)) for j in range(1, 12)]
for (kk, XX) in pts:
    SS, cc = 1 - XX, 2 * XX - 1
    lhs = kk / (48 * XX) - kk / (32 * XX ** 2) + kk / (96 * XX ** 3)
    ok(lhs == -kk * cc * SS / (96 * XX ** 3), "b-identity at k=%s, C^2=%s" % (kk, XX))
    uu = 1 - kk
    DD = 2 * (kk - 1) * SS - cc
    ok(DD == -uu * (1 - cc) - cc, "D = -u(1-c) - c at k=%s" % kk)
    ok(cc * DD + 3 * (1 + cc) * uu * uu == 3 * (1 + cc) * uu ** 2 - cc * (1 - cc) * uu - cc ** 2,
       "c D + 6C^2 u^2 = F at k=%s" % kk)
    AA = kk / (4 * XX) * DD
    aa2 = kk * kk * (kk - 1) ** 2 * SS / (16 * XX ** 3)
    bb = -kk * cc * SS / (96 * XX ** 3)
    QQ = -kk * SS / (16 * XX * XX) * (cc / (6 * XX) + (kk - 1) ** 2 / DD)
    ok(bb - aa2 / (4 * AA) == QQ, "Q factorization at k=%s, C^2=%s" % (kk, XX))

# ------------------------------------------------ 4. Taylor coefficients by Arb power series
for ps in ["6/5", "5/4", "13/10", "7/5", "3/2", "8/5", "17/10", "9/5", "19/10"]:
    p = Fr(ps)
    Ac, ac, bc, Qc, Dc = core.closed_form_coeffs(p)
    for lam in [0, 1, -1, Fr(1, 2)]:
        co = core.series_coeffs(p, lam)
        low = all(co[j].contains(0) for j in range(4))
        ok(low and co[5].contains(0), "p=%s lam=%s: eps^0..eps^3, eps^5 coefficients vanish" % (ps, lam))
        pred = Ac * A(lam) * A(lam) + ac * A(lam) + bc
        ok(co[4].overlaps(pred) and co[4].rad() < A(Fr(1, 10 ** 60)),
           "p=%s lam=%s: eps^4 coefficient = A lam^2 + a lam + b" % (ps, lam))
    for sq in ["2", "3"]:
        co = core.series_coeffs(p, 0, s=Fr(sq))
        pred = A(p) / 8 * (core.sec2(p) - A(sq))
        ok(co[2].overlaps(pred), "p=%s s=%s: y^2 coefficient = (p/8)(sec^2 - s)" % (ps, sq))
    ok(Dc > 0 and Ac > 0, "p=%s: D > 0 and A > 0" % ps)
    if p > Fr(4, 3):
        ok(Qc < 0, "p=%s: Q < 0" % ps)
        lam = -ac / (2 * Ac)
        co = core.series_coeffs(p, lam)
        ok(co[4].overlaps(Qc) and co[4] < 0, "p=%s: along delta=-(a/2A)y^2 the y^4 coefficient is Q<0" % ps)
    else:
        ok(Qc > 0, "p=%s (control, p<4/3): Q > 0" % ps)

# ------------------------------------------------ 5. sign of g on (0,1/3): Q < 0 for all p in (4/3, 2)
def certify_pos(f, lo, hi, depth=0):
    x = core.ball(lo, hi)
    val = f(x)
    if val > 0:
        return 1
    if depth > 30:
        raise SystemExit("FAIL: cannot certify positivity near %s" % lo)
    mid = (lo + hi) / 2
    return certify_pos(f, lo, mid, depth + 1) + certify_pos(f, mid, hi, depth + 1)


ETA = Fr(1, 50)
nb = certify_pos(core.g_of_u, Fr(0), Fr(1, 3) - ETA)
ok(True, "g(u) > 0 on [0, 1/3 - 1/50] (%d Arb boxes)" % nb)


def neg_gp(x):
    return -core.gprime_of_u(x)


nb2 = certify_pos(neg_gp, Fr(1, 3) - ETA, Fr(1, 3))
ok(True, "g'(u) < 0 on [1/3 - 1/50, 1/3] (%d Arb boxes); with g(1/3)=0 => g > 0 on (0,1/3)" % nb2)
nb3 = certify_pos(core.dpos_of_u, Fr(0), Fr(1, 3) + ETA)
ok(True, "D/u = v - 1 - u v > 0 on [0, 1/3 + 1/50] (%d Arb boxes)" % nb3)
nb4 = certify_pos(neg_gp, Fr(1, 3), Fr(1, 3) + ETA)
ok(True, "g'(u) < 0 on [1/3, 1/3 + 1/50] (%d boxes); with g(1/3)=0 => g < 0, i.e. Q > 0, for p in [4/3 - 1/25, 4/3)" % nb4)
ok(core.g_of_u(A(Fr(1, 3))).contains(0), "Arb ball of g(1/3) contains 0 (consistent with exact value)")
# cross-check: g(u) = F(u)/u^2 with the closed form of Q via k = 1 - u
for us in ["1/10", "1/5", "3/10"]:
    uu = A(us)
    p = 2 * (1 - Fr(us))
    Qc = core.closed_form_coeffs(p)[3]
    ok((Qc < 0) and core.g_of_u(uu) > 0, "u=%s (p=%s): g>0 and Q<0 agree" % (us, p))
# control: for u in (1/3, 1/2) (1 < p < 4/3) g < 0
for us in ["7/20", "2/5", "9/20"]:
    ok(core.g_of_u(A(us)) < 0, "control u=%s (p<4/3): g < 0" % us)

# ------------------------------------------------ 6. certified counterexample witnesses
W = json.loads(read_text(os.path.join(HERE, "witnesses.json")))
for w in W:
    p, s, r, t = Fr(w["p"]), Fr(w["s"]), Fr(w["r"]), Fr(w["t"])
    ok(Fr(4, 3) < p < 2 and s > p / (p - 1), "p=%s: 4/3<p<2 and s=%s > p/(p-1)=%s (beyond Jaguzovic)" % (w["p"], w["s"], p / (p - 1)))
    ok(A(s) < core.sec2(p), "p=%s: s < sec^2(pi/2p) (inside the conjectured range)" % w["p"])
    ok(0 < r < 1 and 0 <= t <= Fr(355, 113), "p=%s: witness r in (0,1), t in [0,pi]" % w["p"])
    val = core.Phi(p, s, r, t)
    ok(val < 0, "p=%s s=%s: Phi(%s, %s) <= %s < 0" % (w["p"], w["s"], w["r"], w["t"], val.upper().str(5, radius=False)))

# Jaguzovic's observation: Phi(1/2, pi/2) < 0 at p = 3/2, s = 4
val = core.Phi(Fr(3, 2), 4, Fr(1, 2), PI / 2)
ok(val < 0, "Jaguzovic point p=3/2, s=4, r=1/2, t=pi/2: Phi < 0")

# ------------------------------------------------ 7. structural identities and controls
for ps in ["7/5", "3/2", "17/10"]:
    p = Fr(ps)
    val = core.Phi(p, 3, 1, PI / A(p))
    ok(val.contains(0) and val.rad() < A(Fr(1, 10 ** 60)), "p=%s: Phi(1, pi/p) = 0 (touching point)" % ps)
    for (r, t) in [(Fr(1, 3), Fr(1, 2)), (Fr(2, 5), Fr(5, 2))]:
        lhs = core.Phi(p, 3, 1 / r, t)
        rhs = A(r) ** (-A(p)) * core.Phi(p, 3, r, t)
        ok(lhs.overlaps(rhs), "p=%s: Phi(1/r,t) = r^(-p) Phi(r,t) at r=%s" % (ps, r))
    v0 = core.Phi(p, 2, Fr(1, 10 ** 30), 1)
    pred = core.c_p(p) - A(2) ** (-A(p) / 2)
    ok(abs(v0 - pred) < A(Fr(1, 10 ** 20)) and pred > 0, "p=%s: Phi(0,t) = c_p - 2^(-p/s) > 0 (f = const)" % ps)
    # monotone decreasing in s at a sample point
    ok(core.Phi(p, Fr(5, 2), Fr(1, 2), 1) > core.Phi(p, 3, Fr(1, 2), 1), "p=%s: Phi decreasing in s (sample)" % ps)
# control: a point where Phi > 0 must not certify negativity
ok(not (core.Phi(Fr(3, 2), 3, Fr(1, 2), Fr(1, 2)) < 0), "control: Phi(3/2,3,1/2,1/2) is not negative")
ok(core.Phi(Fr(3, 2), 3, Fr(1, 2), Fr(1, 2)) > 0, "control: Phi(3/2,3,1/2,1/2) > 0")

print("ALL_PASS (%d checks)" % NCHECK)


# ------------------------------------------------------------------ AST audit
def audit(paths):
    nf = nc = ni = 0
    allowed = {"ast", "json", "os", "sys", "fractions", "flint", "core"}
    for pth in paths:
        with open(pth) as fh:
            tree = ast.parse(fh.read())
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                nf += 1
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                nc += 1
            if isinstance(node, ast.Import):
                ni += sum(1 for a in node.names if a.name.split(".")[0] not in allowed)
            if isinstance(node, ast.ImportFrom):
                ni += 0 if (node.module or "").split(".")[0] in allowed else 1
    return (nf, nc, ni)


a = audit([os.path.join(HERE, "core.py"), os.path.abspath(__file__)])
print("AST %s" % (a,))
if a != (0, 0, 0):
    raise SystemExit("AST audit failed")
