#!/usr/bin/env python3
"""YM-290 layer (b): independent 50-digit mpmath cross-check.  Prints HP_ALL_PASS."""
import json
import os
from mpmath import mp, mpf, cos, sin, tan, pi, cosh, diff, findroot, nstr, log

mp.dps = 50
HERE = os.path.dirname(os.path.abspath(__file__))


def read_text(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()
N = 0


def ok(c, m):
    global N
    if not c:
        raise SystemExit("HP FAIL: " + m)
    N += 1
    print("HP PASS", m)


def Phi(p, s, r, t):
    c = (2 * cos(pi / (2 * p))) ** (-p)
    return c * (1 + r * r + 2 * r * cos(t)) ** (p / 2) - ((1 + r ** s) / 2) ** (p / s) \
        - tan(pi / (2 * p)) * r ** (p / 2) * cos(p * t / 2)


def Psi(p, s, y, t):
    c = (2 * cos(pi / (2 * p))) ** (-p)
    return c * (2 * cosh(y) + 2 * cos(t)) ** (p / 2) - cosh(s * y / 2) ** (p / s) - tan(pi / (2 * p)) * cos(p * t / 2)


def closed(p):
    C, S, k = cos(pi / (2 * p)), sin(pi / (2 * p)), p / 2
    c1 = cos(pi / p)
    D = 2 * (k - 1) * S ** 2 - c1
    A = k / (4 * C ** 2) * D
    a = -k * (k - 1) * S / (4 * C ** 3)
    b = -k * c1 * S ** 2 / (96 * C ** 6)
    Q = -k * S ** 2 / (16 * C ** 4) * (c1 / (6 * C ** 2) + (k - 1) ** 2 / D)
    return A, a, b, Q


# 1. Taylor coefficients by numerical differentiation (independent of arb_series)
for p in [mpf(6) / 5, mpf(13) / 10, mpf(4) / 3, mpf(7) / 5, mpf(3) / 2, mpf(8) / 5, mpf(17) / 10, mpf(9) / 5, mpf(19) / 10]:
    s = 1 / cos(pi / (2 * p)) ** 2
    t0 = pi / p
    f = lambda y, d: Psi(p, s, y, t0 + d)
    A_, a_, b_, Q_ = closed(p)
    ok(abs(diff(f, (0, 0), (0, 1))) < mpf(10) ** -35, "p=%s: d/ddelta Psi = 0" % nstr(p, 6))
    ok(abs(diff(f, (0, 0), (2, 0))) < mpf(10) ** -30, "p=%s: d2/dy2 Psi = 0 at s=sec^2" % nstr(p, 6))
    ok(abs(diff(f, (0, 0), (0, 2)) / 2 - A_) < mpf(10) ** -30, "p=%s: A matches" % nstr(p, 6))
    ok(abs(diff(f, (0, 0), (2, 1)) / 2 - a_) < mpf(10) ** -25, "p=%s: a matches" % nstr(p, 6))
    ok(abs(diff(f, (0, 0), (4, 0)) / 24 - b_) < mpf(10) ** -25, "p=%s: b matches" % nstr(p, 6))
    sign = 0 if abs(p - mpf(4) / 3) < mpf(10) ** -40 else (1 if p < mpf(4) / 3 else -1)
    if sign == 0:
        ok(abs(Q_) < mpf(10) ** -45, "p=4/3: Q = 0 to 45 digits")
    else:
        ok((Q_ > 0) == (sign > 0), "p=%s: sign Q = %d" % (nstr(p, 6), sign))
    if sign < 0:
        y = mpf(10) ** -3
        val = Psi(p, s, y, t0 - a_ / (2 * A_) * y * y) / y ** 4
        ok(abs(val - Q_) < mpf(10) ** -4 and val < 0, "p=%s: Psi(y, pi/p - (a/2A)y^2)/y^4 -> Q < 0 (y=1e-3)" % nstr(p, 6))
ok(abs(closed(mpf(3) / 2)[3] + mpf(3) / 32) < mpf(10) ** -45, "Q(3/2) = -3/32")

# 2. witnesses recomputed at 50 digits
W = json.loads(read_text(os.path.join(HERE, "witnesses.json")))
for w in W:
    fr = lambda x: mpf(x.split("/")[0]) / (mpf(x.split("/")[1]) if "/" in x else 1)
    p, s, r, t = fr(w["p"]), fr(w["s"]), fr(w["r"]), fr(w["t"])
    ok(Phi(p, s, r, t) < 0 and s < 1 / cos(pi / (2 * p)) ** 2, "witness p=%s: Phi<0, s<sec^2" % w["p"])

# 3. the threshold s*(p) at p = 3/2: root in s of Phi at the moving minimiser
p = mpf(3) / 2


def scrit(r, t):
    return findroot(lambda s: Phi(p, s, r, t), mpf("3.95"))


r0, t0 = mpf("0.61191"), mpf("1.76932")
s0 = scrit(r0, t0)
ok(mpf("3.9573") < s0 < mpf("3.9575"), "p=3/2: critical s at the numerical minimiser = %s" % nstr(s0, 12))
ok(Phi(p, mpf("3.957"), r0, t0) > 0 and Phi(p, mpf("3.958"), r0, t0) < 0, "p=3/2: sign change of Phi in s across s*~3.95735")

# 4. symmetry and touching
for p in [mpf(7) / 5, mpf(3) / 2, mpf(9) / 5]:
    ok(abs(Phi(p, 3, 1, pi / p)) < mpf(10) ** -45, "Phi(1,pi/p)=0 at p=%s" % nstr(p, 4))
    ok(abs(Phi(p, 3, 1 / mpf(3), mpf(1)) * 3 ** p - Phi(p, 3, mpf(3), mpf(1))) < mpf(10) ** -40, "Phi(1/r,t)=r^-p Phi(r,t) at p=%s" % nstr(p, 4))

# 5. Jaguzovic range: Phi >= 0 at s = p/(p-1) on a coarse grid (consistency, not a proof)
for p in [mpf(3) / 2, mpf(17) / 10]:
    s = p / (p - 1)
    m = min(Phi(p, s, mpf(i) / 20, pi * j / 20) for i in range(0, 20) for j in range(0, 21))
    ok(m >= -mpf(10) ** -40, "p=%s s=p/(p-1): grid min Phi = %s >= 0" % (nstr(p, 4), nstr(m, 5)))

print("HP_ALL_PASS (%d checks)" % N)
