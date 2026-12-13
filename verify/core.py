"""Exact rational and Arb ball primitives for YM-290 (zero floating point).

Notation (paper, Section 1).  For 1 < p <= 2 and s > 0:
    c_p   = (2 cos(pi/(2p)))^(-p),      tau_p = tan(pi/(2p)),    rho = p/2,
    Phi_{p,s}(r,t) = c_p (1 + r^2 + 2 r cos t)^(p/2) - ((1 + r^s)/2)^(p/s)
                     - tau_p r^(p/2) cos(p t / 2),       r >= 0, |t| <= pi.
Theorem A: the Hollenbeck-Verbitsky inequality with the conjectured constant
2^(1/s)/(2 cos(pi/(2p))) holds iff Phi_{p,s} >= 0 on [0,1] x [0,pi].

All inputs are Python Fractions (or decimal strings); every transcendental is an
Arb ball from python-flint.  No float literal and no float() call appears here.
"""
from fractions import Fraction
from flint import arb, arb_series, fmpq, ctx

ctx.prec = 256


def A(x):
    """Exact Arb ball of a rational given as Fraction, int or 'a/b' string
    (an arb is passed through unchanged)."""
    if isinstance(x, arb):
        return x
    q = Fraction(x)
    return arb(fmpq(q.numerator, q.denominator))


PI = arb.pi()


def consts(p):
    p = A(p)
    C = (PI / (2 * p)).cos()
    S = (PI / (2 * p)).sin()
    return p, C, S


def c_p(p):
    p_, C, _ = consts(p)
    return (2 * C) ** (-p_)


def tau_p(p):
    _, C, S = consts(p)
    return S / C


def sec2(p):
    _, C, _ = consts(p)
    return 1 / (C * C)


def Phi(p, s, r, t):
    """Arb enclosure of Phi_{p,s}(r,t) for rational p, s, r, t (0 < r)."""
    p_, s_, r_, t_ = A(p), A(s), A(r), A(t)
    K = c_p(p) * (1 + r_ * r_ + 2 * r_ * t_.cos()) ** (p_ / 2)
    L = ((1 + r_ ** s_) / 2) ** (p_ / s_)
    E = tau_p(p) * r_ ** (p_ / 2) * (p_ * t_ / 2).cos()
    return K - L - E


def Phi_terms(p, s, r, t):
    p_, s_, r_, t_ = A(p), A(s), A(r), A(t)
    K = c_p(p) * (1 + r_ * r_ + 2 * r_ * t_.cos()) ** (p_ / 2)
    L = ((1 + r_ ** s_) / 2) ** (p_ / s_)
    E = tau_p(p) * r_ ** (p_ / 2) * (p_ * t_ / 2).cos()
    return K, L, E


# ---------------------------------------------------------------- Taylor data
def closed_form_coeffs(p):
    """Closed forms (Lemma 4.1) of the coefficients of
       Psi(y, pi/p + delta) = A delta^2 + a y^2 delta + b y^4 + ...
    at s = sec^2(pi/(2p)), and Q = b - a^2/(4A)."""
    p_, C, S = consts(p)
    k = p_ / 2
    c1 = 2 * C * C - 1                      # cos(pi/p)
    D = 2 * (k - 1) * S * S - c1
    Acoef = k / (4 * C * C) * D
    acoef = -k * (k - 1) * S / (4 * C ** 3)
    bcoef = -k * c1 * S * S / (96 * C ** 6)
    Q = -k * S * S / (16 * C ** 4) * (c1 / (6 * C * C) + (k - 1) ** 2 / D)
    return Acoef, acoef, bcoef, Q, D


def series_coeffs(p, lam, s=None, n=7):
    """Coefficients of eps -> Psi(eps, pi/p + lam*eps^2) as Arb balls, where
       Psi(y,t) = c_p (2 cosh y + 2 cos t)^(p/2) - cosh(s y/2)^(p/s) - tau_p cos(p t/2)
    (this is r^(-p/2) Phi(r,t) with r = e^(-y)).  Default s = sec^2(pi/(2p))."""
    old = ctx.cap
    ctx.cap = n
    try:
        p_ = A(p)
        s_ = sec2(p) if s is None else A(s)
        e = arb_series([0, 1])
        d = arb_series([0, 0, A(lam)])
        t0 = PI / p_
        cosh_y = (e.exp() + (-e).exp()) / 2
        cos_t = (arb_series([t0]) + d).cos()
        base = 2 * cosh_y + 2 * cos_t
        K = c_p(p) * ((p_ / 2) * base.log()).exp()
        ch = ((s_ * e / 2).exp() + (-(s_ * e / 2)).exp()) / 2
        L = ((p_ / s_) * ch.log()).exp()
        E = tau_p(p) * ((p_ / 2) * (arb_series([t0]) + d)).cos()
        return (K - L - E).coeffs()
    finally:
        ctx.cap = old


# ---------------------------------------------------------- sign of Q on (4/3,2)
def v_of_u(u):
    """v(u) = sin(a)/u with a = pi u / (2(1-u)); entire in u, evaluated via sinc."""
    a = PI * u / (2 * (1 - u))
    return PI / (2 * (1 - u)) * a.sinc()


def g_of_u(u):
    """g(u) = F/u^2 = 3(1 - u v) + v(1 + u v) - v^2, u = 1 - p/2."""
    v = v_of_u(u)
    return 3 * (1 - u * v) + v * (1 + u * v) - v * v


def dpos_of_u(u):
    """D/u = v - 1 - u v   (D > 0 iff this is > 0)."""
    v = v_of_u(u)
    return v - 1 - u * v


def gprime_of_u(u):
    """Derivative of g(u) for u bounded away from 0 (explicit formula)."""
    a = PI * u / (2 * (1 - u))
    ap = PI / (2 * (1 - u) ** 2)
    v = a.sin() / u
    vp = (u * ap * a.cos() - a.sin()) / (u * u)
    return -3 * v - 3 * u * vp + vp + v * v + 2 * u * v * vp - 2 * v * vp


def ball(lo, hi):
    """Arb ball containing the rational interval [lo, hi]."""
    return A(lo).union(A(hi))


def upper(x):
    return x.upper()


def lower(x):
    return x.lower()
