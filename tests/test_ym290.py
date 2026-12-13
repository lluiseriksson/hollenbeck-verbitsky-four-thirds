"""YM-290 layer (c): pytest with adversarial negative controls (run with -W error)."""
import json
import os
import subprocess
import sys
from fractions import Fraction as Fr

import pytest
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read_text(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()
sys.path.insert(0, os.path.join(ROOT, "verify"))
import core  # noqa: E402
from core import A  # noqa: E402


# ---------------------------------------------------------------- symbolic Lemma 4.1
def symbolic_coeffs():
    """Exact symbolic Taylor coefficients of Psi at (0, pi/p), s = sec^2(pi/2p),
    with C = cos(pi/2p) kept as a symbol (S^2 = 1 - C^2, cos(pi/p) = 2C^2 - 1)."""
    y, d, k, C, S = sp.symbols("y delta k C S", positive=True)
    # 2 cosh y + 2 cos(pi/p + delta), expanded: cos(pi/p+d) = cos(pi/p)cos d - sin(pi/p) sin d
    cpp, spp = 2 * C ** 2 - 1, 2 * S * C
    base = 2 * sp.cosh(y) + 2 * (cpp * sp.cos(d) - spp * sp.sin(d))
    u0 = 4 * C ** 2
    s = 1 / C ** 2
    # c_p base^k = (base/u0)^k since c_p u0^k = 1
    K = sp.exp(k * sp.log(base / u0))
    L = sp.exp((2 * k / s) * sp.log(sp.cosh(s * y / 2)))
    E = (S / C) * (-sp.sin(k * d))  # tau cos(k(pi/p + d)) = tau cos(pi/2 + k d) = -tau sin(k d)
    Psi = K - L - E
    eps, lam = sp.symbols("eps lam")
    ser = sp.series(Psi.subs({y: eps, d: lam * eps ** 2}), eps, 0, 6).removeO()
    ser = sp.expand(ser.subs(S ** 2, 1 - C ** 2))
    c4 = sp.simplify(ser.coeff(eps, 4).subs(S ** 2, 1 - C ** 2))
    c2 = sp.simplify(ser.coeff(eps, 2))
    return c2, c4, k, C, S, lam


@pytest.fixture(scope="module")
def sym():
    return symbolic_coeffs()


def test_symbolic_y2_coefficient_vanishes(sym):
    c2 = sym[0]
    assert sp.simplify(c2) == 0


def test_symbolic_quartic_matches_closed_form(sym):
    c2, c4, k, C, S, lam = sym
    c1 = 2 * C ** 2 - 1
    D = 2 * (k - 1) * S ** 2 - c1
    Acoef = k / (4 * C ** 2) * D
    acoef = -k * (k - 1) * S / (4 * C ** 3)
    bcoef = -k * c1 * S ** 2 / (96 * C ** 6)
    diff = sp.expand(c4 - (Acoef * lam ** 2 + acoef * lam + bcoef))
    diff = sp.simplify(sp.expand(diff).subs(S ** 2, 1 - C ** 2).subs(S ** 3, S * (1 - C ** 2)))
    assert sp.simplify(diff) == 0


def test_symbolic_Q_factorization():
    k, X = sp.symbols("k X", positive=True)
    S2, c1 = 1 - X, 2 * X - 1
    D = 2 * (k - 1) * S2 - c1
    A_ = k / (4 * X) * D
    a2 = k ** 2 * (k - 1) ** 2 * S2 / (16 * X ** 3)
    b_ = -k * c1 * S2 / (96 * X ** 3)
    Q = -k * S2 / (16 * X ** 2) * (c1 / (6 * X) + (k - 1) ** 2 / D)
    assert sp.simplify(b_ - a2 / (4 * A_) - Q) == 0
    u, c = sp.symbols("u c")
    F = 3 * (1 + c) * u ** 2 - c * (1 - c) * u - c ** 2
    assert sp.expand(c * (-u * (1 - c) - c) + 3 * (1 + c) * u ** 2 - F) == 0


def test_Q_vanishes_exactly_at_four_thirds():
    u, c = sp.Rational(1, 3), -sp.sqrt(2) / 2
    F = 3 * (1 + c) * u ** 2 - c * (1 - c) * u - c ** 2
    assert sp.simplify(F) == 0


# ---------------------------------------------------------------- numerics through core
@pytest.mark.parametrize("ps", ["7/5", "3/2", "17/10", "19/10"])
def test_Q_negative_above_four_thirds(ps):
    assert core.closed_form_coeffs(Fr(ps))[3] < 0


@pytest.mark.parametrize("ps", ["11/10", "6/5", "13/10"])
def test_negative_control_Q_positive_below_four_thirds(ps):
    # adversarial control: the sign must flip below 4/3 (Melentijevic's proven range)
    assert core.closed_form_coeffs(Fr(ps))[3] > 0


def test_negative_control_perturbed_closed_form_is_detected():
    p = Fr(3, 2)
    Ac, ac, bc, Qc, Dc = core.closed_form_coeffs(p)
    co = core.series_coeffs(p, 1)
    assert co[4].overlaps(Ac + ac + bc)
    assert not co[4].overlaps(Ac + ac + bc * A(Fr(101, 100)))   # 1% error in b is caught


def test_witnesses_certified_and_inside_open_range():
    W = json.loads(read_text(os.path.join(ROOT, "verify", "witnesses.json")))
    assert len(W) == 14
    for w in W:
        p, s = Fr(w["p"]), Fr(w["s"])
        assert p / (p - 1) < s and A(s) < core.sec2(p)
        assert core.Phi(p, s, Fr(w["r"]), Fr(w["t"])) < 0


def test_negative_control_witness_fails_at_lower_s():
    # at s = p/(p-1) (Jaguzovic's proven range) the same points must NOT be negative
    W = json.loads(read_text(os.path.join(ROOT, "verify", "witnesses.json")))
    for w in W:
        p = Fr(w["p"])
        assert core.Phi(p, p / (p - 1), Fr(w["r"]), Fr(w["t"])) > 0


def test_negative_control_bad_witness_rejected():
    assert not (core.Phi(Fr(3, 2), Fr(39, 10), Fr(1, 2), Fr(1, 2)) < 0)


def test_monotone_in_s():
    p, r, t = Fr(17, 10), Fr(3, 10), Fr(0)
    vals = [core.Phi(p, Fr(s, 100), r, t) for s in range(240, 276, 5)]
    assert all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))


def test_g_positive_on_open_interval_samples():
    for j in range(1, 33):
        assert core.g_of_u(A(Fr(j, 100))) > 0


def test_threshold_brackets_p_three_halves():
    # s*(3/2) in (3.9573, 3.9575): negativity at 3.9575 is certified at a rational point
    p = Fr(3, 2)
    assert core.Phi(p, Fr(39575, 10000), Fr(61191, 100000), Fr(176932, 100000)) < 0
    assert core.Phi(p, Fr(39570, 10000), Fr(61191, 100000), Fr(176932, 100000)) > 0


def test_layer_a_script_passes():
    out = subprocess.run([sys.executable, os.path.join(ROOT, "verify", "verify_zero_float.py")],
                         capture_output=True, text=True, check=True).stdout
    assert "ALL_PASS" in out and "AST (0, 0, 0)" in out
