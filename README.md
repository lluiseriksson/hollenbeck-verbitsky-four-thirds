# The Hollenbeck and Verbitsky conjecture fails for every 4/3 < p < 2

Let `P+` be the Riesz projection on `L^p(T)` and `P- = I - P+`. Hollenbeck and Verbitsky
(Oper. Theory Adv. Appl. 202, 2010) conjectured that for `1 < p < 2` and
`0 < s < sec^2(pi/(2p))` the best constant in

    || (|P+ f|^s + |P- f|^s)^(1/s) ||_p  <=  A_{p,s} ||f||_p

is `A_{p,s} = 2^(1/s) / (2 cos(pi/(2p)))`. This was proved for `1 < p <= 4/3` (Melentijevic,
Math. Ann.) and for `4/3 < p < 2`, `s <= p/(p-1)` (Jaguzovic, arXiv:2408.17093).

**Results** (paper: `paper/main.pdf`).

* **Theorem A (characterization).** For `1 < p <= 2` the conjectured inequality holds if and
  only if the explicit two-variable inequality `Phi_{p,s}(r,t) >= 0` holds on `[0,1] x [0,pi]`.
  The proof uses Poletsky's disc envelope theorem, the symmetries of the problem and a
  Sturm comparison argument for trigonometrically convex functions.
* **Theorem B (disproof).** For every `p in (4/3, 2)` the conjecture fails for all `s` in a
  left neighbourhood of `sec^2(pi/(2p))`. The quartic Taylor coefficient `Q(p)` at the
  touching point vanishes exactly at `p = 4/3` and is negative on `(4/3, 2)`; `Q(3/2) = -3/32`.
* **Theorem C (exact range).** For `4/3 < p < 2` there is `s*(p)` with
  `p/(p-1) <= s*(p) < sec^2(pi/(2p))` such that the conjectured constant is correct iff
  `s <= s*(p)`. Example: `s*(3/2) = 3.95735...` (Table 1 gives 14 certified counterexamples).

## Verification layers

Run everything with `./run_all.sh` (prints `RUN_ALL_PASS`).

| Layer | File | Content |
|---|---|---|
| (a) | `verify/verify_zero_float.py` | exact rationals, exact `Q(sqrt 2)`, Arb balls; AST audit `(0, 0, 0)` (no float literals, no `float()`, no other imports) |
| (b) | `verify/hp_check.py` | independent 50 digit mpmath cross-check |
| (c) | `tests/` | `pytest -W error`, SymPy derivation of the Taylor coefficients, negative controls |
| (d) | `lean/YM290.lean` | Lean 4.36.0, no imports, 29 theorems, no axioms at all (audit via `#print axioms`) |
| (e) | `paper/main.tex` | LaTeX, zero warnings, no dashes |

`tools/` contains the (float based, untrusted) generators of the witness points and of the
Lean certificates; their outputs are re-certified by layers (a), (b) and (d).

License: MIT.
