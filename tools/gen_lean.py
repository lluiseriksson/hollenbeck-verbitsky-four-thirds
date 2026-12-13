"""Write lean/YM290.lean (hand-written core + generated witness certificates)."""
import json
from fractions import Fraction as Fr

C = json.load(open('lean/witness_certs.json'))
head = r'''/-
  YM-290 Lean layer (Lean 4.36.0, Init only, no Mathlib, no imports).

  The Hollenbeck-Verbitsky conjecture fails for every 4/3 < p < 2.

  What is kernel checked here (exact integer arithmetic, `decide`):
  (1) the exact value Q(3/2) = -3/32 of the quartic coefficient of Lemma 4.1, computed
      from its defining formula Q = b - a^2/(4A) with k = 3/4, C^2 = 1/4, S^2 = 3/4;
  (2) exact arithmetic in Q(sqrt 2) at p = 4/3 (u = 1/3, c = -sqrt2/2, v = 3 sqrt2/2):
      F = 3(1+c)u^2 - c(1-c)u - c^2 = 0, g = F/u^2 = 0 and D/u = sqrt2 - 1, whose
      positivity reduces to the integer inequality 2 * 1^2 > 1^2;
  (3) the polynomial identities behind Lemma 4.1 (proof by reflection on integer
      coefficient lists): 96 X^3 b / k = (2X - 1)(X - 1), assembled from the four
      Taylor contributions, and c D + 3(1+c) u^2 = F;
  (4) for each of the 14 certified witnesses (p, s, r, t): 4/3 < p < 2,
      s > p/(p-1), and the outward rounded Arb enclosures (denominator 10^40) of the
      three terms K, L, E of Phi satisfy K_hi - L_lo - E_lo < 0.
  Transcendental values (cos, tan, real powers) are produced by Arb in layer (a);
  Lean re-checks the rational arithmetic that combines them.
-/

namespace YM290

/-! ## Exact rationals: integer numerator, positive natural denominator -/

structure QQ where
  num : Int
  den : Nat
  deriving Repr

def QQ.add (a b : QQ) : QQ := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def QQ.mul (a b : QQ) : QQ := ⟨a.num * b.num, a.den * b.den⟩
def QQ.neg (a : QQ) : QQ := ⟨-a.num, a.den⟩
def QQ.sub (a b : QQ) : QQ := a.add b.neg
/-- Inverse of a rational with nonzero numerator. -/
def QQ.inv (a : QQ) : QQ :=
  if a.num < 0 then ⟨-(a.den : Int), a.num.natAbs⟩ else ⟨(a.den : Int), a.num.natAbs⟩
def QQ.div (a b : QQ) : QQ := a.mul b.inv
def QQ.eqv (a b : QQ) : Prop := a.num * b.den = b.num * a.den
def QQ.lt (a b : QQ) : Prop := a.num * b.den < b.num * a.den
instance (a b : QQ) : Decidable (QQ.eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : QQ) : Decidable (QQ.lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
def qq (n : Int) (d : Nat) : QQ := ⟨n, d⟩
def QQ.ofInt (n : Int) : QQ := ⟨n, 1⟩

/-! ## (1) Q(3/2) = -3/32 from the defining formulas -/

section ThreeHalves
def k32 : QQ := qq 3 4
def X32 : QQ := qq 1 4                       -- C^2 = cos^2(pi/3)
def S2_32 : QQ := (QQ.ofInt 1).sub X32       -- S^2 = 1 - C^2
def c1_32 : QQ := ((QQ.ofInt 2).mul X32).sub (QQ.ofInt 1)   -- cos(pi/p) = 2C^2 - 1
def D32 : QQ := (((QQ.ofInt 2).mul (k32.sub (QQ.ofInt 1))).mul S2_32).sub c1_32
def A32 : QQ := (k32.div ((QQ.ofInt 4).mul X32)).mul D32
def X3 : QQ := (X32.mul X32).mul X32
def a2_32 : QQ :=
  ((((k32.mul k32).mul (k32.sub (QQ.ofInt 1))).mul (k32.sub (QQ.ofInt 1))).mul S2_32).div
    ((QQ.ofInt 16).mul X3)
def b32 : QQ := (((k32.mul c1_32).mul S2_32).neg).div ((QQ.ofInt 96).mul X3)
def Q32 : QQ := b32.sub (a2_32.div ((QQ.ofInt 4).mul A32))
/-- The factored closed form of Lemma 4.1. -/
def Qfac32 : QQ :=
  ((((k32.mul S2_32).neg).div ((QQ.ofInt 16).mul (X32.mul X32)))).mul
    ((c1_32.div ((QQ.ofInt 6).mul X32)).add
      (((k32.sub (QQ.ofInt 1)).mul (k32.sub (QQ.ofInt 1))).div D32))

theorem D_three_halves : QQ.eqv D32 (qq 1 8) := by decide
theorem A_three_halves : QQ.eqv A32 (qq 3 32) := by decide
theorem b_three_halves : QQ.eqv b32 (qq 3 16) := by decide
theorem a2_three_halves : QQ.eqv a2_32 (qq 27 256) := by decide
theorem Q_three_halves : QQ.eqv Q32 (qq (-3) 32) := by decide
theorem Q_three_halves_factored : QQ.eqv Qfac32 (qq (-3) 32) := by decide
theorem Q_three_halves_neg : QQ.lt Q32 (QQ.ofInt 0) := by decide
end ThreeHalves

/-! ## (2) Exact arithmetic in Q(sqrt 2) at p = 4/3 -/

/-- a + b sqrt 2 with rational a, b. -/
structure R2 where
  a : QQ
  b : QQ

def R2.add (x y : R2) : R2 := ⟨x.a.add y.a, x.b.add y.b⟩
def R2.neg (x : R2) : R2 := ⟨x.a.neg, x.b.neg⟩
def R2.sub (x y : R2) : R2 := x.add y.neg
def R2.mul (x y : R2) : R2 :=
  ⟨(x.a.mul y.a).add ((QQ.ofInt 2).mul (x.b.mul y.b)), (x.a.mul y.b).add (x.b.mul y.a)⟩
def R2.ofQ (q : QQ) : R2 := ⟨q, QQ.ofInt 0⟩
def R2.isZero (x : R2) : Prop := QQ.eqv x.a (QQ.ofInt 0) ∧ QQ.eqv x.b (QQ.ofInt 0)
instance (x : R2) : Decidable (R2.isZero x) := by unfold R2.isZero; exact instDecidableAnd

section FourThirds
def u43 : R2 := R2.ofQ (qq 1 3)
def c43 : R2 := ⟨QQ.ofInt 0, qq (-1) 2⟩     -- cos(3 pi/4) = -sqrt2/2
def v43 : R2 := ⟨QQ.ofInt 0, qq 3 2⟩        -- v = -c/u = 3 sqrt2/2
def one : R2 := R2.ofQ (QQ.ofInt 1)
def three : R2 := R2.ofQ (QQ.ofInt 3)

theorem v_def_43 : R2.isZero ((u43.mul v43).add c43) := by decide
def F43 : R2 :=
  (((three.mul (one.add c43)).mul (u43.mul u43)).sub ((c43.mul (one.sub c43)).mul u43)).sub
    (c43.mul c43)
theorem F_four_thirds_zero : R2.isZero F43 := by decide
def g43 : R2 :=
  ((three.mul (one.sub (u43.mul v43))).add (v43.mul (one.add (u43.mul v43)))).sub (v43.mul v43)
theorem g_four_thirds_zero : R2.isZero g43 := by decide
def Dov43 : R2 := (v43.sub one).sub (u43.mul v43)
/-- D/u = -1 + 1 * sqrt 2 at p = 4/3. -/
theorem D_over_u_four_thirds : R2.isZero (Dov43.sub ⟨QQ.ofInt (-1), QQ.ofInt 1⟩) := by decide
/-- Positivity of -1 + sqrt 2: since sqrt2 > 0 this is 2 * 1^2 > (-1)^2. -/
theorem sqrt2_gt_one_int : (2 : Int) * 1 * 1 > (-1) * (-1) := by decide
end FourThirds

/-! ## (3) Polynomial identities by reflection on coefficient lists -/

/-- Univariate integer polynomials, coefficient of X^i at position i. -/
def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def pscale (c : Int) : List Int → List Int := List.map (fun a => c * a)
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)
def dropZeros : List Int → List Int
  | [] => []
  | a :: p => if a = 0 then dropZeros p else a :: p
def rev : List Int → List Int → List Int
  | [], acc => acc
  | a :: p, acc => rev p (a :: acc)
def trim (p : List Int) : List Int := rev (dropZeros (rev p [])) []

/-- Bivariate polynomials in (k, X): list over powers of k of polynomials in X. -/
def badd : List (List Int) → List (List Int) → List (List Int)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => padd a b :: badd p q
def bscale (c : List Int) : List (List Int) → List (List Int) := List.map (fun a => pmul c a)
def bmul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | a :: p, q => badd (bscale a q) ([] :: bmul p q)
def dropEmpty : List (List Int) → List (List Int)
  | [] => []
  | [] :: p => dropEmpty p
  | (a :: q) :: p => (a :: q) :: p
def rev2 : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc
  | a :: p, acc => rev2 p (a :: acc)
def btrim (p : List (List Int)) : List (List Int) := rev2 (dropEmpty (rev2 (p.map trim) [])) []
/-- Structural Boolean equality of integer lists and of lists of integer lists. -/
def leq : List Int → List Int → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: p, b :: q => decide (a = b) && leq p q
def lleq : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: p, b :: q => leq a b && lleq p q

/-- (2X - 1)(X - 1) = 2X^2 - 3X + 1. -/
theorem b_numerator_factor : pmul [-1, 2] [-1, 1] = [1, -3, 2] := by decide

/-- 96 X^3 b, assembled from the four Taylor contributions of Lemma 4.1,
    k/(12 u0) * 96X^3 = 2kX^2, k(k-1)/(2u0^2) * 96X^3 = 3k(k-1)X,
    -(p s)^2/128 * 96X^3 = -3k^2 X, p s^3/192 * 96X^3 = k  (u0 = 4X, p = 2k, s = 1/X),
    equals k (2X - 1)(X - 1). Polynomials in (k, X), outer index = power of k. -/
def kpoly : List (List Int) := [[], [1]]
def lhs96 : List (List Int) :=
  badd (badd (badd [[], [0, 0, 2]] [[], [0, -3], [0, 3]]) [[], [], [0, -3]]) [[], [1]]
def rhs96 : List (List Int) := bmul kpoly [pmul [-1, 2] [-1, 1]]
theorem b_coefficient_assembly : lleq (btrim lhs96) (btrim rhs96) = true := by decide

/-- c D + 3(1+c)u^2 = F with D = -u(1-c) - c, as polynomials in (c, u): outer index = power
    of c, inner = power of u. -/
def cD_plus : List (List Int) :=
  badd (bmul [[], [1]] (badd (bmul [[0, -1]] [[1], [-1]]) [[], [-1]])) (bmul [[0, 0, 3]] [[1], [1]])
def Fpoly : List (List Int) :=
  badd (badd (bmul [[0, 0, 3]] [[1], [1]]) (bmul [[0, -1]] (bmul [[], [1]] [[1], [-1]]))) [[], [], [-1]]
theorem cD_identity : lleq (btrim cD_plus) (btrim Fpoly) = true := by decide

/-! ## (4) Witness certificates (generated by tools/gen_lean.py) -/

def DEN : Nat := 10 ^ 40
'''
body = []
for i, w in enumerate(C):
    p, s = Fr(w["p"]), Fr(w["s"])
    Klo, Khi = w["K"]; Llo, Lhi = w["L"]; Elo, Ehi = w["E"]
    body.append(f'''/-- Witness {i}: p = {w["p"]}, s = {w["s"]}, r = {w["r"]}, t = {w["t"]}. -/
theorem witness_{i} :
    QQ.lt (qq 4 3) (qq {p.numerator} {p.denominator}) ∧ QQ.lt (qq {p.numerator} {p.denominator}) (QQ.ofInt 2) ∧
    QQ.lt (qq {p.numerator} {p.numerator - p.denominator}) (qq {s.numerator} {s.denominator}) ∧
    ({Klo} : Int) ≤ {Khi} ∧ ({Llo} : Int) ≤ {Lhi} ∧ ({Elo} : Int) ≤ {Ehi} ∧
    ({Khi} : Int) - {Llo} - {Elo} < 0 := by decide
''')
open('lean/YM290.lean', 'w').write(head + "\n".join(body) + "\nend YM290\n")
names = ["D_three_halves", "A_three_halves", "b_three_halves", "a2_three_halves", "Q_three_halves",
         "Q_three_halves_factored", "Q_three_halves_neg", "v_def_43", "F_four_thirds_zero",
         "g_four_thirds_zero", "D_over_u_four_thirds", "sqrt2_gt_one_int", "b_numerator_factor",
         "b_coefficient_assembly", "cD_identity"] + [f"witness_{i}" for i in range(len(C))]
open('lean/axioms_check.lean.in', 'w').write("".join(f"#print axioms YM290.{n}\n" for n in names))
print(len(names), "theorems")
