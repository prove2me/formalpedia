-- Prove2me | Theorems.hex_e0.hex_e8.Thm_Sublemma_MO_mo_324640
-- name    : Sublemma.MO.mo_324640
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:02.773411+00:00
-- url     : https://prove2.me/theorems/e0e8b8bb-4d19-5f0d-89c4-b43ea6410390
-- title:
--   The Hessian and catalecticant of a binary quartic
-- statement:
--   Let $f=ax^4+bx^3y+cx^2y^2+dxy^3+ey^4$ over a field of characteristic zero. Form the $3\times3$ Hankel matrix with successive antidiagonals $a,b/4,c/6,d/4,e$. Let $M_{ij}$ be its unsigned minor deleting row $i$ and column $j$, indexed from zero. Write $H=(8ac-3b^2)x^4+4(6ad-bc)x^3y+2(24ae+3bd-2c^2)x^2y^2+4(6be-cd)xy^3+(8ce-3d^2)y^4$. Show that $H$ and $(f_{xx}f_{yy}-f_{xy}^2)/3$ both equal $48\sum_{i,j=0}^2 M_{ij}y^{4-i-j}x^{i+j}$.
-- source:
--   https://mathoverflow.net/questions/324640

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

set_option autoImplicit false

open MvPolynomial

noncomputable def quartic {K : Type*} [Field K] (a b c d e : K) : MvPolynomial (Fin 2) K :=
  C a * X 0 ^ 4 + C b * X 0 ^ 3 * X 1 + C c * X 0 ^ 2 * X 1 ^ 2 + C d * X 0 * X 1 ^ 3 +
    C e * X 1 ^ 4

noncomputable def hessDet {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2

def explicitH {K : Type*} [Field K] (a b c d e x y : K) : K :=
  x ^ 4 * (8 * a * c - 3 * b ^ 2) - 2 * x ^ 2 * y ^ 2 * (-24 * a * e - 3 * b * d + 2 * c ^ 2)
    - 4 * x ^ 3 * y * (b * c - 6 * a * d) - 4 * x * y ^ 3 * (c * d - 6 * b * e)
    - y ^ 4 * (3 * d ^ 2 - 8 * c * e)

def cat {K : Type*} [Field K] (a b c d e : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a, b / 4, c / 6; b / 4, c / 6, d / 4; c / 6, d / 4, e]

def minorMatrix {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (A.submatrix i.succAbove j.succAbove).det

def gM {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K) (x y : K) : K :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * y ^ (4 - (i : ℕ) - (j : ℕ)) * x ^ ((i : ℕ) + (j : ℕ))

namespace Sublemma.MO
theorem mo_324640 : ∀ (K : Type) [Field K] [CharZero K] (a b c d e x y : K),
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y ∧
    (1 / 3 : K) * eval ![x, y] (hessDet (quartic a b c d e)) =
      48 * gM (minorMatrix (cat a b c d e)) x y := by sorry
end Sublemma.MO
