-- Prove2me | Theorems.hex_e0.hex_e9.Thm_WeilConjectures_Etale_succIso_inv_line_eq_rename
-- name    : WeilConjectures.Etale.succIso_inv_line_eq_rename
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:23.364877+00:00
-- url     : https://prove2.me/theorems/e0e91517-0254-5858-b27e-07a87df32726
-- title:
--   The projection of $\mathbb A^{n+1}_A$ forgetting the first coordinate
-- statement:
--   For a commutative ring $A$ and $n\in\mathbb N$, the inverse of the identification $\mathbb A^{n+1}_A\cong\mathbb A^1_{A[x_1,\dots,x_n]}$ (`relativePolynomialSuccIso`) followed by the structure map of $\mathbb A^1\subset\mathbb P^1$ over $A[x_1,\dots,x_n]$ equals $\operatorname{Spec}$ of the inclusion $A[x_1,\dots,x_n]\to A[x_0,\dots,x_n]$ (renaming by $j\mapsto j+1$).
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization (renaming of polynomial variables). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialSuccIso)

theorem WeilConjectures.Etale.succIso_inv_line_eq_rename (A : Type) [CommRing A] (n : ℕ) :
    (relativePolynomialSuccIso A n).inv ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succ : Fin n → Fin (n + 1))).toRingHom) := by sorry
