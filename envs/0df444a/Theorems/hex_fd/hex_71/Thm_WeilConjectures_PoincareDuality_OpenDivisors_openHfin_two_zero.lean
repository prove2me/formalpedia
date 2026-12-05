-- Prove2me | Theorems.hex_fd.hex_71.Thm_WeilConjectures_PoincareDuality_OpenDivisors_openHfin_two_zero
-- name    : WeilConjectures.PoincareDuality.OpenDivisors.openHfin_two_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:09.770142+00:00
-- url     : https://prove2.me/theorems/fd71e32f-90c5-5256-b1cb-aee7c424840b
-- title:
--   H² of an open curve vanishes
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. If $U$ and $Z$ are nonempty, $H^2(U,\Lambda_\nu)=0$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé IX (M. Artin), Corollaire 5.7, p. 28 (PDF p. 35): the cohomology of a curve over a separably closed field with ℓ-torsion coefficients vanishes in degrees > 2, and in degrees > 1 if the curve is affine. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]
include c

theorem WeilConjectures.PoincareDuality.OpenDivisors.openHfin_two_zero [Nonempty (openCompl i).toScheme] [Nonempty Z]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Subsingleton (Hfin ℓ (openCompl i).toScheme ν 2) := by sorry
