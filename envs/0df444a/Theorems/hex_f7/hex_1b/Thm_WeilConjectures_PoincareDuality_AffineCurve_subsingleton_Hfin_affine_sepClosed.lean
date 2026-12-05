-- Prove2me | Theorems.hex_f7.hex_1b.Thm_WeilConjectures_PoincareDuality_AffineCurve_subsingleton_Hfin_affine_sepClosed
-- name    : WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_sepClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:08.388832+00:00
-- url     : https://prove2.me/theorems/f71b22bb-4287-5175-9bf5-bb8be0ba516e
-- title:
--   Cohomology of a smooth affine curve over a separably closed field
-- statement:
--   For a smooth affine curve $Y$ over a separably closed field $\kappa$, $\ell$ invertible in $\kappa$ and $v\ge2$, $H^v(Y,\mathbb Z/\ell^{\nu+1})=0$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé IX (M. Artin), Corollaire 5.7, p. 28 (PDF p. 35): the cohomology of a curve over a separably closed field with ℓ-torsion coefficients vanishes in degrees > 2, and in degrees > 1 if the curve is affine. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

theorem WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_sepClosed {κ : Type} [Field κ] [IsSepClosed κ] {Y : Scheme.{0}}
    [IsAffine Y] (c : Y ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] (hℓ : (ℓ : κ) ≠ 0)
    (v : ℕ) (hv : 2 ≤ v) : Subsingleton (Hfin ℓ Y ν v) := by sorry
