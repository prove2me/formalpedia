-- Prove2me | Theorems.hex_dc.hex_c3.Thm_WeilConjectures_PoincareDuality_AffineCurve_subsingleton_Hfin_of_integral
-- name    : WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_of_integral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:09.507277+00:00
-- url     : https://prove2.me/theorems/dcc35772-e8b4-5750-96b3-29873964b999
-- title:
--   Cohomology of an integral affine curve vanishes in degree at least 2
-- statement:
--   For a smooth integral affine curve $U$ over an algebraically closed field $k$, a prime $\ell\neq\operatorname{char}k$ and $v\ge2$, $H^v(U,\mathbb Z/\ell^{\nu+1})=0$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé IX (M. Artin), Corollaire 5.7, p. 28 (PDF p. 35): the cohomology of a curve over a separably closed field with ℓ-torsion coefficients vanishes in degrees > 2, and in degrees > 1 if the curve is affine. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] {U : Scheme.{0}} [IsIntegral U] [IsAffine U]
  (d : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
include d

theorem WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_of_integral (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (ν v : ℕ)
    (hv : 2 ≤ v) : Subsingleton (Hfin ℓ U ν v) := by sorry
