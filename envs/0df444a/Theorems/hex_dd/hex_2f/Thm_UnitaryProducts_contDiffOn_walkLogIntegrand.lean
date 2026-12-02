-- Prove2me | Theorems.hex_dd.hex_2f.Thm_UnitaryProducts_contDiffOn_walkLogIntegrand
-- name    : UnitaryProducts.contDiffOn_walkLogIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:23:08.84119+00:00
-- url     : https://prove2.me/theorems/dd2ffa4b-2bdf-5f8a-a27c-26f1df199ddb
-- title:
--   Unitary Products: cont Diff On walk Log Integrand
-- statement:
--   Lemma A.2(ii): the logarithm integrand is jointly `C²` in the path
--   and chord parameters, so compact integration preserves the path regularity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L145-L152
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L145-L152

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem UnitaryProducts.contDiffOn_walkLogIntegrand {V : ℝ → A} {S : Set ℝ}
    (hV : ContDiffOn ℝ 2 V S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (V p.1 - 1) * walkLogResolvent (V p.1) p.2)
      (S ×ˢ Icc (0 : ℝ) 1) := by sorry
