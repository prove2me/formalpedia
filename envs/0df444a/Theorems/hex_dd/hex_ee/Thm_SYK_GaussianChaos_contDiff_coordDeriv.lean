-- Prove2me | Theorems.hex_dd.hex_ee.Thm_SYK_GaussianChaos_contDiff_coordDeriv
-- name    : SYK.GaussianChaos.contDiff_coordDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:49.678139+00:00
-- url     : https://prove2.me/theorems/ddee9e29-77a2-5c2a-9c05-bb8b76690226
-- title:
--   Gaussian Chaos: cont Diff coord Deriv
-- statement:
--   Coordinate differentiation preserves smoothness of every finite order.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L223-L230
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L223-L230

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.contDiff_coordDeriv (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (coordDeriv i f) := by sorry
