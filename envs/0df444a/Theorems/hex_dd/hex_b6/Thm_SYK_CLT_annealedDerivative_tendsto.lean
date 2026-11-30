-- Prove2me | Theorems.hex_dd.hex_b6.Thm_SYK_CLT_annealedDerivative_tendsto
-- name    : SYK.CLT.annealedDerivative_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:53.045141+00:00
-- url     : https://prove2.me/theorems/ddb65834-0182-5cea-8571-af3472659fe8
-- title:
--   CLT: annealed Derivative tendsto
-- statement:
--   Convergence of the normalized beta derivative from the proposition.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L286-L290
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L286-L290

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty

theorem SYK.CLT.annealedDerivative_tendsto {q : ℕ} {S : Setting q}
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (fun n ↦ deriv (fun b ↦ Real.log (S.meanZ b n)) β / (S.N n : ℝ))
      atTop (𝓝 (deriv hFE.ℓ β)) := by sorry
