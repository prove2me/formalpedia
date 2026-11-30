-- Prove2me | Theorems.hex_fa.hex_d5.Thm_integrable_ciSup_of_fintype
-- name    : integrable_ciSup_of_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:45.790508+00:00
-- url     : https://prove2.me/theorems/fad5402c-d351-5530-a8ea-ff23589aa2eb
-- title:
--   integrable ci Sup of fintype: integrable ci Sup of fintype
-- statement:
--   A finite supremum of integrable real-valued functions is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L340-L368
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L340-L368

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]

theorem integrable_ciSup_of_fintype {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (h_int : ∀ i, Integrable (Y i) μ) :
    Integrable (fun x => ⨆ i, Y i x) μ := by sorry
