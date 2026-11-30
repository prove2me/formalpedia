-- Prove2me | Theorems.hex_f5.hex_38.Thm_P2M_biSup_eq_sup__of_finset_a11ea021ce68
-- name    : P2M_biSup_eq_sup__of_finset_a11ea021ce68
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:45.797362+00:00
-- url     : https://prove2.me/theorems/f5384565-f8d8-5b8d-9c02-1cfbfbdedfa4
-- title:
--   P2 M bi Sup eq sup  of finset a11ea021ce68: P2 M bi Sup eq sup  of finset a11ea021ce68
-- statement:
--   For a finite set with at least one non-negative value, biSup equals sup'.
--       The hypothesis is needed because sSup ∅ = 0 for ℝ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L791-L801
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L791-L801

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
omit [PseudoMetricSpace A]

theorem P2M_biSup_eq_sup__of_finset_a11ea021ce68 {T : Finset A} (hT : T.Nonempty) (f : A → ℝ)
    (h_nonneg : ∃ t ∈ T, 0 ≤ f t) :
    ⨆ t ∈ T, f t = T.sup' hT f := by sorry

alias «biSup_eq_sup'_of_finset» := P2M_biSup_eq_sup__of_finset_a11ea021ce68
