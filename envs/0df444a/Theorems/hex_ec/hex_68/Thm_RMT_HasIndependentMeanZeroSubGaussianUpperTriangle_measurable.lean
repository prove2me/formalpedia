-- Prove2me | Theorems.hex_ec.hex_68.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_measurable
-- name    : RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:47.79787+00:00
-- url     : https://prove2.me/theorems/ec68644b-dfc0-52f1-856c-b949e9390cfa
-- title:
--   Has Independent Mean Zero Sub Gaussian Upper Triangle: measurable
-- statement:
--   The Has Independent Mean Zero Sub Gaussian Upper Triangle construction uses the measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2544-L2554
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2544-L2554

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.measurable {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroSubGaussianUpperTriangle A μ) (i j : Fin n) :
    Measurable (A i j) := by sorry
