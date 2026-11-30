-- Prove2me | Theorems.hex_fb.hex_c2.Thm_RMT_sampleCovarianceDeviation_isSymm
-- name    : RMT.sampleCovarianceDeviation_isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:12.436504+00:00
-- url     : https://prove2.me/theorems/fbc20f0a-9a98-55be-a82a-fa0786987308
-- title:
--   RMT: sample Covariance Deviation is Symm
-- statement:
--   The RMT construction uses the sample Covariance Deviation is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L193-L222
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L193-L222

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
omit [MeasurableSpace Ω]

theorem RMT.sampleCovarianceDeviation_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (sampleCovarianceDeviation A).IsSymm := by sorry
