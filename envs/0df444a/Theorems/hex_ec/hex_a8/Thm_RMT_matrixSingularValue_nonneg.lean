-- Prove2me | Theorems.hex_ec.hex_a8.Thm_RMT_matrixSingularValue_nonneg
-- name    : RMT.matrixSingularValue_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:07.682735+00:00
-- url     : https://prove2.me/theorems/eca8e04e-70db-5a20-a0d3-286c947c6ad6
-- title:
--   RMT: matrix Singular Value nonneg
-- statement:
--   The RMT construction uses the matrix Singular Value nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L76-L78
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L76-L78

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

theorem RMT.matrixSingularValue_nonneg {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixSingularValue A k := by sorry
