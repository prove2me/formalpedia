-- Prove2me | Theorems.hex_eb.hex_a3.Thm_RMT_inner_conjTranspose_mul_self_toEuclideanLin
-- name    : RMT.inner_conjTranspose_mul_self_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:09.367792+00:00
-- url     : https://prove2.me/theorems/eba30bdf-dfb6-5ae6-91ae-800f8eb7f124
-- title:
--   RMT: inner conj Transpose mul self to Euclidean Lin
-- statement:
--   The RMT construction uses the inner conj Transpose mul self to Euclidean Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L126-L133
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L126-L133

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

theorem RMT.inner_conjTranspose_mul_self_toEuclideanLin {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((A.conjTranspose * A).toEuclideanLin x) x =
      ‖A.toEuclideanLin x‖ ^ 2 := by sorry
