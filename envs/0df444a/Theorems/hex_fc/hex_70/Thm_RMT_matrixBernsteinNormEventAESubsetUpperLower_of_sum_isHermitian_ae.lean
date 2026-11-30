-- Prove2me | Theorems.hex_fc.hex_70.Thm_RMT_matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae
-- name    : RMT.matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:11.001154+00:00
-- url     : https://prove2.me/theorems/fc70d7a0-1dd6-56eb-9327-6da5c81d3387
-- title:
--   RMT: matrix Bernstein Norm Event AESubset Upper Lower of sum is Hermitian ae
-- statement:
--   HDP (5.15), assuming the random sum is Hermitian almost surely.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1858-L1864
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1858-L1864

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian) :
    matrixBernsteinNormEventAESubsetUpperLower μ hn X := by sorry
