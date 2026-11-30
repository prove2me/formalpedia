-- Prove2me | Theorems.hex_dc.hex_81.Thm_RMT_matrixBernstein_scalar_mgfRate_envelope
-- name    : RMT.matrixBernstein_scalar_mgfRate_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:27.49028+00:00
-- url     : https://prove2.me/theorems/dc8128c4-43a7-556b-a4f4-23e1d28967ea
-- title:
--   RMT: matrix Bernstein scalar mgf Rate envelope
-- statement:
--   The scalar envelope in HDP Lemma 5.4.10, with the global Bernstein denominator
--   `1 - |λ|K/3`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L403-L425
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L403-L425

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
omit [MeasurableSpace Ω]

theorem RMT.matrixBernstein_scalar_mgfRate_envelope {K l x : ℝ}
    (hden : 0 < 1 - |l| * K / 3) (hx : |x| ≤ K) :
    Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2 := by sorry
