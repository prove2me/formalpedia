-- Prove2me | Theorems.hex_e3.hex_95.Thm_RMT_MatrixBernsteinIndependent_neg
-- name    : RMT.MatrixBernsteinIndependent.neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:46.585543+00:00
-- url     : https://prove2.me/theorems/e395ef6f-37ee-59d5-a871-f93794fe452d
-- title:
--   Matrix Bernstein Independent: neg
-- statement:
--   The Matrix Bernstein Independent construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L95-L101
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L95-L101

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

theorem RMT.MatrixBernsteinIndependent.neg {n N : ℕ}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure Ω}
    (hX : MatrixBernsteinIndependent X μ) :
    MatrixBernsteinIndependent (fun i ω => -X i ω) μ := by sorry
