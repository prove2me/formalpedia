-- Prove2me | Theorems.hex_ee.hex_ae.Thm_RMT_matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
-- name    : RMT.matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:44.311479+00:00
-- url     : https://prove2.me/theorems/eeaeb163-cc7f-53a1-8c2b-b7d4b14260f4
-- title:
--   RMT: matrix Bernstein trace exp integrable of summands integrable norm bound is Hermitian ae
-- statement:
--   The trace Laplace transform in HDP Step 1 is integrable under the theorem's integrability,
--   a.e. symmetry, and uniform norm-bound hypotheses.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1972-L2002
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1972-L2002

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

theorem RMT.matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
    {n N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (h_integrable : ∀ i, Integrable (X i) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ := by sorry
