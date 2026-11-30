-- Prove2me | Theorems.hex_dc.hex_b0.Thm_RMT_matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
-- name    : RMT.matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:36.301399+00:00
-- url     : https://prove2.me/theorems/dcb0e313-fd0d-5c41-ac68-ceda2b1d8c8a
-- title:
--   RMT: matrix Bernstein lieb trace integrable of integrable norm bound
-- statement:
--   The trace integrand in one application of HDP Lemma 5.4.9 is integrable under the usual
--   integrability and a.s. norm-bound hypotheses.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L623-L659
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L623-L659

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

theorem RMT.matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (h_X_int : Integrable (X i) μ)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ := by sorry
