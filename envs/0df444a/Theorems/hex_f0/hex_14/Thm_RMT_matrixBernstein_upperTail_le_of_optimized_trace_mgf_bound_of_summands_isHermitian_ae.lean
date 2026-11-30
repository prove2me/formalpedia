-- Prove2me | Theorems.hex_f0.hex_14.Thm_RMT_matrixBernstein_upperTail_le_of_optimized_trace_mgf_bound_of_summands_isHermitian_ae
-- name    : RMT.matrixBernstein_upperTail_le_of_optimized_trace_mgf_bound_of_summands_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:00.503546+00:00
-- url     : https://prove2.me/theorems/f014476d-1e68-51f5-8eef-98437b230a31
-- title:
--   RMT: matrix Bernstein upper Tail le of optimized trace mgf bound of summands is Hermitian ae
-- statement:
--   The optimized one-sided upper-tail estimate, with the Hermitian-summand hypothesis supplying the
--   two pointwise/a.e. positivity facts used in HDP Step 1.
--
--   After this reduction, the only substantive remaining obligation is the trace-MGF estimate
--   `E tr exp(λS) ≤ n exp(g(λ) σ²)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2021-L2055
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2021-L2055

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

theorem RMT.matrixBernstein_upperTail_le_of_optimized_trace_mgf_bound_of_summands_isHermitian_ae
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (hmgf :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X)) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by sorry
