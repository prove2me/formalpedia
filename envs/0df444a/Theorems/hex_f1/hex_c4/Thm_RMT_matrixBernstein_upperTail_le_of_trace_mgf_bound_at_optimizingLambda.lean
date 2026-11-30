-- Prove2me | Theorems.hex_f1.hex_c4.Thm_RMT_matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda
-- name    : RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:49.774792+00:00
-- url     : https://prove2.me/theorems/f1c4e62e-fb07-5f5f-967c-96a1e6862e04
-- title:
--   RMT: matrix Bernstein upper Tail le of trace mgf bound at optimizing Lambda
-- statement:
--   The optimized one-sided upper-tail step in HDP Theorem 5.4.1, assuming the trace-MGF estimate at
--   the optimizer.
--
--   The positive-variance hypothesis is the nondegenerate case in which the optimizer lies strictly
--   inside the scalar MGF domain.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1407-L1444
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1407-L1444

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

theorem RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ_sq K t : ℝ}
    (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (htrace_nonneg : 0 ≤ᵐ[μ]
      fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω)))
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω))) μ)
    (hdom : ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (matrixBernsteinOptimizingLambda σ_sq K t * t) ≤
          Matrix.trace
            (NormedSpace.exp
              (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω)))
    (hmgf :
      matrixBernsteinTraceMgf μ X (matrixBernsteinOptimizingLambda σ_sq K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq)) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n σ_sq K t := by sorry
