-- Prove2me | Theorems.hex_fd.hex_f8.Thm_RMT_liebTraceFunction_integral_le_of_deterministic_lieb
-- name    : RMT.liebTraceFunction_integral_le_of_deterministic_lieb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:05.908301+00:00
-- url     : https://prove2.me/theorems/fdf86cd9-0598-5434-b417-267243564aa6
-- title:
--   RMT: lieb Trace Function integral le of deterministic lieb
-- statement:
--   The Jensen step for HDP Lemma 5.4.9 follows from deterministic Lieb concavity.
--
--   The only topological point is that `E exp Z` is positive definite, so the Lieb trace function is
--   continuous there relative to the positive-definite cone.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L263-L285
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L263-L285

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]

theorem RMT.liebTraceFunction_integral_le_of_deterministic_lieb
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hH : H.IsHermitian)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_trace_integrable : Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ)
    (h_exp_integrable : Integrable (fun ω => exp (Z ω)) μ) :
    ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ ≤
      Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ) := by sorry
