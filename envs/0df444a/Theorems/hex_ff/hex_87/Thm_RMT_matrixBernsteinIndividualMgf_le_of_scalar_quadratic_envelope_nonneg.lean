-- Prove2me | Theorems.hex_ff.hex_87.Thm_RMT_matrixBernsteinIndividualMgf_le_of_scalar_quadratic_envelope_nonneg
-- name    : RMT.matrixBernsteinIndividualMgf_le_of_scalar_quadratic_envelope_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:41.90699+00:00
-- url     : https://prove2.me/theorems/ff87b4cf-8505-5313-ba4c-187ee9278e59
-- title:
--   RMT: matrix Bernstein Individual Mgf le of scalar quadratic envelope nonneg
-- statement:
--   HDP Lemma 5.4.10 reduced to its scalar quadratic envelope.
--
--   For a fixed summand, once the scalar inequality
--   `exp(λx) ≤ 1 + λx + g x²` is known on `[-K,K]`, the matrix MGF satisfies
--   `E exp(λXᵢ) ⪯ exp(g E Xᵢ²)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1231-L1247
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1231-L1247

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

theorem RMT.matrixBernsteinIndividualMgf_le_of_scalar_quadratic_envelope_nonneg {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {K l g : ℝ}
    (hg : 0 ≤ g) (hK : 0 ≤ K)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by sorry
