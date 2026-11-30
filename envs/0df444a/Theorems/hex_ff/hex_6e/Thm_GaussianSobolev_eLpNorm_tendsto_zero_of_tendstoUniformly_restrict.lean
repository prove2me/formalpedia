-- Prove2me | Theorems.hex_ff.hex_6e.Thm_GaussianSobolev_eLpNorm_tendsto_zero_of_tendstoUniformly_restrict
-- name    : GaussianSobolev.eLpNorm_tendsto_zero_of_tendstoUniformly_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:21.438631+00:00
-- url     : https://prove2.me/theorems/ff6e52ce-f380-5f0b-819c-9ef4ec313b65
-- title:
--   Gaussian Sobolev: e Lp Norm tendsto zero of tendsto Uniformly restrict
-- statement:
--   Uniform convergence implies L² convergence for functions vanishing outside a
--       finite-measure set. Bounds the L² norm by sup-norm times measure^(1/2).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L400-L481
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L400-L481

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.eLpNorm_tendsto_zero_of_tendstoUniformly_restrict {n : ℕ} {f : ℕ → E n → ℝ} {g : E n → ℝ}
    {s : Set (E n)} (hμ : volume s < ⊤)
    (hf_zero : ∀ i x, x ∉ s → f i x = 0) (hg_zero : ∀ x, x ∉ s → g x = 0)
    (h_unif : TendstoUniformly f g Filter.atTop) :
    Filter.Tendsto (fun i => eLpNorm (f i - g) 2 volume) Filter.atTop (nhds 0) := by sorry
