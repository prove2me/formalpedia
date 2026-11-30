-- Prove2me | Theorems.hex_f2.hex_47.Thm_GaussianSobolev_dense_smooth_compactSupport_W12Gaussian
-- name    : GaussianSobolev.dense_smooth_compactSupport_W12Gaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:43.461362+00:00
-- url     : https://prove2.me/theorems/f24703ca-7c16-5d8e-985c-26823857de22
-- title:
--   Gaussian Sobolev: dense smooth compact Support W12 Gaussian
-- statement:
--   The space of smooth compactly supported functions C_c^∞(ℝⁿ) is dense in W^{1,2}(γ).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L302-L316
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L302-L316

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.dense_smooth_compactSupport_W12Gaussian :
    ∀ f : E n → ℝ, MemW12Gaussian n f (stdGaussianE n) →
    Differentiable ℝ f →
    Continuous (fun x => fderiv ℝ f x) →
    ∀ ε > 0, ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal ε := by sorry
