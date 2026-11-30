-- Prove2me | Theorems.hex_e3.hex_f5.Thm_GaussianSobolev_mollify_integrand_integrable
-- name    : GaussianSobolev.mollify_integrand_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:12.971987+00:00
-- url     : https://prove2.me/theorems/e3f5caa9-aa90-5158-8eb4-af557d4cdc99
-- title:
--   Gaussian Sobolev: mollify integrand integrable
-- statement:
--   Helper: f(x - ·) * ρ_ε is integrable when f is continuous and ρ_ε has compact support.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L42-L50
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L42-L50

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_integrand_integrable {f : E n → ℝ} (hf_cont : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (x : E n) :
    Integrable (fun y => f (x - y) * stdMollifierPi n ε y) volume := by sorry
