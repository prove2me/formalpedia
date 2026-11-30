-- Prove2me | Theorems.hex_f0.hex_8d.Thm_GaussianSobolev_tendsto_cutoff_W12
-- name    : GaussianSobolev.tendsto_cutoff_W12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:50.188133+00:00
-- url     : https://prove2.me/theorems/f08d13f9-229f-544a-a354-855dc0c234a8
-- title:
--   Gaussian Sobolev: tendsto cutoff W12
-- statement:
--   The cutoff f^(R) = f·χ_R converges to f in the W^{1,2}(γ) Sobolev norm as R → ∞.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L827-L1044
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L827-L1044

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 8000000

theorem GaussianSobolev.tendsto_cutoff_W12 (f : E n → ℝ) (hf : MemW12Gaussian n f (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        GaussianSobolevNormSq n (f * smoothCutoffR R - f) (stdGaussianE n))
      Filter.atTop (nhds 0) := by sorry
