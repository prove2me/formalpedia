-- Prove2me | Theorems.hex_f4.hex_82.Thm_GaussianSobolev_mollify_tendsto_uniformly_on_compact
-- name    : GaussianSobolev.mollify_tendsto_uniformly_on_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:28.844773+00:00
-- url     : https://prove2.me/theorems/f482b3d1-9625-54ff-9efc-91995a3a6612
-- title:
--   Gaussian Sobolev: mollify tendsto uniformly on compact
-- statement:
--   For uniformly continuous functions on a compact set, mollification converges uniformly.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L280-L394
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L280-L394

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
set_option maxHeartbeats 400000

theorem GaussianSobolev.mollify_tendsto_uniformly_on_compact {n : ℕ} {g : E n → ℝ} {K : Set (E n)}
    (hK : IsCompact K) (hg_cont : Continuous g) :
    TendstoUniformlyOn (fun ε => mollify ε g) g (nhdsWithin 0 (Set.Ioi 0)) K := by sorry
