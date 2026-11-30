-- Prove2me | Theorems.hex_f5.hex_2f.Thm_GaussianSobolev_exists_lt_of_tendsto_nhdsWithin_right
-- name    : GaussianSobolev.exists_lt_of_tendsto_nhdsWithin_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:24.651685+00:00
-- url     : https://prove2.me/theorems/f52fe7ae-b733-56ad-b6ca-496b18d86761
-- title:
--   Gaussian Sobolev: exists lt of tendsto nhds Within right
-- statement:
--   Helper to extract a point achieving a bound from a Tendsto to nhds 0 in ENNReal.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L146-L166
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L146-L166

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.exists_lt_of_tendsto_nhdsWithin_right {f : ℝ → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ f ε < b := by sorry
