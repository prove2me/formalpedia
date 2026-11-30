-- Prove2me | Theorems.hex_f2.hex_11.Thm_GaussianSobolev_ennreal_sq_add_le
-- name    : GaussianSobolev.ennreal_sq_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:43.25297+00:00
-- url     : https://prove2.me/theorems/f2114358-3570-533a-aefa-af9ee88afd0d
-- title:
--   Gaussian Sobolev: ennreal sq add le
-- statement:
--   The elementary inequality (a + b)² ≤ 2a² + 2b² for ENNReal
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L63-L75
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L63-L75

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.ennreal_sq_add_le (a b : ℝ≥0∞) : (a + b)^2 ≤ 2 * a^2 + 2 * b^2 := by sorry
