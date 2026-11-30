-- Prove2me | Theorems.hex_e1.hex_6f.Thm_GaussianSobolev_ball_containment_perp
-- name    : GaussianSobolev.ball_containment_perp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:20.709485+00:00
-- url     : https://prove2.me/theorems/e16fbe73-6367-584f-bc43-ce931ff294fb
-- title:
--   Gaussian Sobolev: ball containment perp
-- statement:
--   For x on the sphere ‖x‖ = R and w ⊥ x, a convex combination moving inward stays inside.
--
--       Key calculation: ‖(1-t)x + tw‖² = (1-t)²R² + t²‖w‖² < R² when t is small enough.
--       The condition t ≤ R²/(R² + ‖w‖² + 1) ensures t(R² + ‖w‖²) < R² which gives the bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L641-L664
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L641-L664

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.ball_containment_perp {R t : ℝ} {x w : E n}
    (hR : 0 < R) (hnorm_eq : ‖x‖ = R) (hw : @inner ℝ (E n) _ x w = 0)
    (ht_pos : 0 < t) (ht_le : t ≤ 1/2)
    (ht_bound : t ≤ R^2 / (R^2 + ‖w‖^2 + 1)) :
    ‖(1 - t) • x + t • w‖ < R := by sorry
