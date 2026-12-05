-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.query_rejection_cost
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:03:25.513035+00:00
-- url     : https://prove2.me/submissions/acb666ce-d5d9-429a-98ff-67e90c65d26b

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real


theorem solution {t W e : ℝ} (ht : t ≤ 15/336) (hW : 0 ≤ t*W)
    (scale : t*W ≤ 0.501*15/Real.log 2) (noise : e ≤ 0.000028) :
    1.07*t*W*((1-(2:ℝ)^(-6*t)+e)/2) ≤ 0.985 := by
  have floor : (0.8305:ℝ) ≤ (2:ℝ)^(-15/56:ℝ) := by
    apply le_of_not_gt
    intro h
    have smaller := pow_lt_pow_left₀ h (Real.rpow_nonneg (by norm_num) _) (by decide : 56 ≠ 0)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)] at smaller
    norm_num at smaller
  have f := floor.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -(15:ℝ)/56 ≤ -6*t))
  have upper := mul_le_mul_of_nonneg_left (by linarith only [noise,f] :
      (1-(2:ℝ)^(-6*t)+e)/2 ≤ 0.084764) (show 0 ≤ 1.07*(t*W) by positivity)
  rw [mul_assoc (1.07:ℝ) t W]
  refine upper.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by norm_num))
      (by norm_num : (0:ℝ)≤0.084764)).trans ?_)
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith only [Real.log_two_gt_d9]
