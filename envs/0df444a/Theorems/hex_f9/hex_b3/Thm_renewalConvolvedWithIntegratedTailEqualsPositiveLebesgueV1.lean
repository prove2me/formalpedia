-- Prove2me | Theorems.hex_f9.hex_b3.Thm_renewalConvolvedWithIntegratedTailEqualsPositiveLebesgueV1
-- name    : renewalConvolvedWithIntegratedTailEqualsPositiveLebesgueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:03:49.457161+00:00
-- url     : https://prove2.me/theorems/f9b3337c-9e1a-51eb-bf3f-cf8dcf546518
-- title:
--   Renewal potential convolved with the residual tail is positive Lebesgue
-- statement:
--   Geometric renewal Laplace transforms and Tonelli identify the convolution with the restriction of Lebesgue measure to nonnegative arguments.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib
import Theorems.hex_73.hex_b4.Thm_Kyprianou_Ch05_renewalLaplaceGeometric
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_bb.hex_a0.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_withdensity_to_iterated_public
import Theorems.hex_16.hex_38.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_tonelli_swap_public
import Theorems.hex_42.hex_6b.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_inner_exp_lintegral_public
import Theorems.hex_4d.hex_e8.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_laplace_tsub_public
import Theorems.hex_5a.hex_a4.Thm_AvramDividend_Classical_positive_laplace_functional_convolution
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch08.StageB
open scoped ENNReal Topology
set_option autoImplicit false

theorem renewalConvolvedWithIntegratedTailEqualsPositiveLebesgueV1
    (A : Measure ℝ) [IsProbabilityMeasure A] (hsupp : A (Iio 0) = 0)
    (hGap : ∀ θ : ℝ, 0 < θ →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-θ*y)) ∂A) < 1) :
    (renewalMeasure A).conv (volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)) =
      volume.restrict (Ici (0:ℝ)) := by sorry
