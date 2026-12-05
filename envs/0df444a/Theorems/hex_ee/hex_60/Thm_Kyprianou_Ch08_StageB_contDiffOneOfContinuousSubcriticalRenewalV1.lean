-- Prove2me | Theorems.hex_ee.hex_60.Thm_Kyprianou_Ch08_StageB_contDiffOneOfContinuousSubcriticalRenewalV1
-- name    : Kyprianou.Ch08.StageB.contDiffOneOfContinuousSubcriticalRenewalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:01:26.420025+00:00
-- url     : https://prove2.me/theorems/ee60d1d9-d865-594d-b0a3-fd924af45751
-- title:
--   Continuous subcritical renewal kernel gives a continuously differentiable scale
-- statement:
--   Let a nonnegative causal kernel be continuous and nonincreasing at positive values, integrable, and have total mass strictly between zero and one. If a function has the cumulative increments of its geometric convolution measure up to a positive scale factor, it is continuously differentiable at positive levels.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_84.hex_ff.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_density_continuous_integrable_at_zero
import Theorems.hex_c1.hex_2a.Thm_AvramDividend_Classical_causal_subunit_any_real_recursion_power_bounds
import Theorems.hex_5a.hex_f3.Thm_AvramDividend_Classical_causal_full_convolution_powers_zero_nonpositive
import Theorems.hex_ea.hex_71.Thm_AvramDividend_Classical_causal_subunit_full_convolution_pointwise_integrable
import Theorems.hex_66.hex_7e.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_series_summable
import Theorems.hex_70.hex_ab.Thm_AvramDividend_Classical_nonnegative_real_causal_convolution_powers_density_identification
import Theorems.hex_1e.hex_4f.Thm_AvramDividend_Classical_renewal_measure_positive_interval_cumulative_eq_series_integral
import Theorems.hex_45.hex_56.Thm_AvramDividend_Classical_contDiffOn_one_const_add_intervalIntegral
import Mathlib.MeasureTheory.Integral.Prod

open AvramDividend.Classical MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.contDiffOneOfContinuousSubcriticalRenewalV1 (κ W : ℝ → ℝ) (ρ c : ℝ)
    (hρpos : 0 < ρ) (hρlt : ρ < 1)
    (hcont : ContinuousOn κ (Ioi (0 : ℝ)))
    (hκmeas : Measurable κ)
    (hanti : AntitoneOn κ (Ioi (0 : ℝ)))
    (hkzero : ∀ t : ℝ, t ≤ 0 → κ t = 0)
    (hkpos : ∀ t : ℝ, 0 ≤ κ t)
    (hkL1 : IntegrableOn κ (Ioi (0 : ℝ)) volume)
    (hmass : (∫ t in Ioi (0 : ℝ), κ t) = ρ)
    (M : ℕ → Measure ℝ)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n : ℕ, M (n + 1) =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x))).conv (M n))
    (hW : ∀ x : ℝ, 0 < x →
      W x - W 0 = c * ((Measure.sum M) (Ioc (0 : ℝ) x)).toReal) :
    ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) := by sorry
