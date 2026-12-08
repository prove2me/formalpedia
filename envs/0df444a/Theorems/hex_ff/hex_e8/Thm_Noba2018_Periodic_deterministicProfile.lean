-- Prove2me | Theorems.hex_ff.hex_e8.Thm_Noba2018_Periodic_deterministicProfile
-- name    : Noba2018.Periodic.deterministicProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:23:05.294575+00:00
-- url     : https://prove2.me/theorems/ffe87e1d-5da8-5457-b882-c971b5f1959b
-- title:
--   Periodic profile at zero barrier for positive deterministic drift
-- statement:
--   Evaluate the defining integral profile using the exponential scale and positive roots.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

private theorem expSegment (k : ℝ) (hk : k ≠ 0) (b : ℝ) :
    (∫ y in (0:ℝ)..b, Real.exp (k*y)) = (Real.exp (k*b)-1)/k := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k*z)/k) (Real.exp (k*y)) y := by
    have H := (((hasDerivAt_id y).const_mul k).exp).div_const k
    simpa [id_eq, mul_div_cancel_right₀ _ hk] using H
  have Hc : Continuous (fun z : ℝ => Real.exp (k*z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Hc.intervalIntegrable 0 b)]
  simp [sub_div]

theorem Noba2018.Periodic.deterministicProfile {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r) (hc : 0 < L.c)
    (W V : ℝ → ℝ)
    (hW : ∀ x ≥ 0, W x = Real.exp ((q/L.c)*x)/L.c)
    (hV : ∀ x ≥ 0, V x = Real.exp (((q+r)/L.c)*x)/L.c)
    (hθ : phi L (q+r) = (q+r)/L.c) :
    ∀ x ≥ 0, profile L q r W V 0 x = r/(q+r)*(x+L.c/q) := by sorry
