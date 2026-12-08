-- Prove2me | Theorems.hex_ed.hex_0f.Thm_LoeffenRenaud2010_Bridges_scale_primitive_compensated_kernel_integral
-- name    : LoeffenRenaud2010.Bridges.scale_primitive_compensated_kernel_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:09:28.212044+00:00
-- url     : https://prove2.me/theorems/ed0f12c5-1e29-5cb1-89ae-22739825e128
-- title:
--   Integrating a compensated scale-primitive kernel gives the next primitive kernel
-- statement:
--   Translate the integral in the jump term and use the causal zero extension below zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_primitive_compensated_kernel_integral (W : ℝ → ℝ)
    (hW : ∀ a b, IntervalIntegrable W volume a b)
    (hNeg : ∀ x < 0, W x = 0)
    (x u k : ℝ) (hu : u ≤ 0) :
    let I := fun x => ∫ y in (0 : ℝ)..x, W y
    let J := fun x => ∫ y in (0 : ℝ)..x, I y
    (∫ t in (0 : ℝ)..x, I (t+u)-I t-k*W t) = J (x+u)-J x-k*I x := by
  sorry
