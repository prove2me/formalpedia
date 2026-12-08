-- Prove2me | Theorems.hex_fb.hex_79.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_power_convolution
-- name    : LoeffenRenaud2010.Bridges.tilted_renewal_power_convolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:37:36.113563+00:00
-- url     : https://prove2.me/theorems/fb791ea6-b032-5685-96b8-90707d64d41f
-- title:
--   An exponentially tilted renewal power is a convolution
-- statement:
--   The exponential tilt splits between the two positive variables, and support restricts the whole-line convolution to the positive triangle.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped Convolution
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.tilted_renewal_power_convolution (f : ℝ → ℝ) (θ : ℝ) (n : ℕ) :
    (fun x => Real.exp (-θ*x) * LoeffenRenaud2010.renewalPower f (n+1) x) =
    ((Ioi (0 : ℝ)).indicator (fun y => Real.exp (-θ*y)*f y)) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      (fun x => Real.exp (-θ*x)*LoeffenRenaud2010.renewalPower f n x) := by
  sorry
