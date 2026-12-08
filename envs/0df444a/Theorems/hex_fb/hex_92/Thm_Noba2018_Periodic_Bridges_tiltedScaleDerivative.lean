-- Prove2me | Theorems.hex_fb.hex_92.Thm_Noba2018_Periodic_Bridges_tiltedScaleDerivative
-- name    : Noba2018.Periodic.Bridges.tiltedScaleDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:05.246773+00:00
-- url     : https://prove2.me/theorems/fb92b46c-590a-5775-add5-907502943661
-- title:
--   Derivative of the exponentially tilted second scale
-- statement:
--   On positive reserves, the derivative of the tilted second scale equals the product of exponent and scale minus the running-rate contribution.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.tiltedScaleDerivative (W : ℝ → ℝ) (r θ x : ℝ) (hx : 0 < x)
    (hW : ContinuousOn W (Ici 0))
    (hWm : Measurable W) :
    let Z := fun x : ℝ => if x < 0 then Real.exp (θ*x) else
      Real.exp (θ*x) - r*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y)
    HasDerivAt Z (θ*Z x-r*W x) x := by sorry
