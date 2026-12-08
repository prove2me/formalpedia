-- Prove2me | Theorems.hex_e3.hex_13.Thm_Noba2018_Periodic_Bridges_tiltedScalePositiveDerivative
-- name    : Noba2018.Periodic.Bridges.tiltedScalePositiveDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:49.771251+00:00
-- url     : https://prove2.me/theorems/e3130e1f-43fe-5e1c-ac04-4223abe361e4
-- title:
--   Tilted Scale Positive Derivative
-- statement:
--   Assemble the exact high-rate limit on the actual periodically observed reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Set Filter
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.tiltedScalePositiveDerivative (W : ℝ → ℝ) (s x : ℝ) (hs : 0 < s) (hx : 0 < x)
    (hW : 0 < W x) (hD : DifferentiableAt ℝ W x)
    (hm : MonotoneOn (fun z => Real.exp (-s*z)*W z) (Ici 0)) :
    0 < deriv W x := by sorry
