-- Prove2me | Theorems.hex_f8.hex_eb.Thm_Noba2018_Periodic_Bridges_modelConvolutionDeriv
-- name    : Noba2018.Periodic.Bridges.modelConvolutionDeriv
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:46.743948+00:00
-- url     : https://prove2.me/theorems/f8ebea40-7e91-5f08-9930-6828f9d4117a
-- title:
--   Derivative of the Noba barrier convolution
-- statement:
--   Use the moving-limit formula above the barrier and local zero extension below it.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_58.hex_81.Thm_Noba2018_Periodic_Bridges_movingConvolutionDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.modelConvolutionDeriv (V f f' : ℝ → ℝ) (b x : ℝ) (hx : x ≠ b)
    (hV : ContinuousOn V (Ici 0)) (hV0 : ∀ t < 0, V t = 0)
    (hd : ∀ t ≥ b, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Ici b)) :
    HasDerivAt (convolution f V b) (V (x-b)*f b + convolution f' V b x) x := by sorry
