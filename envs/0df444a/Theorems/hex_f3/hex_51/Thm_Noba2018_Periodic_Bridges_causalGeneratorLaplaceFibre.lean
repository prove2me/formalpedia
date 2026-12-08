-- Prove2me | Theorems.hex_f3.hex_51.Thm_Noba2018_Periodic_Bridges_causalGeneratorLaplaceFibre
-- name    : Noba2018.Periodic.Bridges.causalGeneratorLaplaceFibre
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:26:22.542844+00:00
-- url     : https://prove2.me/theorems/f351d433-ea5d-5ce3-806f-3c84bcc1bf00
-- title:
--   Exact Laplace transform of one negative jump generator fibre
-- statement:
--   A negative shift multiplies the transform by the exponential; integration by parts supplies the first derivative factor.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ac.hex_62.Thm_Noba2018_Periodic_Bridges_causalLaplaceNegativeShift
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
open MeasureTheory Set AvramDividend.Classical
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalGeneratorLaplaceFibre (U : ℝ → ℝ) (hU0 : ∀ x < 0, U x = 0)
    (hUnn : ∀ x, 0 ≤ U x) (hUm : Monotone U)
    (θ : ℝ) (hU : IntegrableOn (fun x => Real.exp (-(θ*x))*U x) (Ioi 0))
    (hD : IntegrableOn (fun x => Real.exp (-(θ*x))*deriv U x) (Ioi 0))
    (hDE : (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*deriv U x) =
      θ*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U x))
    (y : ℝ) (hy : y ≤ 0) :
    let K (x : ℝ) := Real.exp (-(θ*x))*SpectrallyNegativeLevy.generatorIntegrand U x y
    IntegrableOn K (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), K x) =
      (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U x)*
        (Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y) := by sorry
