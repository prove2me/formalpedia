-- Prove2me | Theorems.hex_f1.hex_8e.Thm_Noba2021_Bridges_independentAdditiveTransition
-- name    : Noba2021.Bridges.independentAdditiveTransition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:24:08.366634+00:00
-- url     : https://prove2.me/theorems/f18e9b31-7df9-50ce-a9ff-94af0ac8c220
-- title:
--   Independent increments give the expected transition kernel
-- statement:
--   Use linear growth, product integrability and Fubini to pull an independent increment into the transition integral.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem Noba2021.Bridges.independentAdditiveTransition {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U Z : Ω → ℝ) (hU : Measurable U) (hZ : Measurable Z)
    (hUI : Integrable U P) (hZI : Integrable Z P) (hind : IndepFun U Z P)
    (f : ℝ → ℝ) (hf : Measurable f) (C K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ x, |f x| ≤ C+K*|x|) :
    (∫ ω, f (U ω+Z ω) ∂P) =
      ∫ ω, (∫ z, f (U ω+Z z) ∂P) ∂P := by sorry
