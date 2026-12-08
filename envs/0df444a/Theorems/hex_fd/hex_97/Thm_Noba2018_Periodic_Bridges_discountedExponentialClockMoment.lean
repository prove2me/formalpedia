-- Prove2me | Theorems.hex_fd.hex_97.Thm_Noba2018_Periodic_Bridges_discountedExponentialClockMoment
-- name    : Noba2018.Periodic.Bridges.discountedExponentialClockMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:33:21.34048+00:00
-- url     : https://prove2.me/theorems/fd97a868-32aa-5621-b2bc-396e4586b4b8
-- title:
--   Discounted Exponential Clock Moment
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedExponentialClockMoment {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hdom : L.ψ s < q+r) :
    (∫⁻ w : Ω × ℝ, ENNReal.ofReal (Real.exp (-q*w.2)) *
      ENNReal.ofReal (Real.exp (s*L.X w.2.toNNReal w.1)) ∂(P.prod (expMeasure r))) =
      ENNReal.ofReal (r/(q+r-L.ψ s)) := by sorry
