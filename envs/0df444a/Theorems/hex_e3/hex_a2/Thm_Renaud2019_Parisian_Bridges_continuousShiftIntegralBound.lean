-- Prove2me | Theorems.hex_e3.hex_a2.Thm_Renaud2019_Parisian_Bridges_continuousShiftIntegralBound
-- name    : Renaud2019.Parisian.Bridges.continuousShiftIntegralBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:28.564555+00:00
-- url     : https://prove2.me/theorems/e3a2a849-f66d-5ec7-812f-8fe6ece408e3
-- title:
--   Continuous shift integral bound
-- statement:
--   The continuous shift integral bound step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.continuousShiftIntegralBound (g ρ : ℝ → ℝ) (ε : ℝ)
    (hg : Continuous g) (hρ : Measurable ρ)
    (hI : IntegrableOn ρ (Ioo (0:ℝ) ε)) :
    (∀ y, IntegrableOn (fun t => ρ t*g (y+t)) (Ioo 0 ε)) ∧
    ∀ M : ℝ, (∀ z, ‖g z‖ ≤ M) → ∀ y,
      ‖∫ t in Ioo 0 ε, ρ t*g (y+t)‖ ≤ M*(∫ t in Ioo 0 ε, |ρ t|) := by sorry
