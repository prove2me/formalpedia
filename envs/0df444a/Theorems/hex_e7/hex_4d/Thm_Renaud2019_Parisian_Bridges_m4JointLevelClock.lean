-- Prove2me | Theorems.hex_e7.hex_4d.Thm_Renaud2019_Parisian_Bridges_m4JointLevelClock
-- name    : Renaud2019.Parisian.Bridges.m4JointLevelClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:14.156673+00:00
-- url     : https://prove2.me/theorems/e74de89e-41ad-53d2-9489-c142fd88dc36
-- title:
--   Joint level clock
-- statement:
--   The paid-level inverse of any right-continuous measurable-coordinate cumulative process is jointly measurable in sample and cash level.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The paid-level inverse of any right-continuous measurable-coordinate
cumulative process is jointly measurable in sample and cash level. -/

theorem Renaud2019.Parisian.Bridges.m4JointLevelClock {Ω : Type*} [MeasurableSpace Ω] (A : ℝ≥0 → Ω → ℝ)
    (hA : ∀ t, Measurable (A t))
    (hAc : ∀ ω t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    Measurable (fun z : Ω × ℝ => ⨅ (t : ℝ≥0) (_ : z.2 < A t z.1), (t:ℝ≥0∞)) := by sorry
