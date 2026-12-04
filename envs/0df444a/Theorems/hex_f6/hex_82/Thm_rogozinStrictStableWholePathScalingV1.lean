-- Prove2me | Theorems.hex_f6.hex_82.Thm_rogozinStrictStableWholePathScalingV1
-- name    : rogozinStrictStableWholePathScalingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:02:40.931067+00:00
-- url     : https://prove2.me/theorems/f682b748-7084-5ddc-ac3e-4db80242f39f
-- title:
--   Whole-path stable scaling from stationary independent increments
-- statement:
--   Stable marginal scaling at every positive time lifts to equality of full raw path laws for the time-dilated and space-dilated Lévy processes.
-- source:
--   Kyprianou, Chapter 7 Exercises 7.4 and 7.7; Chapter 1 stable scaling

import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinStrictStableWholePathScalingV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ) (alpha : ℝ)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ) ^ (1/alpha)) * X 1 w ∈ B})
    (a : NNReal) (ha : 0 < a) :
    P.map (fun w t => X (a*t) w) =
      P.map (fun w t => ((a:ℝ) ^ (1/alpha)) * X t w) := by sorry
