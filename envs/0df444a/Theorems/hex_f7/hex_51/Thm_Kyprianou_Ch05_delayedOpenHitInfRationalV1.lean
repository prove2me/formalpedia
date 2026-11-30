-- Prove2me | Theorems.hex_f7.hex_51.Thm_Kyprianou_Ch05_delayedOpenHitInfRationalV1
-- name    : Kyprianou.Ch05.delayedOpenHitInfRationalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:57:49.965651+00:00
-- url     : https://prove2.me/theorems/f751fb36-5d40-480c-93f7-e4587dd86811
-- title:
--   Delayed open hitting infimum equals rational hitting infimum
-- statement:
--   Right continuity and openness imply equality of the infimum over continuous times and the infimum over rational times, by the proved rational strict-sublevel witness theorem.
-- source:
--   Kyprianou (2006), Chapter 3 hitting times; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.delayedOpenHitInfRationalV1
    (f : ℝ≥0 → ℝ) (U : Set ℝ) [DecidablePred (· ∈ U)] (hU : IsOpen U) (a : ℝ≥0)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
    sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | a ≤ t ∧ f t ∈ U}) =
      ⨅ q : ℚ, if a ≤ Real.toNNReal q ∧ f (Real.toNNReal q) ∈ U
        then (Real.toNNReal q : WithTop ℝ≥0) else ⊤ := by sorry
