-- Prove2me | Theorems.hex_ea.hex_ce.Thm_Kyprianou_Ch05_measurableCountableRangeGraphV1
-- name    : Kyprianou.Ch05.measurableCountableRangeGraphV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:33:39.782817+00:00
-- url     : https://prove2.me/theorems/eace1408-bc52-5441-aa69-83cfded7296e
-- title:
--   Measurable countable closed-range graph
-- statement:
--   Express closed-range membership as countable intersections of countable unions of measurable strict inequalities.
-- source:
--   Kyprianou (2006), Exercise 5.9; supporting lemma for M25.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.measurableCountableRangeGraphV1
    {Ω : Type} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ)
    (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p : Ω × ℝ |
      ∀ n : ℕ, ∃ k : ℕ,
        |p.2 - f k p.1| < 1 / ((n : ℝ) + 1)} := by sorry
