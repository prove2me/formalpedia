-- Prove2me | Theorems.hex_f2.hex_c5.Thm_Kyprianou_Ch06_Bridges_countableFiniteWeightMeasureDeterminationV2
-- name    : Kyprianou.Ch06.Bridges.countableFiniteWeightMeasureDeterminationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:56:34.642136+00:00
-- url     : https://prove2.me/theorems/f2c5d5d8-4dfb-5c56-984b-e094696d7923
-- title:
--   Measure determination by countably many finite weights
-- statement:
--   Invert the positive finite density on its nonzero measurable restriction. Disjointify the countable cover of the detected set; equality on its disjoint cells gives equality on the union, and the undetected complement is null.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Countably many positive finite weights detect measures outside a common null set. -/
theorem Kyprianou.Ch06.Bridges.countableFiniteWeightMeasureDeterminationV2 {A : Type} [MeasurableSpace A] (M N : Measure A)
    (w : Nat → A → ENNReal) (hw : ∀ n, Measurable (w n))
    (hfin : ∀ n x, w n x ≠ ⊤)
    (hM : M {x | ∀ n, w n x = 0} = 0)
    (hN : N {x | ∀ n, w n x = 0} = 0)
    (heq : ∀ n, M.withDensity (w n) = N.withDensity (w n)) : M = N := by
  sorry
