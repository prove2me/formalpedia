-- Prove2me | Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
-- name    : Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:23.0476+00:00
-- url     : https://prove2.me/theorems/f839cc08-f7fb-57b9-9569-dbc3f51b1d91
-- title:
--   Positive-rate exponential horizons are positive and finite almost surely
-- statement:
--   A law on nonnegative extended times with survival exp(-q t) at each finite observation and a positive rate has no mass at zero or infinity.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A genuine positive-rate exponential clock lies strictly between zero
and the point at infinity almost surely. -/

theorem Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (q : ℝ) (hq : 0 < q)
    (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) :
    ∀ᵐ u ∂M, 0 < u ∧ u ≠ ⊤ := by sorry
