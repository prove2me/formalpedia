-- Prove2me | Theorems.hex_de.hex_8a.Thm_Kyprianou_Ch09_McKean_exponentialHorizonRaceEvents
-- name    : Kyprianou.Ch09.McKean.exponentialHorizonRaceEvents
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:15:01.386759+00:00
-- url     : https://prove2.me/theorems/de8ad0e6-08b4-5a6d-aada-9d4c4bfa4f24
-- title:
--   Independent exponential horizon and finite-passage race
-- statement:
--   An independent exponential horizon has zero probability of tying a finite passage. When the exponential rate is strictly positive, the probability that the horizon is no later than passage is zero exactly when passage is immediate almost surely.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A genuine positive-rate horizon exceeds every finite deterministic
time with its stated survival law. With no finite horizon atoms, it
cannot tie a finite independent passage; it precedes passage with zero
probability exactly when passage is immediate almost surely. -/

theorem Kyprianou.Ch09.McKean.exponentialHorizonRaceEvents {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (q : ℝ) (hq : 0 < q) (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (hAtom : ∀ s : ℝ≥0, M {(s : WithTop ℝ≥0)} = 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) :
    μ.prod M {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2} = 0 ∧
    (μ.prod M {p : Ω × WithTop ℝ≥0 | p.2 ≤ τ p.1} = 0 ↔
       ∀ᵐ w ∂μ, τ w = 0) := by sorry
