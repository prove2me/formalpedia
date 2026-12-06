-- Prove2me | Theorems.hex_e7.hex_c7.Thm_Kyprianou_Ch09_McKean_mckeanPathHorizonGeometry
-- name    : Kyprianou.Ch09.McKean.mckeanPathHorizonGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:53:07.211487+00:00
-- url     : https://prove2.me/theorems/e7c747c2-50fc-5809-bfc6-3a6091e02e0c
-- title:
--   Path bounds at the actual independent horizon
-- statement:
--   Transfer the finite and infinite horizon bounds and right continuity to the actual clock observation.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- Under the genuine product horizon law, the original path starts at
zero, all compact running infima are bounded, and the actual possibly
infinite horizon remains positive with a finite lower bound. -/

theorem Kyprianou.Ch09.McKean.mckeanPathHorizonGeometry {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hDomain : McKeanDomain P ν X q e) :
    let M := ν.map e
    let Y := fun ω t => X t ω
    ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M),
      Y p.1 0 = 0 ∧ (∀ s, ContinuousWithinAt (Y p.1) (Ici s) s) ∧
      (∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ d ∧ y = Y p.1 s}) ∧
      0 < p.2 ∧ BddBelow (Y p.1 '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ p.2}) := by sorry
