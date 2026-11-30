-- Prove2me | Theorems.hex_e3.hex_43.Thm_Kyprianou_Ch06_WorkerC_countableObservationPositiveSections
-- name    : Kyprianou.Ch06.WorkerC.countableObservationPositiveSections
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:08:29.253553+00:00
-- url     : https://prove2.me/theorems/e343983c-6c68-4ca3-bb9e-7fcf85df8008
-- title:
--   Countable deterministic observations detect positive measurable time sections
-- statement:
--   Given a jointly measurable set of time and sample points, a full-measure set of allowed deterministic times and countably many measurable windows, one countable subset of allowed times detects every positive-measure section in every window almost surely.
-- source:
--   Local-time observation grids; countable essential union and Fubini

import Theorems.hex_a6.hex_ce.Thm_Kyprianou_Ch06_WorkerC_countableEssentialEventCover
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Countably many deterministic observations from a full-measure set
detect every positive section in a countable family of windows. -/

theorem Kyprianou.Ch06.WorkerC.countableObservationPositiveSections {T Omega : Type} [MeasurableSpace T] [MeasurableSpace Omega]
    (mu : Measure T) [SFinite mu] (P : Measure Omega) [IsProbabilityMeasure P]
    (C : Set (T × Omega)) (hC : MeasurableSet C)
    (G : Set T) (hG : ∀ᵐ t ∂mu, t ∈ G)
    (J : Nat → Set T) (hJ : ∀ n, MeasurableSet (J n)) :
    ∃ D : Set T, D.Countable ∧ D ⊆ G ∧
      ∀ᵐ w ∂P, ∀ n, 0 < mu ({t | (t,w) ∈ C} ∩ J n) →
        ∃ t ∈ D, t ∈ J n ∧ (t,w) ∈ C := by
  sorry
