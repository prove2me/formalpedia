-- Prove2me | Theorems.hex_ec.hex_36.Thm_Kyprianou_Ch09_boundedMartingaleOptionalWithLocalEnvelopeV1
-- name    : Kyprianou.Ch09.boundedMartingaleOptionalWithLocalEnvelopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:35:29.421074+00:00
-- url     : https://prove2.me/theorems/ec3663d8-7ce0-56b6-8457-07e5d92a1ea3
-- title:
--   Bounded optional sampling with a local path envelope
-- statement:
--   A right-continuous martingale stopped at a bounded stopping time is integrable and preserves its initial expectation when there is an integrable envelope from the stopping time through one unit later.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_3b.hex_a4.Thm_AvramDividend_Classical_dyadic_ceiling_index_sublevel_measurable

open MeasureTheory Set Filter Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.boundedMartingaleOptionalWithLocalEnvelopeV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Martingale Z F P)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ w, τ w ≤ T)
    (M : Ω → ℝ) (hM : Integrable M P)
    (hDom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w ≤ t → t ≤ τ w + 1 → ‖Z t w‖ ≤ M w) :
    Integrable (fun w => Z (τ w) w) P ∧
      (∫ w, Z (τ w) w ∂P) = ∫ w, Z 0 w ∂P := by sorry
