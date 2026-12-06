-- Prove2me | Theorems.hex_df.hex_bc.Thm_Kyprianou_Ch09_boundedRightContinuousSupermartingaleStoppingV1
-- name    : Kyprianou.Ch09.boundedRightContinuousSupermartingaleStoppingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:31:02.765066+00:00
-- url     : https://prove2.me/theorems/dfbcc887-523d-5f98-97b0-98d7be64637e
-- title:
--   Bounded optional sampling for nonnegative right-continuous supermartingales
-- statement:
--   A bounded stop of a nonnegative supermartingale with almost surely right-continuous paths is integrable and its expectation does not exceed its initial expectation.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
import Theorems.hex_b1.hex_47.Thm_Kyprianou_Ch09_nonnegativeLimitExpectationLeV1
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_3b.hex_a4.Thm_AvramDividend_Classical_dyadic_ceiling_index_sublevel_measurable

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.boundedRightContinuousSupermartingaleStoppingV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Supermartingale Z F P)
    (hn : ∀ t w, 0 ≤ Z t w)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0)
    (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => Z (τ w) w) P ∧
      (∫ w, Z (τ w) w ∂P) ≤ ∫ w, Z 0 w ∂P := by sorry
