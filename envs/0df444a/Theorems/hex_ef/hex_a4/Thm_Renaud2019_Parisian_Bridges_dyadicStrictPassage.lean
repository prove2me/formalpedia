-- Prove2me | Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
-- name    : Renaud2019.Parisian.Bridges.dyadicStrictPassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:32.981299+00:00
-- url     : https://prove2.me/theorems/efa4cb34-cb0d-5818-ac8f-d9b92bd4338b
-- title:
--   Measurable dyadic upcrossing on path space
-- statement:
--   Strict upcrossing is detected by countable dyadic probes because each crossing persists to the right on a right-continuous path.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.dyadicStrictPassage :
    ∃ τ : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable τ ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ a : ℝ, τ (a,f) = ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞) := by sorry
