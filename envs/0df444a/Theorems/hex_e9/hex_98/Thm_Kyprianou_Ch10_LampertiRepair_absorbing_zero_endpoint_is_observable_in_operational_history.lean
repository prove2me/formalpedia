-- Prove2me | Theorems.hex_e9.hex_98.Thm_Kyprianou_Ch10_LampertiRepair_absorbing_zero_endpoint_is_observable_in_operational_history
-- name    : Kyprianou.Ch10.LampertiRepair.absorbing_zero_endpoint_is_observable_in_operational_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:49:52.331244+00:00
-- url     : https://prove2.me/theorems/e99879e8-e3ff-5526-ae4e-8f05df240e81
-- title:
--   The first absorbing zero endpoint is observable in the operational history
-- statement:
--   Past rational zero observations detect strict precedence; the current zero observation detects contact at the current time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.absorbing_zero_endpoint_is_observable_in_operational_history {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ≥0∞)
    (had : ∀ s, Measurable[F s] (H s))
    (L : Ω → ℝ≥0∞)
    (hL : ∀ s w, H s w = 0 ↔ L w ≤ (s : ℝ≥0∞)) (a : ℝ≥0) :
    MeasurableSet[F a] {w | L w < (a : ℝ≥0∞)} ∧
      MeasurableSet[F a] {w | (a : ℝ≥0∞) ≤ L w} ∧
      MeasurableSet[F a] {w | L w ≤ (a : ℝ≥0∞)} := by sorry
