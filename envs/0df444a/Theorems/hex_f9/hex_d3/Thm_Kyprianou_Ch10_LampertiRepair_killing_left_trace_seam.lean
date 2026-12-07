-- Prove2me | Theorems.hex_f9.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_killing_left_trace_seam
-- name    : Kyprianou.Ch10.LampertiRepair.killing_left_trace_seam
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:28:53.928324+00:00
-- url     : https://prove2.me/theorems/f9d3fc77-2e07-567b-aa5f-390638a01397
-- title:
--   The stopped encoded real path determines its left limit at killing
-- statement:
--   Take the limit along countably sampled locations before the measurable first cemetery.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.killing_left_trace_seam (k : ℕ → ℝ≥0 → ℕ) (d : ℕ → ℕ → ℝ≥0)
    (hk : ∀ n, Measurable (k n))
    (hGrid : ∀ s : ℝ≥0, 0 < s →
      (∀ n, d n (k n s) < s) ∧ Tendsto (fun n => d n (k n s)) atTop (𝓝[<] s))
    (L : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (hL : Measurable L) :
    let seam (p : ℝ≥0 → ℝ × ℝ) := limsup
      (fun n => (p (d n (k n (L p).toNNReal))).1) atTop
    Measurable seam ∧
    ∀ (f : ℝ≥0 → ℝ) (s : ℝ≥0) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : ℝ≥0) := if t < s then (f t,0) else (0,1)
      L p = (s : ℝ≥0∞) → seam p = v := by sorry
