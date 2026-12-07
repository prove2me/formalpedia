-- Prove2me | Theorems.hex_e4.hex_51.Thm_Kyprianou_Ch10_Grey_integer_stabilization_from_small_changes
-- name    : Kyprianou.Ch10.Grey.integer_stabilization_from_small_changes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:17:56.513495+00:00
-- url     : https://prove2.me/theorems/e451199a-53da-5000-beec-8f2434ce692b
-- title:
--   Monotone integer-time processes stabilize when later change probabilities vanish
-- statement:
--   The countable union of later changes is bounded by the same tail bound using monotonicity; the intersection of these events is null.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem Kyprianou.Ch10.Grey.integer_stabilization_from_small_changes {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℝ≥0∞)
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => Z n w))
    (e : ℕ → ℝ≥0∞) (hE : Tendsto e atTop (nhds 0))
    (hDiff : ∀ n k : ℕ, n ≤ k → P {w | Z n w ≠ Z k w} ≤ e n) :
    ∀ᵐ w ∂P, ∃ n : ℕ, ∀ k ≥ n, Z k w = Z n w := by sorry
