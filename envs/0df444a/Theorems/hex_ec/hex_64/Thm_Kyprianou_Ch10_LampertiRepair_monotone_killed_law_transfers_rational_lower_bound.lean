-- Prove2me | Theorems.hex_ec.hex_64.Thm_Kyprianou_Ch10_LampertiRepair_monotone_killed_law_transfers_rational_lower_bound
-- name    : Kyprianou.Ch10.LampertiRepair.monotone_killed_law_transfers_rational_lower_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:11.959544+00:00
-- url     : https://prove2.me/theorems/ec646d9a-f329-595d-8749-b069fab0e941
-- title:
--   Transfer the monotone driver lower bound to rational live samples
-- statement:
--   The equal encoded path laws transfer each measurable rational lower bound and then a countable intersection.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.monotone_killed_law_transfers_rational_lower_bound {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) (V : Ω → ℝ≥0 → ℝ × ℝ) (hV : Measurable V)
    (X : ℝ≥0 → ξ → ℝ) (ζ : ξ → ℝ≥0∞)
    (x : ℝ)
    (hG : Measurable (fun z : ξ => fun t : ℝ≥0 =>
      if (t : ℝ≥0∞) < ζ z then ((X t z,0) : ℝ × ℝ) else (0,1)))
    (hEq : P.map V = Q.map (fun z : ξ => fun t : ℝ≥0 =>
      if (t : ℝ≥0∞) < ζ z then ((X t z,0) : ℝ × ℝ) else (0,1)))
    (hMono : ∀ᵐ z ∂Q, X 0 z = x ∧ Monotone (fun t => X t z)) :
    ∀ᵐ w ∂P, ∀ q : ℚ, (V w (Real.toNNReal (q : ℝ))).2 = 0 →
      x ≤ (V w (Real.toNNReal (q : ℝ))).1 := by
  sorry
