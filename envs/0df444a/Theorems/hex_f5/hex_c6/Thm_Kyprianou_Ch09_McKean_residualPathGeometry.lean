-- Prove2me | Theorems.hex_f5.hex_c6.Thm_Kyprianou_Ch09_McKean_residualPathGeometry
-- name    : Kyprianou.Ch09.McKean.residualPathGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:54:37.480419+00:00
-- url     : https://prove2.me/theorems/f5c6ea9e-72e3-5c8d-a444-e9023eb1324b
-- title:
--   Translation of the remaining time interval
-- statement:
--   Translate a surviving time interval by its finite initial segment, including an infinite terminal horizon.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Translating the path after a finite time preserves right continuity
and the needed finite/residual-horizon lower bounds. -/

theorem Kyprianou.Ch09.McKean.residualPathGeometry (f : ℝ≥0 → ℝ) (t : ℝ≥0) (T : WithTop ℝ≥0)
    (ht : (t : WithTop ℝ≥0) ≤ T)
    (hf : ∀ s, ContinuousWithinAt f (Ici s) s)
    (hF : ∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ d ∧ y = f s})
    (hT : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let g := fun u : ℝ≥0 => f (t+u) - f t
    g 0 = 0 ∧ (∀ u, ContinuousWithinAt g (Ici u) u) ∧
      (∀ d : ℝ≥0, BddBelow {y : ℝ | ∃ u : ℝ≥0, u ≤ d ∧ y = g u}) ∧
      BddBelow (g '' {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T - (t : WithTop ℝ≥0)}) := by sorry
