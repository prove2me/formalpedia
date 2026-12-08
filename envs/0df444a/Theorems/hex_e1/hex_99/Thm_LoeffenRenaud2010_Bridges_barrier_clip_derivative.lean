-- Prove2me | Theorems.hex_e1.hex_99.Thm_LoeffenRenaud2010_Bridges_barrier_clip_derivative
-- name    : LoeffenRenaud2010.Bridges.barrier_clip_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:53:59.755252+00:00
-- url     : https://prove2.me/theorems/e1992d93-cd8b-5753-b758-8f7f6fe49a35
-- title:
--   Clipping a tangent barrier candidate preserves its derivative at the barrier
-- statement:
--   The interior derivative matches the exterior unit slope at the tangent point.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_clip_derivative (g : ℝ → ℝ) (b : ℝ) (hg : HasDerivAt g 1 b)
    (hgd : ∀ t > 0, t < b → DifferentiableAt ℝ g t) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    (∀ t > 0, t < b → HasDerivAt v (deriv g t) t) ∧ (∀ t ≥ b, HasDerivAt v 1 t) := by
  sorry
