-- Prove2me | Theorems.hex_e0.hex_5c.Thm_LoeffenRenaud2010_Bridges_positive_bounded_log_convex_tilt_integrable
-- name    : LoeffenRenaud2010.Bridges.positive_bounded_log_convex_tilt_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:08:32.057758+00:00
-- url     : https://prove2.me/theorems/e05c063e-121b-5c75-8aa1-9bed44c92da0
-- title:
--   Bounded nonnegative log-convex kernels have integrable positive exponential tilts
-- statement:
--   Measurability follows from continuity on positive reserves, and a bounded kernel is dominated by a constant times the integrable tilt.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_bounded_log_convex_tilt_integrable (f : ℝ → ℝ)
    (hpos : ∀ x > 0, 0 ≤ f x) (hBound : ∃ B, ∀ x > 0, f x ≤ B)
    (hLC : LoeffenRenaud2010.LogConvex f) :
    Measurable (fun x : ℝ => if 0 < x then f x else 0) ∧
      ∀ θ > 0, IntegrableOn (fun x => Real.exp (-θ*x)*f x) (Ioi 0) := by
  sorry
