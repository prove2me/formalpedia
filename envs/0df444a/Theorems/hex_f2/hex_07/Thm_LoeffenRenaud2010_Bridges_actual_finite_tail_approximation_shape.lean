-- Prove2me | Theorems.hex_f2.hex_07.Thm_LoeffenRenaud2010_Bridges_actual_finite_tail_approximation_shape
-- name    : LoeffenRenaud2010.Bridges.actual_finite_tail_approximation_shape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:01:55.945285+00:00
-- url     : https://prove2.me/theorems/f207815d-d212-5eca-bac4-45fe22fb692e
-- title:
--   The shifted jump and exponential approximation has a bounded log-convex tail
-- statement:
--   The truncation translates the strict tail and the Gaussian substitute adds an exponential tail, preserving log-convexity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Function

open Set MeasureTheory AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_tail_approximation_shape (ν : Measure ℝ) (δ r σ : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (hLC : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail ν)) :
    let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
    let T := fun x : ℝ => LoeffenRenaud2010.jumpTail η x + (σ^2*r^2/2)*Real.exp (-r*x)
    (∀ x ≥ 0, 0 ≤ T x) ∧ (∃ B : ℝ, ∀ x > 0, T x ≤ B) ∧ LoeffenRenaud2010.LogConvex T := by
  sorry
