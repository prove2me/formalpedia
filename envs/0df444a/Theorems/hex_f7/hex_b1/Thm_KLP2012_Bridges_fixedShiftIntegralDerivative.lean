-- Prove2me | Theorems.hex_f7.hex_b1.Thm_KLP2012_Bridges_fixedShiftIntegralDerivative
-- name    : KLP2012.Bridges.fixedShiftIntegralDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:10.962103+00:00
-- url     : https://prove2.me/theorems/f7b1aaef-e47a-5783-a8ce-af2e72aa131d
-- title:
--   Differentiate a fixed compact integral of translated positive-reserve values
-- statement:
--   For a reserve strictly above the integration cutoff, all translated arguments remain in a compact subset of positive reserves. Bound the derivative uniformly there and differentiate by domination.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.fixedShiftIntegralDerivative (f w : ℝ → ℝ) (hfM : Measurable f) (hw : Measurable w)
    (hC : ContDiffOn ℝ 1 f (Ioi (0:ℝ))) (b : ℝ)
    (hi : IntegrableOn w (Ioo (0:ℝ) b))
    (x : ℝ) (hx : b<x) (hb : 0≤b) :
    HasDerivAt (fun t=>∫ y in Ioo (0:ℝ) b,w y*f (t-y))
      (∫ y in Ioo (0:ℝ) b,w y*deriv f (x-y)) x  := by sorry
