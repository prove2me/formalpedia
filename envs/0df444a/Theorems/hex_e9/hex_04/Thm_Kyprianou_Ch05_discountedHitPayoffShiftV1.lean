-- Prove2me | Theorems.hex_e9.hex_04.Thm_Kyprianou_Ch05_discountedHitPayoffShiftV1
-- name    : Kyprianou.Ch05.discountedHitPayoffShiftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:37:40.915588+00:00
-- url     : https://prove2.me/theorems/e9045013-18a5-5c2f-8b9e-30b446960b2a
-- title:
--   Pathwise discounted positive-time hitting payoff shift
-- statement:
--   Translate positive times after s by subtracting s. The exponential discount factors by exp(-s), and the spatial equality is equivalent to the shifted increment equality.
-- source:
--   Bretagnolle (1971), Theorem 3, discounted hitting argument

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitPayoffShiftV1
    (f : ℝ≥0 → ℝ) (s : ℝ≥0) (x : ℝ) :
    (⨆ t : Ioi s, if f t = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) =
      ENNReal.ofReal (Real.exp (-(s : ℝ))) *
        (⨆ u : Ioi (0 : ℝ≥0),
          if f (s + u) - f s = x - f s
          then ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0) := by sorry
