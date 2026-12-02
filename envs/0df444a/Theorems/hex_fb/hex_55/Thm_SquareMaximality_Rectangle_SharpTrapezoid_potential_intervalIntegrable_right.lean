-- Prove2me | Theorems.hex_fb.hex_55.Thm_SquareMaximality_Rectangle_SharpTrapezoid_potential_intervalIntegrable_right
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.potential_intervalIntegrable_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:47.290128+00:00
-- url     : https://prove2.me/theorems/fb552d03-28ef-503c-936d-28c378f0e4bf
-- title:
--   Sharp Trapezoid: potential interval Integrable right
-- statement:
--   For fixed first coordinate, the logarithmic potential is integrable
--   despite the single corner singularity at `(0,0)`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L473-L484
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L473-L484

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy

theorem SquareMaximality.Rectangle.SharpTrapezoid.potential_intervalIntegrable_right (x : ℝ) :
    IntervalIntegrable (potential x) volume (0 : ℝ) 1 := by sorry
