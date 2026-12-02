-- Prove2me | Theorems.hex_ea.hex_aa.Thm_SquareMaximality_Rectangle_SharpTrapezoid_halfGridLogSum_eq
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.halfGridLogSum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:24.544157+00:00
-- url     : https://prove2.me/theorems/eaaa6f45-de37-527e-8a4b-8e0b560356c3
-- title:
--   Sharp Trapezoid: half Grid Log Sum eq
-- statement:
--   Exact logarithmic form of the Chebyshev/trapezoidal filter.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L177-L252
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L177-L252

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

theorem SquareMaximality.Rectangle.SharpTrapezoid.halfGridLogSum_eq (n : ℕ) {z : ℝ} (hz : 0 < z) :
    halfGridLogSum n z =
      ((n : ℝ) + 1) * (z - Real.log 2) +
        Real.log (1 - Real.exp (-2 * (((n : ℝ) + 1) * z))) := by sorry
