-- Prove2me | Theorems.hex_e4.hex_84.Thm_SquareMaximality_Rectangle_Entropy_integral_parameterKernel_eq_rationalKernel
-- name    : SquareMaximality.Rectangle.Entropy.integral_parameterKernel_eq_rationalKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:36.665043+00:00
-- url     : https://prove2.me/theorems/e484e647-a5b2-5a67-80b9-073853c5629c
-- title:
--   Entropy: integral parameter Kernel eq rational Kernel
-- statement:
--   Exact equality of the two inner integrals, including the removable
--   parameter value `u = 0`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L298-L306
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L298-L306

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid

theorem SquareMaximality.Rectangle.Entropy.integral_parameterKernel_eq_rationalKernel (u : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, parameterKernel u θ) =
      ∫ v in (0 : ℝ)..1, rationalKernel u v := by sorry
