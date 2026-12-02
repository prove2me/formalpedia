-- Prove2me | Theorems.hex_f4.hex_42.Thm_SquareMaximality_Rectangle_Entropy_parameterKernel_continuous_right
-- name    : SquareMaximality.Rectangle.Entropy.parameterKernel_continuous_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:19.220856+00:00
-- url     : https://prove2.me/theorems/f442e267-0c01-583d-8b14-9e46f4f8852f
-- title:
--   Entropy: parameter Kernel continuous right
-- statement:
--   The Entropy construction uses the parameter Kernel continuous right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L238-L244
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L238-L244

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

theorem SquareMaximality.Rectangle.Entropy.parameterKernel_continuous_right (u : ℝ) :
    Continuous (parameterKernel u) := by sorry
