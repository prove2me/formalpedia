-- Prove2me | Theorems.hex_10.hex_a0.Thm_MeasureTheory_eLpNorm_two_sq_eq_integral_sq
-- name    : MeasureTheory.eLpNorm_two_sq_eq_integral_sq
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:11.358161+00:00
-- url     : https://prove2.me/theorems/10a0a28a-0733-5615-9d65-d1ac2cfb76c8
-- title:
--   MeasureTheory.eLpNorm two sq eq integral sq
-- statement:
--   Theorem `MeasureTheory.eLpNorm_two_sq_eq_integral_sq` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true

theorem MeasureTheory.eLpNorm_two_sq_eq_integral_sq
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by sorry
