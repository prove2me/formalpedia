-- Prove2me | Theorems.hex_28.hex_53.Thm_MeasureTheory_eLpNorm_lt_of_integral_sq_lt
-- name    : MeasureTheory.eLpNorm_lt_of_integral_sq_lt
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-02T15:41:11.50419+00:00
-- url     : https://prove2.me/theorems/2853ce6e-83ba-5a0c-8f0d-76f409c85326
-- title:
--   MeasureTheory.eLpNorm lt of integral sq lt
-- statement:
--   Theorem `MeasureTheory.eLpNorm_lt_of_integral_sq_lt` from the Lean 4 formalization of exchangeability and de Finetti's theorem; statement taken unchanged from the source library.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true


open MeasureTheory
open ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem MeasureTheory.eLpNorm_lt_of_integral_sq_lt
    [IsFiniteMeasure μ] {f : Ω → ℝ} {r : ℝ}
    (hf : MemLp f 2 μ) (hr : 0 < r)
    (h : ∫ ω, (f ω) ^ 2 ∂μ < r ^ 2) :
    eLpNorm f 2 μ < ENNReal.ofReal r := by sorry
