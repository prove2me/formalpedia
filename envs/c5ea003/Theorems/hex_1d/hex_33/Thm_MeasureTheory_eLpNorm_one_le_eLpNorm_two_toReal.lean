-- Prove2me | Theorems.hex_1d.hex_33.Thm_MeasureTheory_eLpNorm_one_le_eLpNorm_two_toReal
-- name    : MeasureTheory.eLpNorm_one_le_eLpNorm_two_toReal
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-02T15:32:37.377659+00:00
-- url     : https://prove2.me/theorems/1d33177c-e29f-507a-9af8-51b9a4baaf1e
-- title:
--   MeasureTheory.eLpNorm one le eLpNorm two toReal
-- statement:
--   Theorem `MeasureTheory.eLpNorm_one_le_eLpNorm_two_toReal` from the Lean 4 formalization of exchangeability and de Finetti's theorem; statement taken unchanged from the source library.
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

theorem MeasureTheory.eLpNorm_one_le_eLpNorm_two_toReal
    [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hL1 : Integrable f μ) (hL2 : MemLp f 2 μ) :
    (∫ ω, |f ω| ∂μ) ≤ (eLpNorm f 2 μ).toReal := by sorry
