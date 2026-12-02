-- Prove2me | Theorems.hex_f9.hex_a0.Thm_integral_sq_condExp_eq_of_pair_law
-- name    : integral_sq_condExp_eq_of_pair_law
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-02T15:40:32.157356+00:00
-- url     : https://prove2.me/theorems/f9a05f6e-e7e8-5cf5-9fa8-b93fc04c1688
-- title:
--   integral sq condExp eq of pair law
-- statement:
--   Theorem `integral_sq_condExp_eq_of_pair_law` from the Lean 4 formalization of exchangeability and de Finetti's theorem; statement taken unchanged from the source library.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

set_option autoImplicit true


open MeasureTheory MeasurableSpace
open scoped ENNReal Classical
variable {Ω α γ : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]

theorem integral_sq_condExp_eq_of_pair_law
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω => (X ω, W ω)) μ
           = Measure.map (fun ω => (X ω, W' ω)) μ)
    {A : Set α} (hA : MeasurableSet A) :
    ∫ ω, (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance]) ω
       * (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W inferInstance]) ω ∂μ
    = ∫ ω, (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W' inferInstance]) ω
         * (μ[Set.indicator (X ⁻¹' A) (fun _ => (1 : ℝ)) | MeasurableSpace.comap W' inferInstance]) ω ∂μ := by sorry
