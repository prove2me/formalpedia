-- Prove2me | Theorems.hex_ef.hex_35.Thm_aestronglyMeasurable_sub_of_tendsto_ae
-- name    : aestronglyMeasurable_sub_of_tendsto_ae
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:11.991966+00:00
-- url     : https://prove2.me/theorems/ef353a07-cbb9-53e8-9842-7e4617ccff91
-- title:
--   aestronglyMeasurable sub of tendsto ae
-- statement:
--   Theorem `aestronglyMeasurable_sub_of_tendsto_ae` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Order.Filter.Basic

set_option autoImplicit true

theorem aestronglyMeasurable_sub_of_tendsto_ae
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : MeasurableSpace α} (_hm : m ≤ m₀)
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ n, @Measurable α ℝ m _ (f n))
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    @MeasureTheory.AEStronglyMeasurable α ℝ _ m m₀ g μ := by sorry
