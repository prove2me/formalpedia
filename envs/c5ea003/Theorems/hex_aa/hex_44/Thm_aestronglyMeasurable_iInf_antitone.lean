-- Prove2me | Theorems.hex_aa.hex_44.Thm_aestronglyMeasurable_iInf_antitone
-- name    : aestronglyMeasurable_iInf_antitone
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:11.238369+00:00
-- url     : https://prove2.me/theorems/aa4403b3-abde-5677-96b7-66cf45e23ca1
-- title:
--   aestronglyMeasurable iInf antitone
-- statement:
--   Theorem `aestronglyMeasurable_iInf_antitone` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Order.Filter.Basic

set_option autoImplicit true

theorem aestronglyMeasurable_iInf_antitone
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : ℕ → MeasurableSpace α}
    (h_anti : Antitone m)  -- m N is decreasing in N
    (_h_le : ∀ N, m N ≤ m₀)  -- each m N is a sub-σ-algebra of the ambient
    (f : α → ℝ)
    (hf : ∀ N, @MeasureTheory.AEStronglyMeasurable α ℝ _ (m N) m₀ f μ) :
    @MeasureTheory.AEStronglyMeasurable α ℝ _ (⨅ N, m N) m₀ f μ := by sorry
