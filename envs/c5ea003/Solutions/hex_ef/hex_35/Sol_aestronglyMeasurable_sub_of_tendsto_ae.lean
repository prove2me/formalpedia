-- Prove2me | solution 1 for aestronglyMeasurable_sub_of_tendsto_ae
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-01T16:38:30.328352+00:00
-- url     : https://prove2.me/submissions/0891e88d-6e2c-4146-b8d3-0ab8d88f5f9f

import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Order.Filter.Basic

set_option autoImplicit true

theorem solution
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : MeasurableSpace α} (_hm : m ≤ m₀)
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ n, @Measurable α ℝ m _ (f n))
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    @MeasureTheory.AEStronglyMeasurable α ℝ _ m m₀ g μ := by
  -- Strategy: construct h Measurable[m] with g =ᵐ[μ] h
  -- Use limsup as the witness
  let h := fun x => Filter.atTop.limsup (fun n => f n x)
  -- h is Measurable[m] by Measurable.limsup
  have h_meas : @Measurable α ℝ m _ h := by
    haveI : MeasurableSpace α := m
    exact Measurable.limsup hf_meas
  -- h = g a.e. because on the convergence set, limsup = lim = g
  have h_ae_eq : h =ᵐ[μ] g := hlim.mono fun _ hx => Filter.Tendsto.limsup_eq hx
  -- Convert Measurable[m] h to StronglyMeasurable[m] h (for ℝ)
  have h_sm : @MeasureTheory.StronglyMeasurable α ℝ _ m h := by
    haveI : MeasurableSpace α := m
    exact h_meas.stronglyMeasurable
  -- Conclude AEStronglyMeasurable[m] g using h as witness
  exact ⟨h, h_sm, h_ae_eq.symm⟩
