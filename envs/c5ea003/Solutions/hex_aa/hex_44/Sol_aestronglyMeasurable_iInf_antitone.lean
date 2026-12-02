-- Prove2me | solution 1 for aestronglyMeasurable_iInf_antitone
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-01T16:38:06.331047+00:00
-- url     : https://prove2.me/submissions/2b7cdfd9-12e0-4a90-b7a7-b719f1552912

import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Order.Filter.Basic

set_option autoImplicit true

theorem solution
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : ℕ → MeasurableSpace α}
    (h_anti : Antitone m)  -- m N is decreasing in N
    (_h_le : ∀ N, m N ≤ m₀)  -- each m N is a sub-σ-algebra of the ambient
    (f : α → ℝ)
    (hf : ∀ N, @MeasureTheory.AEStronglyMeasurable α ℝ _ (m N) m₀ f μ) :
    @MeasureTheory.AEStronglyMeasurable α ℝ _ (⨅ N, m N) m₀ f μ := by
  -- Strategy: Use liminf of witnesses to construct a common representative
  -- that is measurable with respect to ⨅ N, m N.

  -- Step 1: Extract strongly measurable representatives for each N
  let g : ℕ → α → ℝ := fun N => (hf N).mk f
  have hg_sm : ∀ N, @MeasureTheory.StronglyMeasurable α ℝ _ (m N) (g N) :=
    fun N => (hf N).stronglyMeasurable_mk
  have hg_meas : ∀ N, @Measurable α ℝ (m N) _ (g N) :=
    fun N => (hg_sm N).measurable
  have hg_ae : ∀ N, f =ᵐ[μ] g N := fun N => (hf N).ae_eq_mk

  -- Step 2: Define h as the liminf of the g N
  let h : α → ℝ := fun x => Filter.liminf (fun N => g N x) Filter.atTop

  -- Step 3: Show h is Measurable[⨅ N, m N]
  -- This means: for each N, h is Measurable[m N]
  have h_meas_each : ∀ N, @Measurable α ℝ (m N) _ h := by
    intro N
    -- Key: liminf (g n) = liminf (g (n + N)) by Filter.liminf_nat_add
    -- And for n ≥ 0, g (n + N) is Measurable[m (n + N)] ≤ Measurable[m N] (by antitonicity)
    have h_shift : h = fun x => Filter.liminf (fun n => g (n + N) x) Filter.atTop := by
      funext x
      exact (Filter.liminf_nat_add (fun n => g n x) N).symm
    rw [h_shift]
    -- Now show liminf of g (n + N) is Measurable[m N]
    -- Each g (n + N) is Measurable[m (n + N)], and m (n + N) ≤ m N by antitonicity
    have hg_meas_shifted : ∀ n, @Measurable α ℝ (m N) _ (g (n + N)) :=
      fun n => (hg_meas (n + N)).mono (h_anti (Nat.le_add_left N n)) le_rfl
    haveI : MeasurableSpace α := m N
    exact Measurable.liminf hg_meas_shifted

  -- Now conclude Measurable[⨅ N, m N] h
  have h_meas : @Measurable α ℝ (⨅ N, m N) _ h := by
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    exact fun N => h_meas_each N hs

  -- Step 4: Show f =ᵐ h
  -- On the set where f = g N for all N, we have h = f
  have h_ae_eq : f =ᵐ[μ] h := by
    have h_all_eq : ∀ᵐ x ∂μ, ∀ N, f x = g N x := MeasureTheory.ae_all_iff.mpr hg_ae
    filter_upwards [h_all_eq] with x hx
    -- At x, f x = g N x for all N, so liminf (g N x) = f x
    simp [h, fun N => (hx N).symm, Filter.liminf_const]

  -- Step 5: Convert Measurable to StronglyMeasurable (for ℝ)
  have h_sm : @MeasureTheory.StronglyMeasurable α ℝ _ (⨅ N, m N) h := by
    haveI : MeasurableSpace α := ⨅ N, m N
    exact h_meas.stronglyMeasurable

  -- Step 6: Conclude AEStronglyMeasurable
  exact ⟨h, h_sm, h_ae_eq⟩
