-- Prove2me | Theorems.hex_e3.hex_04.Thm_Noba2018_Periodic_remove_upper_cap_from_closed_stopped_budget
-- name    : Noba2018.Periodic.remove_upper_cap_from_closed_stopped_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:28:40.778394+00:00
-- url     : https://prove2.me/theorems/e3048d30-9416-5f0d-9b73-c1afbb3c5a13
-- title:
--   Remove upper cap from closed stopped budget
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model


open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem right_continuous_left_limits_bounded_on_window (U : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt U (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto U (𝓝[<] t) (𝓝 l)) (H : ℝ≥0) :
    ∃ B, 0 ≤ B ∧ ∀ t ≤ H, ‖U t‖ ≤ B := by
  have hLoc (t : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∃ e > 0, ∀ s ∈ ball t e, ‖U s‖ ≤ B := by
    obtain ⟨l,hl⟩ : ∃ l : ℝ, Tendsto U (𝓝[<] t) (𝓝 l) := by
      by_cases ht : 0 < t
      · exact hL t ht
      · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
        subst t
        have hI : Iio (0 : ℝ≥0) = ∅ := by ext s; simp
        exact ⟨0, by simp⟩
    let B := max ‖U t‖ ‖l‖ + 1
    have hbound (y : ℝ) (hy : ‖y‖ ≤ max ‖U t‖ ‖l‖) : {x : ℝ | ‖x‖ ≤ B} ∈ 𝓝 y := by
      have hY : ‖y‖ < B := hy.trans_lt (lt_add_one _)
      have hopen : IsOpen {x : ℝ | ‖x‖ < B} := isOpen_lt continuous_norm continuous_const
      exact mem_of_superset (hopen.mem_nhds hY) (fun x hx => (show ‖x‖ < B from hx).le)
    have Hr : ∀ᶠ s in 𝓝[Ici t] t, ‖U s‖ ≤ B := (hR t).tendsto (hbound _ (le_max_left _ _))
    have Hl : ∀ᶠ s in 𝓝[<] t, ‖U s‖ ≤ B := hl (hbound _ (le_max_right _ _))
    have he : ∀ᶠ s in 𝓝 t, ‖U s‖ ≤ B := by
      rw [← nhdsWithin_univ t, ← Iio_union_Ici (a := t), nhdsWithin_union, eventually_sup]
      exact ⟨Hl,Hr⟩
    obtain ⟨e,he0,he⟩ := Metric.eventually_nhds_iff.1 he
    exact ⟨B,by dsimp [B]; positivity,e,he0,he⟩
  choose B hB e he0 he using hLoc
  obtain ⟨W,hW⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) H)).elim_finite_subcover
    (fun t => ball t (e t)) (fun _ => isOpen_ball)
    (fun t _ => mem_iUnion.2 ⟨t,mem_ball_self (he0 t)⟩)
  refine ⟨∑ t ∈ W, B t,Finset.sum_nonneg fun t _ => hB t,fun t ht => ?_⟩
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.1 (hW (show t ∈ Icc 0 H from ⟨zero_le,ht⟩))
  exact (he i t hit).trans (Finset.single_le_sum (fun j _ => hB j) hi)

theorem finite_min_stop_clock_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (τ σ : Ω → ℝ≥0∞)
    (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ) (H : ℝ≥0) :
    let τR := fun ω => min (τ ω) (σ ω)
    let θ := fun ω => (min (H : ℝ≥0∞) (τR ω)).toNNReal
    IsStoppingTime F τR ∧ Measurable θ ∧ (∀ ω, θ ω ≤ H) ∧
      (∀ s : ℝ≥0, MeasurableSet[F s] {ω | s < θ ω}) ∧
      (∀ ω, (θ ω : ℝ≥0∞) = min (H : ℝ≥0∞) (τR ω)) := by
  dsimp only
  let τR := fun ω => min (τ ω) (σ ω)
  let θ := fun ω => (min (H : ℝ≥0∞) (τR ω)).toNNReal
  have he (ω : Ω) : (θ ω : ℝ≥0∞) = min (H : ℝ≥0∞) (τR ω) :=
    ENNReal.coe_toNNReal (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.coe_lt_top))
  have hs : IsStoppingTime F τR := by
    intro t
    have H' : {ω | τR ω ≤ (t : ℝ≥0∞)} = {ω | τ ω ≤ (t : ℝ≥0∞)} ∪ {ω | σ ω ≤ (t : ℝ≥0∞)} := by
      ext ω
      change min (τ ω) (σ ω) ≤ (t : ℝ≥0∞) ↔ _
      exact min_le_iff
    exact H' ▸ (hτ t).union (hσ t)
  have hθF (s : ℝ≥0) : MeasurableSet[F s] {ω | θ ω ≤ s} := by
    have H' : {ω | θ ω ≤ s} = {ω | (H : ℝ≥0∞) ≤ (s : ℝ≥0∞)} ∪ {ω | τR ω ≤ (s : ℝ≥0∞)} := by
      ext ω
      simp only [mem_ofPred_eq,mem_union,← ENNReal.coe_le_coe,he,min_le_iff]
    exact H' ▸ (MeasurableSet.const _).union (hs s)
  refine ⟨hs, ?_,fun ω => ENNReal.coe_le_coe.1 ((he ω).trans_le (min_le_left _ _)),?_,he⟩
  · apply measurable_of_Iic
    intro s
    exact F.le s _ (hθF s)
  · intro s
    have H' : {ω | s < θ ω} = {ω | θ ω ≤ s}ᶜ := by ext ω; simp [not_le]
    exact H' ▸ MeasurableSet.compl (hθF s)

private theorem finite_budget_of_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : ℕ → Ω → ℝ≥0∞) (V : Ω → ℝ≥0∞) (B : ℕ → ℝ≥0∞) (b : ℝ≥0∞)
    (hW : ∀ n, AEMeasurable (W n) P)
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (V ω)))
    (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ n, (∫⁻ ω, W n ω ∂P) ≤ B n) :
    (∫⁻ ω, V ω ∂P) ≤ b := by
  calc
    _ = ∫⁻ ω, liminf (fun n => W n ω) atTop ∂P :=
      lintegral_congr_ae (hV.mono fun ω hω => hω.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, W n ω ∂P) atTop := lintegral_liminf_le' hW
    _ ≤ liminf B atTop := liminf_le_liminf (Eventually.of_forall h)
    _ = b := hB.liminf_eq

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.remove_upper_cap_from_closed_stopped_budget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ t, Measurable (U t))
    (hRight : ∀ ω t, ContinuousWithinAt (U · ω) (Ici t) t)
    (hLeft : ∀ ω t, 0 < t → ∃ l, Tendsto (U · ω) (𝓝[<] t) (𝓝 l))
    (T : ℕ → Ω → ℝ≥0) (hT : ∀ i, Measurable (T i))
    (a : ℕ → Ω → ℝ) (ha : ∀ i, Measurable (a i))
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (H : ℝ≥0) (x q : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    let σ := fun R ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)
    (∀ R, IsStoppingTime 𝓕 (σ R)) →
    (∀ R > x, (∫⁻ ω,
      (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ min (τ ω) (σ R ω) then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
      (if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ R ω then
        ENNReal.ofReal (Real.exp (-q*(H : ℝ))*f (U H ω)) else 0) ∂P) ≤ ENNReal.ofReal (f x)) →
    (∫⁻ ω,
      (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ τ ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
      (if (H : ℝ≥0∞) < τ ω then ENNReal.ofReal (Real.exp (-q*(H : ℝ))*f (U H ω)) else 0) ∂P) ≤
      ENNReal.ofReal (f x) := by sorry
