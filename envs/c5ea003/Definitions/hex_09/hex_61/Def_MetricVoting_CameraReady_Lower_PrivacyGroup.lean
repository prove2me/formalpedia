-- Prove2me | Definitions.hex_09.hex_61.Def_MetricVoting_CameraReady_Lower_PrivacyGroup
-- name    : MetricVoting_CameraReady_Lower_PrivacyGroup
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:55:20.835479+00:00
-- url     : https://prove2.me/theorems/096169f6-42d2-53b1-9afb-e51b5428ea9d
-- title:
--   Winner privacy under group replacements
-- statement:
--   Iterates the privacy inequalities for single-ranking replacements over a group of voters.

import Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy
import Mathlib.Tactic

set_option autoImplicit false

namespace MetricVoting.CameraReady.Lower

universe u v

noncomputable section

theorem group_event_bound {V : Type u} {C : Type v} [Fintype C]
    (F : VotingRule V C) {t δ : ℝ} (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (step : ∀ σ τ : Profile V C, σ.ReplacementAdjacent τ → ∀ E : Set C,
      releasedWinnerProbability (F σ) E ≤ t * releasedWinnerProbability (F τ) E + δ)
    (σ τ : Profile V C) (D : Finset V) {b : ℕ} (hcard : D.card ≤ b)
    (hsame : ∀ v, v ∉ D → σ v = τ v) (E : Set C) :
    releasedWinnerProbability (F σ) E ≤
      t ^ b * releasedWinnerProbability (F τ) E + δ * ∑ j ∈ Finset.range b, t ^ j := by
  classical
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have bounded : ∀ (D : Finset V) (τ : Profile V C), (∀ v, v ∉ D → σ v = τ v) →
      releasedWinnerProbability (F σ) E ≤
        t ^ D.card * releasedWinnerProbability (F τ) E +
          δ * ∑ j ∈ Finset.range D.card, t ^ j := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro τ h
      have heq : σ = τ := funext fun v => h v (by simp)
      simp [heq]
    | @insert i D hi ih =>
      intro τ h
      let ρ : Profile V C := Function.update τ i (σ i)
      have hρ : ∀ v, v ∉ D → σ v = ρ v := by
        intro v hv
        by_cases hvi : v = i
        · simp [ρ, hvi]
        · simpa [ρ, Function.update_of_ne hvi] using h v (by simp [hvi, hv])
      have hstep : releasedWinnerProbability (F ρ) E ≤
          t * releasedWinnerProbability (F τ) E + δ := by
        by_cases heq : σ i = τ i
        · have hρτ : ρ = τ := by simp [ρ, heq]
          rw [hρτ]
          have hz := Lottery.eventProbability_nonneg (F τ) E
          change 0 ≤ releasedWinnerProbability (F τ) E at hz
          nlinarith [mul_nonneg (sub_nonneg.mpr ht) hz]
        · apply step ρ τ _ E
          exact ⟨i, by simpa [ρ] using heq, fun v hv => Function.update_of_ne hv _ _⟩
      rw [Finset.card_insert_of_notMem hi, Finset.sum_range_succ, pow_succ]
      calc
        _ ≤ t ^ D.card * releasedWinnerProbability (F ρ) E + _ := ih ρ hρ
        _ ≤ t ^ D.card * (t * releasedWinnerProbability (F τ) E + δ) + _ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hstep (pow_nonneg ht0 _)) _
        _ = _ := by ring
  refine (bounded D τ hsame).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hcard)
      (Lottery.eventProbability_nonneg _ _)
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
        (fun i _ _ => pow_nonneg ht0 i)) hδ

end

end MetricVoting.CameraReady.Lower


