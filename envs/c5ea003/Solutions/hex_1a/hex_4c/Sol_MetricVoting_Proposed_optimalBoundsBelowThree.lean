-- Prove2me | solution 1 for MetricVoting.Proposed.optimalBoundsBelowThree
-- status  : ACCEPTED   (prove)
-- author  : @ssakaue
-- created : 2026-12-04T07:37:51.882958+00:00
-- url     : https://prove2.me/submissions/e022b410-75d8-409b-997c-dc482cac35c7

import Theorems.hex_b8.hex_f8.Thm_MetricVoting_Proposed_subtractedExponentialUpperBound
import Theorems.hex_8f.hex_fb.Thm_MetricVoting_Proposed_sensitivityLowerBound
import Theorems.hex_e9.hex_6e.Thm_MetricVoting_Proposed_privacyLowerBound

set_option autoImplicit false

namespace MetricVoting.Proposed

universe v

noncomputable section



end

end MetricVoting.Proposed

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v


theorem solution :
    ∃ (F : OrdinalRule.{v}) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ α : ℝ, 0 < α → α ≤ paperGap →
        ∃ (a b : ℝ) (M N : ℕ), 0 < a ∧ 0 < b ∧ 2 ≤ N ∧
          ∀ (C : Type v) [Fintype C] [Nonempty C], M ≤ Fintype.card C →
            HasDistortionAtMost (F C) (3 - α) ∧
            ∀ (V : Type) [Fintype V] [Nonempty V],
              let n := Fintype.card V
              let r := logRate (Fintype.card C) n
              (∀ hn : 2 ≤ n,
                DeletionSensitivityAtMost (F C) V hn (A * min 1 r) ∧
                ∀ G : RuleFamily.{0, v} C, HasDistortionAtMost G (3 - α) →
                  ENNReal.ofReal (a * min 1 r) ≤ Sensitivity.worstCaseSensitivity G n hn) ∧
              (N ≤ n →
                ApproxDifferentiallyPrivate (RuleFamily.fixed (V := V) (F C))
                  (B * r) (1 / (n : ℝ)) ∧
                ∀ G : RuleFamily.{0, v} C, HasDistortionAtMost G (3 - α) →
                  ∀ ε : ℝ, WinnerDP G n Fintype.card_pos ε (1 / (n : ℝ)) → b * r ≤ ε) := by
  obtain ⟨F, _, hF⟩ := subtractedExponentialUpperBound.{v}
  obtain ⟨A, B, N₀, hA, hB, hN₀, hupper⟩ := hF
  refine ⟨F, A, B, hA, hB, ?_⟩
  intro α hα hgap
  have hα₂ : α ≤ 2 := by
    unfold paperGap at hgap
    linarith only [hgap, Upstream.absoluteGoodListGap_mem.2]
  obtain ⟨a, M₁, ha, hS⟩ := sensitivityLowerBound.{v} α hα hα₂
  obtain ⟨b, M₂, N₁, hb, hP⟩ := privacyLowerBound.{v} α hα hα₂
  refine ⟨a, b, max M₁ M₂, max N₀ N₁, ha, hb, hN₀.trans (le_max_left _ _), ?_⟩
  intro C _ _ hM
  obtain ⟨hdist, hV⟩ := hupper C
  constructor
  · intro V _ _
    exact (hdist V).trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left hgap 3))
  · intro V _ _
    obtain ⟨hsens, hdp⟩ := hV V
    constructor
    · intro hn
      exact ⟨hsens hn, fun G hG ↦ hS C ((le_max_left _ _).trans hM) G hG _ hn⟩
    · intro hN
      refine ⟨hdp ((le_max_left _ _).trans hN), ?_⟩
      intro G hG
      apply (winnerDP_delta_lower_iff_epsilon_lower G _ Fintype.card_pos _ _).1
      exact hP C ((le_max_right _ _).trans hM) G hG _ Fintype.card_pos
        ((le_max_right _ _).trans hN)
