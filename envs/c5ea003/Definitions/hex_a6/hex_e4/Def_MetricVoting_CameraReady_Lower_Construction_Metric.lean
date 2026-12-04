-- Prove2me | Definitions.hex_a6.hex_e4.Def_MetricVoting_CameraReady_Lower_Construction_Metric
-- name    : MetricVoting_CameraReady_Lower_Construction_Metric
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:53:53.264564+00:00
-- url     : https://prove2.me/theorems/a6e41c8c-a49f-5593-8fe4-78374ce65a8c
-- title:
--   Metrics for the voter-group construction
-- statement:
--   Constructs the metric used in the lower bounds and relates social costs to the probability of selecting a candidate with a specified coordinate.

import Definitions.hex_8b.hex_1a.Def_MetricVoting_LP_Distance
import Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy
import Mathlib.Tactic

set_option autoImplicit false

namespace MetricVoting.CameraReady.Lower

open scoped BigOperators Classical ENNReal
noncomputable section
universe u v
variable {V : Type u} {C : Type v}

private def rankCode [Fintype C] (H : Set C) (c : C) : ℕ :=
  if c ∈ H then (Fintype.equivFin C c).val else Fintype.card C + (Fintype.equivFin C c).val

private theorem rankCode_injective [Fintype C] (H : Set C) : Function.Injective (rankCode H) := by
  intro a b h
  have ha := (Fintype.equivFin C a).isLt
  have hb := (Fintype.equivFin C b).isLt
  apply (Fintype.equivFin C).injective
  apply Fin.ext
  unfold rankCode at h
  split_ifs at h <;> omega

@[reducible] def tierOrder [Fintype C] (H : Set C) : Preference C :=
  LinearOrder.lift' (rankCode H) (rankCode_injective H)

private def tierDist (H : V → Set C) : V ⊕ C → V ⊕ C → ℝ
  | .inl v, .inl w => if v = w then 0 else 2
  | .inr c, .inr e => if c = e then 0 else 2
  | .inl v, .inr c | .inr c, .inl v => if c ∈ H v then 1 else 3

def tierMetric [Fintype C] (H : V → Set C) :
    ConsistentPseudoMetric (fun v ↦ tierOrder (H v)) :=
  LP.DistancePoint.toConsistentPseudoMetric {
    value := tierDist H
    diagonal := by rintro (v|c) <;> simp [tierDist]
    symmetric := by rintro (v|a) (w|c) <;> simp [tierDist, eq_comm]
    nonnegative := by rintro (v|a) (w|c) <;> simp only [tierDist] <;> split <;> norm_num
    triangle := by
      rintro (v|a) (w|b) (u|c) <;> simp only [tierDist] <;> split_ifs <;> norm_num <;> grind
    ordinal := by
      intro v a b h
      change rankCode (H v) a < rankCode (H v) b at h
      have ha := (Fintype.equivFin C a).isLt
      have hb := (Fintype.equivFin C b).isLt
      simp only [tierDist]
      unfold rankCode at h
      split_ifs at * <;> norm_num
      omega
  }

@[simp] theorem tierMetric_dist [Fintype C] (H : V → Set C) (v : V) (c : C) :
    (tierMetric H).voterCandidateDistance v c = (if c ∈ H v then 1 else 3) := rfl

theorem tierMetric_opt [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (H : V → Set C) (hc : ∃ c, ∀ v, c ∈ H v) : optimalSocialCost (tierMetric H) = 1 := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc⟩ := hc
  apply le_antisymm
  · apply (optimalSocialCost_le _ c).trans
    simp [candidateSocialCost, hc, hn.ne']
  · obtain ⟨c', hopt⟩ := exists_optimalCandidate (tierMetric H)
    rw [← hopt, candidateSocialCost, le_div_iff₀ hn, one_mul]
    calc
      (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ ↦ by rw [tierMetric_dist]; split <;> norm_num

theorem tierMetric_lottery [Fintype V] [Nonempty V] [Fintype C]
    (H : V → Set C) (p : Lottery C) :
    lotterySocialCost (tierMetric H) p =
      3 - 2 * (∑ v, releasedWinnerProbability p (H v)) / (Fintype.card V : ℝ) := by
  classical
  have hvc (v : V) :
      (∑ c, Lottery.realMass p c * (tierMetric H).voterCandidateDistance v c) =
        3 - 2 * releasedWinnerProbability p (H v) := by
    calc
      _ = ∑ c, (3 * Lottery.realMass p c - 2 * (H v).indicator (Lottery.realMass p) c) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : c ∈ H v <;> simp [h] <;> ring
      _ = _ := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, Lottery.sum_realMass_eq_one,
          releasedWinnerProbability, Lottery.eventProbability]
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold lotterySocialCost Lottery.expectation candidateSocialCost
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hvc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem tier_hit_sum [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : VotingRule V C) {α : ℝ} (hα : α ≤ 2)
    (hF : ruleDistortion F ≤ ENNReal.ofReal (3 - α))
    (H : V → Set C) (hc : ∃ c, ∀ v, c ∈ H v) :
    (Fintype.card V : ℝ) * (α / 2) ≤
      ∑ v, releasedWinnerProbability (F (fun w ↦ tierOrder (H w))) (H v) := by
  have h : distortionRatio (tierMetric H) (F (fun w ↦ tierOrder (H w))) ≤
      ENNReal.ofReal (3 - α) := by
    apply le_trans _ hF
    apply le_iSup_of_le (fun w ↦ tierOrder (H w))
    exact le_iSup (fun d ↦ distortionRatio d _) (tierMetric H)
  change ENNReal.ofReal (lotterySocialCost (tierMetric H) _) /
    ENNReal.ofReal (optimalSocialCost (tierMetric H)) ≤ _ at h
  rw [tierMetric_opt H hc, ENNReal.ofReal_one, div_one,
    ENNReal.ofReal_le_ofReal_iff (by linarith only [hα]), tierMetric_lottery] at h
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := (le_div_iff₀ hn).mp (show α ≤ 2 * _ / (Fintype.card V : ℝ) by linarith only [h])
  linarith only [hh]

end
end MetricVoting.CameraReady.Lower


