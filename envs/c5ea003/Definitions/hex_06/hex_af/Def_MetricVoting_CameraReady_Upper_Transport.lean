-- Prove2me | Definitions.hex_06.hex_af.Def_MetricVoting_CameraReady_Upper_Transport
-- name    : MetricVoting_CameraReady_Upper_Transport
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:32:43.225097+00:00
-- url     : https://prove2.me/theorems/06af310b-54b5-53e2-86d2-b4663b77594d
-- title:
--   Transport of winner probabilities after a deletion
-- statement:
--   Bounds the transport cost between winner distributions by comparing the distributions on lists.

import Definitions.hex_d1.hex_bf.Def_MetricVoting_CameraReady_Upper_Rule

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators ENNReal Classical
noncomputable section
universe u v

theorem positiveMass_le_one {L : Type*} [Fintype L] (p q : Lottery L) :
    (∑ l, max (Lottery.realMass p l - Lottery.realMass q l) 0) ≤ 1 := by
  rw [← Lottery.sum_realMass_eq_one p]
  apply Finset.sum_le_sum
  intro l _
  exact max_le (sub_le_self _ (Lottery.realMass_nonneg q l)) (Lottery.realMass_nonneg p l)

private theorem weighted_excess_le {L : Type*} [Fintype L] (p q : Lottery L)
    (cost : L → ℝ) {R t : ℝ} (hR : 0 ≤ R)
    (hcost : ∀ l, 0 < Lottery.realMass p l → cost l ≤ R)
    (h : (∑ l, max (Lottery.realMass p l - Lottery.realMass q l) 0) ≤ t) :
    (∑ l, max (Lottery.realMass p l - Lottery.realMass q l) 0 * cost l) ≤ t * R := by
  calc
    _ ≤ ∑ l, max (Lottery.realMass p l - Lottery.realMass q l) 0 * R := by
      apply Finset.sum_le_sum
      intro l _
      by_cases hp : 0 < Lottery.realMass p l
      · exact mul_le_mul_of_nonneg_left (hcost l hp) (le_max_right _ _)
      · have hd := (le_of_not_gt hp).trans (Lottery.realMass_nonneg q l)
        simp [max_eq_right (sub_nonpos.mpr hd)]
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h hR

private theorem energy_of_mass_pos {W : Type*} {C : Type v}
    [Fintype W] [Nonempty W] [Fintype C] [Nonempty C]
    (σ : Profile W C) {η : ℝ} (hη : 0 < η) (L : KList baseListLength C)
    (hL : 0 < Lottery.realMass (listDistribution σ η hη) L) :
    energyAt σ L ≠ ⊤ ∧ (energyAt σ L).toReal ≤ 1 := by
  rw [listDistribution_realMass, div_pos_iff_of_pos_right (weightSum_pos σ hη)] at hL
  have he := (weightAt_pos_iff hη (energyAt σ L)).mp hL
  refine ⟨he.1, he.2.le.trans ?_⟩
  unfold baseEnergyCutoff
  linarith only [Upstream.absoluteGoodListGap_mem.1]

theorem outcomeAt_delete_transport {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (d : ConsistentPseudoMetric σ) (v : V)
    [Fintype {w : V // w ≠ v}] [Nonempty {w : V // w ≠ v}]
    (hn : 2 ≤ Fintype.card V) (η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') (t : ℝ)
    (h₁ : ∑ L, max (Lottery.realMass (listDistribution σ η hη) L -
      Lottery.realMass (listDistribution (σ.delete v) η' hη') L) 0 ≤ t)
    (h₂ : ∑ L, max (Lottery.realMass (listDistribution (σ.delete v) η' hη') L -
      Lottery.realMass (listDistribution σ η hη) L) 0 ≤ t) :
    Transport.candidateEMD d (outcomeAt σ η hη) (outcomeAt (σ.delete v) η' hη') ≤
      16 * t * optimalSocialCost d := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  let p := listDistribution σ η hη
  let q := listDistribution (σ.delete v) η' hη'
  let cost (L : KList baseListLength C) :=
    Transport.candidateExpectedDistance d (L.toLottery baseListLength_pos) o
  have hR : 0 ≤ 8 * optimalSocialCost d := mul_nonneg (by norm_num) (optimalSocialCost_nonneg d)
  have hcost {e : ℝ} (he : e ≤ 1) : (4 * optimalSocialCost d) * (1 + e) ≤
      8 * optimalSocialCost d := by
    calc
      _ ≤ (4 * optimalSocialCost d) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity [optimalSocialCost_nonneg d])
      _ = _ := by ring
  have hp (L) (hL : 0 < Lottery.realMass p L) : cost L ≤ 8 * optimalSocialCost d := by
    obtain ⟨hf, he⟩ := energy_of_mass_pos σ hη L hL
    exact (Gibbs.originalListExpectedDistance_le d _ baseListLength_pos
      (BiasedMetric.uniformCharacterization C σ) o ho L hf).trans (hcost he)
  have hq (L) (hL : 0 < Lottery.realMass q L) : cost L ≤ 8 * optimalSocialCost d := by
    obtain ⟨hf, he⟩ := energy_of_mass_pos (σ.delete v) hη' L hL
    exact (Gibbs.deletedListExpectedDistance_le d _ baseListLength_pos v hn
      (BiasedMetric.uniformCharacterization C (σ.delete v)) o ho L hf).trans (hcost he)
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  calc
    _ ≤ (∑ L, max (Lottery.realMass p L - Lottery.realMass q L) 0 * cost L) +
        ∑ L, max (Lottery.realMass q L - Lottery.realMass p L) 0 * cost L :=
      Transport.emd_kernelMixture_le_weighted_excess p q (fun L ↦ L.toLottery baseListLength_pos) o
    _ ≤ _ := (add_le_add (weighted_excess_le p q cost hR hp h₁)
      (weighted_excess_le q p cost hR hq h₂)).trans (by ring_nf; rfl)

end
end MetricVoting.Proposed


