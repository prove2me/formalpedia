-- Prove2me | Definitions.hex_42.hex_22.Def_MetricVoting_CameraReady_Upper_Distortion
-- name    : MetricVoting_CameraReady_Upper_Distortion
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:33:46.87082+00:00
-- url     : https://prove2.me/theorems/42221ee1-e92c-5454-9a3d-5fb07c0d26ba
-- title:
--   Distortion of the modified Gibbs rule
-- statement:
--   Bounds the mean list energy under the modified Gibbs distribution and derives the distortion guarantee for its winner.

import Definitions.hex_d1.hex_bf.Def_MetricVoting_CameraReady_Upper_Rule

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators ENNReal
noncomputable section

private theorem mul_log_one_add_ge_tangent {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) :
    w * Real.log (1+s) + s / (1+s) * (w-s) ≤ w * Real.log (1+w) := by
  have hwp : 0 < 1+w := by linarith
  have hsp : 0 < 1+s := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsp hwp)
  rw [Real.log_div hsp.ne' hwp.ne'] at hlog
  have hr : s / (1+s) * (w-s) ≤ w * (1 - (1+s)/(1+w)) := by
    field_simp [hsp, hwp]
    nlinarith [sq_nonneg (w-s)]
  nlinarith [mul_nonneg hw (show 0 ≤ Real.log (1+w) - Real.log (1+s) -
      (1 - (1+s)/(1+w)) by linarith)]

theorem weightedLog_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let Z := ∑ i, w i
    Z * Real.log (1 + Z / Fintype.card Ω) ≤ ∑ i, w i * Real.log (1 + w i) := by
  let Z := ∑ i, w i
  let s := Z / (Fintype.card Ω : ℝ)
  have hs : 0 ≤ s := div_nonneg (Finset.sum_nonneg fun i _ ↦ hw i) (Nat.cast_nonneg _)
  have hsum : ∑ i, (w i - s) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, s, Z]
    field_simp [Fintype.card_ne_zero]
    ring
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ mul_log_one_add_ge_tangent (hw i) hs)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_zero, add_zero] at ht
  exact ht

variable {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

theorem weightedEnergy_le (σ : Profile V C) {η : ℝ} (hη : 0 < η) :
    η * (∑ L, Lottery.realMass (listDistribution σ η hη) L * (energyAt σ L).toReal)
      ≤ η * (1 - γ) + Real.log (Fintype.card (KList baseListLength C)) := by
  let w := listWeight σ η
  let Z := weightSum σ η
  let M : ℝ := Fintype.card (KList baseListLength C)
  have hZ : 0 < Z := weightSum_pos σ hη
  have hM : 1 ≤ M := by
    dsimp [M]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card (KList baseListLength C))
  have hMpos : 0 < M := by linarith
  have hpoint (L : KList baseListLength C) :
      η * (w L * (energyAt σ L).toReal) + w L * Real.log (1 + w L) =
        w L * (η * baseEnergyCutoff) := by
    by_cases hw : w L = 0
    · simp [hw]
    · have hp : 0 < w L := lt_of_le_of_ne (weightAt_nonneg _ _) (Ne.symm hw)
      obtain ⟨hf, hcut⟩ := (weightAt_pos_iff hη _).mp hp
      have hplus : 1 + w L = Real.exp (η * (baseEnergyCutoff - (energyAt σ L).toReal)) := by
        have hge := (Real.one_lt_exp_iff.mpr (mul_pos hη (sub_pos.mpr hcut))).le
        simp only [w, weightAt, if_neg hf, max_eq_right (sub_nonneg.mpr hge)]
        ring
      rw [hplus, Real.log_exp]
      ring
  have hidentity := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hidentity
  have hlog := weightedLog_lower w (fun i ↦ weightAt_nonneg _ _)
  change Z * Real.log (1 + Z / M) ≤ _ at hlog
  change _ + _ = Z * _ at hidentity
  have hlow : Real.exp (η * γ / 2) / M ≤ 1 + Z / M := by
    apply (div_le_iff₀ hMpos).2
    have h := weightSum_lower σ hη
    change _ ≤ Z at h
    rw [add_mul, div_mul_cancel₀ _ hMpos.ne', one_mul]
    linarith
  have hlog' := Real.log_le_log (div_pos (Real.exp_pos _) hMpos) hlow
  rw [Real.log_div (Real.exp_ne_zero _) hMpos.ne', Real.log_exp] at hlog'
  have hbound := mul_le_mul_of_nonneg_left hlog' hZ.le
  have hexpect :
      (∑ L, Lottery.realMass (listDistribution σ η hη) L * (energyAt σ L).toReal) =
        (∑ L, w L * (energyAt σ L).toReal) / Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [listDistribution_realMass]
    change w i / Z * _ = _ / Z
    ring
  rw [hexpect, mul_div_assoc', div_le_iff₀ hZ]
  unfold baseEnergyCutoff at hidentity
  change _ ≤ (η * (1 - γ) + Real.log M) * Z
  nlinarith

theorem energy_at_base_temperature (σ : Profile V C) {η : ℝ}
    (hbase : baseInverseTemperature (Fintype.card C) ≤ η) :
    let hη := lt_of_lt_of_le (baseInverseTemperature_pos _) hbase
    ∑ L, Lottery.realMass (listDistribution σ η hη) L * (energyAt σ L).toReal ≤
      1 - 7 * γ / 8 := by
  let hη := lt_of_lt_of_le (baseInverseTemperature_pos _) hbase
  have he := weightedEnergy_le σ hη
  rw [Gibbs.log_card_kList] at he
  change 8 / γ * ((baseListLength : ℝ) * Real.log (Fintype.card C) + H) ≤ η at hbase
  have hγ := Upstream.absoluteGoodListGap_mem.1
  have ht := mul_le_mul_of_nonneg_left hbase hγ.le
  have hc : γ * (8 / γ) = 8 := by field_simp
  rw [← mul_assoc, hc] at ht
  dsimp only
  apply (le_of_mul_le_mul_left (a := η) _ hη)
  nlinarith [H_pos]

theorem outcomeAt_distortion (σ : Profile V C) {η : ℝ}
    (hbase : baseInverseTemperature (Fintype.card C) ≤ η) :
    let hη := lt_of_lt_of_le (baseInverseTemperature_pos _) hbase
    profileDistortion σ (outcomeAt σ η hη) ≤ ENNReal.ofReal (3 - paperGap) := by
  let hη := lt_of_lt_of_le (baseInverseTemperature_pos _) hbase
  let p := listDistribution σ η hη
  have hmean := energy_at_base_temperature σ hbase
  change (∑ L, Lottery.realMass p L * (energyAt σ L).toReal) ≤ _ at hmean
  have hsum := Lottery.sum_realMass_eq_one p
  unfold profileDistortion
  refine iSup_le fun d ↦ ?_
  have hcost : lotterySocialCost d (outcomeAt σ η hη) ≤ (3 - paperGap) * optimalSocialCost d := by
    change lotterySocialCost d (KList.mixtureLottery p _) ≤ _
    rw [KList.lotterySocialCost_mixtureLottery]
    calc
      _ ≤ ∑ L, Lottery.realMass p L * ((1 + 2 * (energyAt σ L).toReal) * optimalSocialCost d) := by
        apply Finset.sum_le_sum
        intro L _
        by_cases hf : energyAt σ L = ⊤
        · have hp : Lottery.realMass p L = 0 := by
            simp [p, listDistribution_realMass, listWeight, weightAt, hf]
          simp [hp]
        · exact mul_le_mul_of_nonneg_left (BiasedMetric.listSocialCost_le_of_characterization
            (BiasedMetric.uniformCharacterization C σ) L baseListLength_pos hf d) (Lottery.realMass_nonneg _ _)
      _ = ((∑ L, Lottery.realMass p L) + 2 * ∑ L, Lottery.realMass p L * (energyAt σ L).toReal) *
            optimalSocialCost d := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro L _
        ring
      _ ≤ _ := by
        rw [hsum]
        apply mul_le_mul_of_nonneg_right _ (optimalSocialCost_nonneg d)
        unfold paperGap
        nlinarith
  by_cases hz : optimalSocialCost d = 0
  · have hzero : lotterySocialCost d (outcomeAt σ η hη) = 0 := by
      apply le_antisymm _ (lotterySocialCost_nonneg _ _)
      simpa [hz] using hcost
    simp [distortionRatio, hz, hzero, extendedRatio_zero_zero]
  · have hpos := lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hz)
    rw [distortionRatio, extendedRatio_of_pos_denominator hpos]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).2 hcost)

theorem subtractedRule_distortion (C : Type*) [Fintype C] [Nonempty C] :
    HasDistortionAtMost (subtractedRule C) (3 - paperGap) := by
  intro V _ _
  exact iSup_le fun σ ↦ outcomeAt_distortion σ le_rfl

end
end MetricVoting.Proposed


