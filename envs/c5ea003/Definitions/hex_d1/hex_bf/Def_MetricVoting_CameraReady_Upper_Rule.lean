-- Prove2me | Definitions.hex_d1.hex_bf.Def_MetricVoting_CameraReady_Upper_Rule
-- name    : MetricVoting_CameraReady_Upper_Rule
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:32:18.488208+00:00
-- url     : https://prove2.me/theorems/d1bffacb-6ee6-56d5-b593-0e6a12681534
-- title:
--   List weights in the modified Gibbs voting rule
-- statement:
--   Defines the subtracted exponential weights on candidate lists and the resulting winner distribution.

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators ENNReal
noncomputable section

universe u v

abbrev γ := Upstream.absoluteGoodListGap
abbrev a := BiasedMetric.ratioChangeCoefficient baseListLength baseEnergyCutoff
def H : ℝ := Real.log (32 * a / γ)

theorem cutoff_nonneg : 0 ≤ baseEnergyCutoff := by
  unfold baseEnergyCutoff
  linarith [Upstream.absoluteGoodListGap_mem.2]

theorem four_le_a : 4 ≤ a := by
  have h := BiasedMetric.ratioChangeCoefficient_mono_nonnegative baseListLength
    (s := 0) le_rfl cutoff_nonneg
  have hz : BiasedMetric.ratioChangeCoefficient baseListLength 0 = 4 := by
    simp only [BiasedMetric.ratioChangeCoefficient, mul_zero, zero_add, mul_one]
  rwa [hz] at h

theorem two_le_exp_H : 2 ≤ Real.exp H := by
  have hγ := Upstream.absoluteGoodListGap_mem
  have ha := four_le_a
  rw [H, Real.exp_log (div_pos (by linarith : 0 < 32 * a) hγ.1)]
  apply (le_div_iff₀ hγ.1).2
  linarith [hγ.2]

theorem H_pos : 0 < H := by
  apply Real.exp_lt_exp.mp
  simpa using (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) two_le_exp_H)

theorem baseInverseTemperature_pos (m : ℕ) : 0 < baseInverseTemperature m := by
  change 0 < 8 / γ * ((baseListLength : ℝ) * Real.log (m : ℝ) + H)
  exact mul_pos (div_pos (by norm_num) Upstream.absoluteGoodListGap_mem.1)
    (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) H_pos)

def weightAt (η : ℝ) (energy : ENNReal) : ℝ :=
  if energy = ⊤ then 0 else max 0 (Real.exp (η * (baseEnergyCutoff - energy.toReal)) - 1)

theorem weightAt_nonneg (η : ℝ) (energy : ENNReal) : 0 ≤ weightAt η energy := by
  unfold weightAt
  split_ifs
  · rfl
  · exact le_max_left _ _

theorem weightAt_pos_iff {η : ℝ} (hη : 0 < η) (energy : ENNReal) :
    0 < weightAt η energy ↔ energy ≠ ⊤ ∧ energy.toReal < baseEnergyCutoff := by
  by_cases hf : energy = ⊤
  · simp [weightAt, hf]
  · simp [weightAt, hf, sub_pos,
      mul_pos_iff_of_pos_left hη]

variable {V : Type u} {C : Type v}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

abbrev energyAt (σ : Profile V C) (L : KList baseListLength C) :=
  BiasedMetric.listLambda σ L baseListLength_pos

abbrev listWeight (σ : Profile V C) (η : ℝ) (L : KList baseListLength C) :=
  weightAt η (energyAt σ L)

def weightSum (σ : Profile V C) (η : ℝ) : ℝ :=
  ∑ L : KList baseListLength C, listWeight σ η L

theorem weightSum_lower (σ : Profile V C) {η : ℝ} (hη : 0 < η) :
    Real.exp (η * γ / 2) - 1 ≤ weightSum σ η := by
  obtain ⟨L, hf, hg⟩ := Upstream.absoluteGoodListData.guarantee C σ
  change energyAt σ L ≠ ⊤ at hf
  change (energyAt σ L).toReal ≤ 1 - γ at hg
  calc
    _ ≤ Real.exp (η * (baseEnergyCutoff - (energyAt σ L).toReal)) - 1 := by
      apply sub_le_sub_right
      apply Real.exp_le_exp.mpr
      unfold baseEnergyCutoff
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hg)]
    _ ≤ listWeight σ η L := by
      simp only [listWeight, weightAt, if_neg hf]
      exact le_max_right _ _
    _ ≤ _ := Finset.single_le_sum (fun i _ ↦ weightAt_nonneg η (energyAt σ i))
      (Finset.mem_univ L)

theorem weightSum_pos (σ : Profile V C) {η : ℝ} (hη : 0 < η) : 0 < weightSum σ η :=
  lt_of_lt_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (div_pos (mul_pos hη Upstream.absoluteGoodListGap_mem.1) (by norm_num)))) (weightSum_lower σ hη)

def listDistribution (σ : Profile V C) (η : ℝ) (hη : 0 < η) :
    Lottery (KList baseListLength C) :=
  Upstream.simplexLottery ⟨fun L ↦ listWeight σ η L / weightSum σ η,
    fun L ↦ div_nonneg (weightAt_nonneg _ _) (weightSum_pos σ hη).le, by
      rw [← Finset.sum_div]
      exact div_self (weightSum_pos σ hη).ne'⟩

@[simp] theorem listDistribution_realMass (σ : Profile V C) (η : ℝ) (hη : 0 < η)
    (L : KList baseListLength C) :
    Lottery.realMass (listDistribution σ η hη) L = listWeight σ η L / weightSum σ η :=
  Upstream.realMass_simplexLottery _ _

def outcomeAt (σ : Profile V C) (η : ℝ) (hη : 0 < η) : Lottery C :=
  KList.mixtureLottery (listDistribution σ η hη) baseListLength_pos

def subtractedRule : OrdinalRule.{v} :=
  fun C _ _ ↦ ⟨fun σ ↦ outcomeAt σ _ (baseInverseTemperature_pos (Fintype.card C))⟩

theorem usesSubtractedRule : UsesSubtractedExponentialRule subtractedRule.{v} := by
  intro C _ _ V _ _ σ
  dsimp only
  split_ifs with hc
  · letI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hc.le
    intro c
    simpa only [Fintype.sum_subsingleton _ c] using
      Lottery.sum_realMass_eq_one ((subtractedRule C).outcome σ)
  · exact ⟨weightSum_pos σ (baseInverseTemperature_pos _), fun c ↦ by
      change Lottery.realMass (KList.mixtureLottery _ _) c = _
      rw [KList.mixtureLottery_realMass]
      simp only [listDistribution_realMass]
      rfl⟩

end

end MetricVoting.Proposed


