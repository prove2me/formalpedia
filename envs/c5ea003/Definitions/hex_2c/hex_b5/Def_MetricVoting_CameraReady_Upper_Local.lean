-- Prove2me | Definitions.hex_2c.hex_b5.Def_MetricVoting_CameraReady_Upper_Local
-- name    : MetricVoting_CameraReady_Upper_Local
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:32:47.516185+00:00
-- url     : https://prove2.me/theorems/2cb52ddc-885f-5f2b-8453-86c830923f2a
-- title:
--   Changes in list weights under one-voter edits
-- statement:
--   Bounds changes in list weights and the corresponding list expectations under a single voter edit.

import Definitions.hex_d1.hex_bf.Def_MetricVoting_CameraReady_Upper_Rule
import Definitions.hex_9b.hex_ce.Def_MetricVoting_CameraReady_Upper_Comparison
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators ENNReal
noncomputable section

def sizeThreshold : ℕ :=
  max 2 ⌈max (4 * ((baseListLength : ℝ) * baseEnergyCutoff + 1)) (8 * a / γ)⌉₊

theorem sizeThreshold_two : 2 ≤ sizeThreshold := le_max_left _ _

theorem sizeThreshold_bounds {n : ℕ} (hn : sizeThreshold ≤ n) :
    4 * ((baseListLength : ℝ) * baseEnergyCutoff + 1) ≤ (n : ℝ) ∧ 8 * a / γ ≤ (n : ℝ) := by
  have hceil : ⌈max (4 * ((baseListLength : ℝ) * baseEnergyCutoff + 1)) (8 * a / γ)⌉₊ ≤ n :=
    (le_max_right _ _).trans hn
  have hb := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil : (_ : ℝ) ≤ _)
  exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb⟩

def temperature (m : ℕ) (u : ℝ) : ℝ :=
  8 / γ * ((baseListLength : ℝ) * Real.log (m : ℝ) + H + u)

@[simp] theorem temperature_zero (m : ℕ) : temperature m 0 = baseInverseTemperature m := by
  simp only [temperature, add_zero]
  rfl

theorem temperature_ge_base (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    baseInverseTemperature m ≤ temperature m u := by
  change 8 / γ * _ ≤ 8 / γ * (_ + u)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu)
    (div_nonneg (by norm_num) Upstream.absoluteGoodListGap_mem.1.le)

theorem temperature_pos (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < temperature m u :=
  (baseInverseTemperature_pos m).trans_le (temperature_ge_base m hu)

theorem exp_H : Real.exp H = 32 * a / γ := by
  apply Real.exp_log
  exact div_pos (by linarith [four_le_a]) Upstream.absoluteGoodListGap_mem.1

theorem one_le_H : 1 ≤ H := by
  apply Real.exp_le_exp.mp
  rw [exp_H, le_div_iff₀ Upstream.absoluteGoodListGap_mem.1]
  have h := mul_le_mul_of_nonneg_left Upstream.absoluteGoodListGap_mem.2 (Real.exp_pos 1).le
  linarith [Real.exp_one_lt_three, four_le_a]

variable {V W C : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
variable [Fintype C] [Nonempty C]

theorem listWeight_local_le (σ : Profile V C) (τ : Profile W C)
    (L : KList baseListLength C) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : sizeThreshold ≤ n)
    (hlocal : BiasedMetric.LocalListAverageDrift σ τ L baseListLength_pos (1 / (n : ℝ))) :
    listWeight σ η L ≤ Real.exp (a * η / n) * listWeight τ η L + (Real.exp (a * η / n) - 1) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) (sizeThreshold_two.trans hn) : 0 < n)
  have hθ : 0 ≤ a * η / n := div_nonneg (mul_nonneg (by linarith [four_le_a]) hη.le) hn0.le
  have hE1 := Real.one_le_exp hθ
  by_cases hp : 0 < listWeight σ η L
  · obtain ⟨hf, hcut⟩ := (weightAt_pos_iff hη _).mp hp
    have hc := mul_le_mul_of_nonneg_left hcut.le (Nat.cast_nonneg baseListLength)
    have he0 : 0 ≤ (energyAt σ L).toReal := ENNReal.toReal_nonneg
    have hsmall : 1 / (n : ℝ) ≤ 1 / (4 * ((baseListLength : ℝ) * (energyAt σ L).toReal + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [(sizeThreshold_bounds hn).1]
    obtain ⟨hf', hdiff⟩ := BiasedMetric.localProfileRatioChange σ τ L baseListLength_pos _
      (one_div_pos.mpr hn0) hlocal hf hsmall
    have hc' := BiasedMetric.ratioChangeCoefficient_mono_nonnegative baseListLength he0 hcut.le
    have hd := (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_right hc' (one_div_pos.mpr hn0).le))
    change (energyAt τ L).toReal - (energyAt σ L).toReal ≤ a * (1 / (n : ℝ)) at hd
    have hex : Real.exp (η * (baseEnergyCutoff - (energyAt σ L).toReal)) ≤
        Real.exp (a * η / n) * Real.exp (η * (baseEnergyCutoff - (energyAt τ L).toReal)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hd hη.le
      simp only [div_eq_mul_inv, one_mul] at h ⊢
      linarith only [h]
    change weightAt η (energyAt σ L) ≤ _ * weightAt η (energyAt τ L) + _
    rw [weightAt, if_neg hf, weightAt, if_neg hf']
    apply max_le
    · positivity
    · have h := mul_le_mul_of_nonneg_left (le_max_right 0
          (Real.exp (η * (baseEnergyCutoff - (energyAt τ L).toReal)) - 1))
          (Real.exp_pos (a * η / n)).le
      linarith only [hex, h]
  · apply (le_of_not_gt hp).trans
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (weightAt_nonneg _ _)) (sub_nonneg.mpr hE1)

theorem expectation_listDistribution (σ : Profile V C) {η : ℝ} (hη : 0 < η) (f : KList baseListLength C → ℝ) :
    Lottery.expectation (listDistribution σ η hη) f =
      normalizedWeightedAverage (listWeight σ η) f := by
  unfold normalizedWeightedAverage Lottery.expectation
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [listDistribution_realMass, weightSum]
  ring

theorem listExpectation_local_le (σ : Profile V C) (τ : Profile W C) {n : ℕ}
    (hn : sizeThreshold ≤ n) (u : ℝ) (hu : 0 ≤ u)
    (hlocal : ∀ L, BiasedMetric.LocalListAverageDrift σ τ L baseListLength_pos (1 / (n : ℝ)))
    (f : KList baseListLength C → ℝ) (hf : ∀ L, 0 ≤ f L ∧ f L ≤ 1) :
    let η := temperature (Fintype.card C) u
    let hη := temperature_pos (Fintype.card C) hu
    Lottery.expectation (listDistribution σ η hη) f ≤
      Real.exp (2 * a * η / n) * Lottery.expectation (listDistribution τ η hη) f +
        Real.exp (-u) / n := by
  let η := temperature (Fintype.card C) u
  have hη : 0 < η := temperature_pos _ hu
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) (sizeThreshold_two.trans hn) : 0 < n)
  have ha : 0 ≤ a := by linarith [four_le_a]
  have hθ : 0 ≤ a * η / n := by positivity
  have hnorm := normalizedWeightedAverage_le (Real.one_le_exp hθ)
    (fun L ↦ weightAt_nonneg η (energyAt σ L)) (fun L ↦ weightAt_nonneg η (energyAt τ L))
    (weightSum_pos σ hη) (weightSum_pos τ hη) hf
    (fun L ↦ listWeight_local_le σ τ L hη hn (hlocal L))
    (fun L ↦ listWeight_local_le τ σ L hη hn (hlocal L).symm)
  have hsq : Real.exp (a * η / n) ^ 2 = Real.exp (2 * a * η / n) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsq] at hnorm
  let x := (baseListLength : ℝ) * Real.log (Fintype.card C : ℝ)
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hηeq : 8 * (x + H + u) / γ = η := by unfold η temperature x; ring
  have herr := exponentialAdditiveError_le ha Upstream.absoluteGoodListGap_mem.1 hx one_le_H hu
    hn0 (sizeThreshold_bounds hn).2 exp_H
  dsimp only at herr
  rw [hηeq] at herr
  have hcard : Real.exp x = (Fintype.card (KList baseListLength C) : ℝ) := by
    change Real.exp (_ * _) = _
    rw [← Gibbs.log_card_kList]
    exact Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [hcard] at herr
  have hden : 0 < Real.exp (η * γ / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hη Upstream.absoluteGoodListGap_mem.1) (by norm_num)))
  have hnon : 0 ≤ Real.exp (2 * a * η / n) - 1 := sub_nonneg.mpr (Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hη.le) hn0.le))
  dsimp only
  rw [expectation_listDistribution, expectation_listDistribution]
  exact hnorm.trans (add_le_add le_rfl ((div_le_div_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) hnon) hden (weightSum_lower σ hη)).trans herr))

end
end MetricVoting.Proposed


