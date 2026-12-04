-- Prove2me | Definitions.hex_54.hex_c8.Def_MetricVoting_CameraReady_Upper_Sensitivity
-- name    : MetricVoting_CameraReady_Upper_Sensitivity
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:34:26.995508+00:00
-- url     : https://prove2.me/theorems/54c8fe38-4cfb-5fe2-933e-5bc042e9f9e6
-- title:
--   Deletion sensitivity of the modified Gibbs rule
-- statement:
--   Bounds the normalized transport distance between winner distributions before and after one voter is deleted.

import Definitions.hex_28.hex_aa.Def_MetricVoting_CameraReady_Upper_Privacy
import Definitions.hex_06.hex_af.Def_MetricVoting_CameraReady_Upper_Transport

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators ENNReal
noncomputable section

def massCoefficient : ℝ := (sizeThreshold : ℝ) + 4 * a + 1

theorem massCoefficient_pos : 0 < massCoefficient := by
  unfold massCoefficient
  linarith [four_le_a, Nat.cast_nonneg (α := ℝ) sizeThreshold]

theorem one_le_temperature (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ temperature m u := by
  have hlog := mul_nonneg (Nat.cast_nonneg (α := ℝ) baseListLength) (Real.log_natCast_nonneg m)
  have h8 : 1 ≤ 8 / γ := (le_div_iff₀ Upstream.absoluteGoodListGap_mem.1).2 (by linarith [Upstream.absoluteGoodListGap_mem.2])
  unfold temperature
  exact one_le_mul_of_one_le_of_one_le h8 (by linarith [one_le_H])

variable {V W C : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
variable [Fintype C] [Nonempty C]

theorem sameTemperature_positiveMass (σ : Profile V C) (τ : Profile W C) {n : ℕ} (hn : 0 < n)
    (u : ℝ) (hu : 0 ≤ u)
    (hlocal : ∀ L, BiasedMetric.LocalListAverageDrift σ τ L baseListLength_pos (1 / (n : ℝ))) :
    let η := temperature (Fintype.card C) u
    let hη := temperature_pos (Fintype.card C) hu
    (∑ L, max (Lottery.realMass (listDistribution σ η hη) L -
      Lottery.realMass (listDistribution τ η hη) L) 0) ≤ massCoefficient * η / n := by
  let η := temperature (Fintype.card C) u
  have hη := temperature_pos (Fintype.card C) hu
  have hη1 : 1 ≤ η := one_le_temperature _ hu
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN := Nat.cast_nonneg (α := ℝ) sizeThreshold
  have ha : 0 ≤ a := by linarith [four_le_a]
  let p := listDistribution σ η hη
  let q := listDistribution τ η hη
  change (∑ L, max (Lottery.realMass p L - Lottery.realMass q L) 0) ≤ massCoefficient * η / n
  by_cases hsize : sizeThreshold ≤ n
  · let ε := 2 * a * η / n
    have hε : 0 ≤ ε := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hη.le) hn0.le
    by_cases hsmall : ε ≤ 1
    · have htv := sum_positiveMass_le_of_expectation_le p q hε (listExpectation_local_le σ τ hsize u hu hlocal)
      have hex := Real.abs_exp_sub_one_le (show |ε| ≤ 1 by simpa [abs_of_nonneg hε] using hsmall)
      rw [abs_of_nonneg hε] at hex
      have hlin := (le_abs_self (Real.exp ε - 1)).trans hex
      have hu1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
      apply htv.trans
      calc
        _ ≤ 2 * ε + 1 / n := add_le_add hlin (div_le_div_of_nonneg_right hu1 hn0.le)
        _ ≤ _ := by
          dsimp only [ε]
          rw [← mul_div_assoc, ← add_div]
          apply div_le_div_of_nonneg_right _ hn0.le
          unfold massCoefficient
          nlinarith [mul_nonneg hN hη.le]
    · apply (positiveMass_le_one p q).trans
      apply (le_of_not_ge hsmall).trans
      apply div_le_div_of_nonneg_right _ hn0.le
      apply mul_le_mul_of_nonneg_right _ hη.le
      unfold massCoefficient
      linarith
  · have hlt : (n : ℝ) ≤ (sizeThreshold : ℝ) := Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hsize))
    apply (positiveMass_le_one p q).trans
    apply (le_div_iff₀ hn0).2
    rw [one_mul]
    exact hlt.trans ((le_mul_of_one_le_right hN hη1).trans (mul_le_mul_of_nonneg_right
      (show (sizeThreshold : ℝ) ≤ massCoefficient by unfold massCoefficient; linarith) hη.le))

def sensitivityCoefficient : ℝ := 16 * max 1 (massCoefficient * temperatureCoefficient)

theorem sensitivityCoefficient_pos : 0 < sensitivityCoefficient :=
  mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _))

theorem subtractedRule_sensitivity {V : Type} [Fintype V] [Nonempty V]
    (hn : 2 ≤ Fintype.card V) :
    DeletionSensitivityAtMost (subtractedRule C) V hn
      (sensitivityCoefficient * min 1 (logRate (Fintype.card C) (Fintype.card V))) := by
  classical
  intro σ d hopt v
  letI : Fintype {w : V // w ≠ v} := Fintype.ofFinite _
  letI : Nonempty {w : V // w ≠ v} := SensitivityBoundary.remainingVotersNonempty v hn
  let m := Fintype.card C
  let n := Fintype.card V
  let η := baseInverseTemperature m
  have hη : 0 < η := baseInverseTemperature_pos m
  have hrate : 0 ≤ logRate m n := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  rw [Sensitivity.normalizedDeletionDistance, extendedRatio_of_pos_denominator hopt]
  apply ENNReal.ofReal_le_ofReal
  by_cases hm : 2 ≤ m
  · let p := listDistribution σ η hη
    let q := listDistribution (σ.delete v) η hη
    have hlocal (L : KList baseListLength C) :=
      BiasedMetric.localListAverageDrift_delete σ L baseListLength_pos v hn
    have h1 := sameTemperature_positiveMass σ (σ.delete v) (n := n) Fintype.card_pos 0 le_rfl hlocal
    have h2 := sameTemperature_positiveMass (σ.delete v) σ (n := n) Fintype.card_pos 0 le_rfl (fun L ↦ (hlocal L).symm)
    simp only [temperature_zero] at h1 h2
    have hbound := outcomeAt_delete_transport σ d v hn η η hη hη
      (min 1 (massCoefficient * η / n))
      (le_min (positiveMass_le_one p q) h1) (le_min (positiveMass_le_one q p) h2)
    apply (div_le_iff₀ hopt).2
    apply hbound.trans
    apply mul_le_mul_of_nonneg_right _ hopt.le
    have hscale : massCoefficient * η / n ≤ (massCoefficient * temperatureCoefficient) * logRate m n := by
      unfold logRate
      rw [← mul_div_assoc, mul_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (baseTemperature_le_log hm) massCoefficient_pos.le
    unfold sensitivityCoefficient
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 16)
    by_cases hr : logRate m n ≤ 1
    · rw [min_eq_right hr]
      exact (min_le_right _ _).trans (hscale.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate))
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hr)), mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
  · letI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by dsimp [m] at hm; omega)
    letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
    rw [lottery_eq_of_subsingleton ((subtractedRule C).outcome σ) ((subtractedRule C).outcome (σ.delete v))]
    rw [Transport.candidateEMD, Transport.emd_self, zero_div]
    exact mul_nonneg sensitivityCoefficient_pos.le (le_min (by norm_num) hrate)

end
end MetricVoting.Proposed


