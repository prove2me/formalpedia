-- Prove2me | Definitions.hex_28.hex_aa.Def_MetricVoting_CameraReady_Upper_Privacy
-- name    : MetricVoting_CameraReady_Upper_Privacy
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:34:00.904725+00:00
-- url     : https://prove2.me/theorems/28aa4516-bbf1-5550-94b6-1b34ef65943e
-- title:
--   Winner privacy of the modified Gibbs rule
-- statement:
--   Derives a privacy bound for the released winner when one voter replaces their ranking.

import Definitions.hex_2c.hex_b5.Def_MetricVoting_CameraReady_Upper_Local

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators ENNReal
noncomputable section

def temperatureCoefficient : ℝ := 8 / γ * (baseListLength + H / Real.log 2)

theorem temperatureCoefficient_pos : 0 < temperatureCoefficient := by
  apply mul_pos (div_pos (by norm_num) Upstream.absoluteGoodListGap_mem.1)
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos H_pos (Real.log_pos (by norm_num)))

theorem baseTemperature_le_log {m : ℕ} (hm : 2 ≤ m) :
    baseInverseTemperature m ≤ temperatureCoefficient * Real.log (m : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hmul := mul_le_mul_of_nonneg_left hl (div_nonneg H_pos.le h2.le)
  rw [div_mul_cancel₀ _ h2.ne'] at hmul
  unfold temperatureCoefficient
  rw [mul_assoc, add_mul]
  change 8 / γ * ((baseListLength : ℝ) * Real.log (m : ℝ) + H) ≤ _
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul)
    (div_nonneg (by norm_num) Upstream.absoluteGoodListGap_mem.1.le)

theorem lottery_eq_of_subsingleton {C : Type*} [Fintype C] [Subsingleton C] (p q : Lottery C) :
    p = q := by
  apply PMF.ext
  intro c
  have h (s : Lottery C) : Lottery.realMass s c = 1 := by
    simpa only [Fintype.sum_subsingleton _ c] using Lottery.sum_realMass_eq_one s
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top c) (q.apply_ne_top c)).mp ((h p).trans (h q).symm)

variable {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

theorem outcomeAt_privacy (u : ℝ) (hu : 0 ≤ u) (hn : sizeThreshold ≤ Fintype.card V) :
    let η := temperature (Fintype.card C) u
    ApproxDifferentiallyPrivate (fun σ : Profile V C ↦ outcomeAt σ η (temperature_pos _ hu))
      (2 * a * η / Fintype.card V) (Real.exp (-u) / Fintype.card V) := by
  classical
  let η := temperature (Fintype.card C) u
  have hη : 0 < η := temperature_pos _ hu
  have ha : 0 ≤ a := by linarith [four_le_a]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hη.le) (Nat.cast_nonneg _),
    div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _), ?_⟩
  intro σ τ hadj S
  change Lottery.eventProbability (Lottery.kernelMixture _ _) S ≤
    Real.exp _ * Lottery.eventProbability (Lottery.kernelMixture _ _) S + _
  rw [Lottery.eventProbability_kernelMixture, Lottery.eventProbability_kernelMixture]
  exact listExpectation_local_le σ τ hn u hu
    (fun L ↦ BiasedMetric.localListAverageDrift_replacement L baseListLength_pos hadj)
    (fun L ↦ Lottery.eventProbability (L.toLottery baseListLength_pos) S)
    (fun L ↦ ⟨Lottery.eventProbability_nonneg _ _, Lottery.eventProbability_le_one _ _⟩)

theorem subtractedRule_privacy {V : Type} [Fintype V] [Nonempty V] (hn : sizeThreshold ≤ Fintype.card V) :
    ApproxDifferentiallyPrivate (RuleFamily.fixed (V := V) (subtractedRule C))
      ((2 * a * temperatureCoefficient) * logRate (Fintype.card C) (Fintype.card V))
      (1 / (Fintype.card V : ℝ)) := by
  have ha : 0 ≤ 2 * a := by linarith [four_le_a]
  have hB := mul_nonneg ha temperatureCoefficient_pos.le
  have hrate : 0 ≤ logRate (Fintype.card C) (Fintype.card V) :=
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨mul_nonneg hB hrate, by positivity, ?_⟩
  intro σ τ hadj S
  by_cases hm : 2 ≤ Fintype.card C
  · have hdp := outcomeAt_privacy (C := C) 0 le_rfl hn
    have he := hdp.2.2 σ τ hadj S
    simp only [temperature_zero, neg_zero, Real.exp_zero] at he
    apply he.trans
    apply add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (Lottery.eventProbability_nonneg _ _)) le_rfl
    unfold logRate
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (baseTemperature_le_log hm) ha
  · letI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have he := lottery_eq_of_subsingleton ((subtractedRule C).outcome σ) ((subtractedRule C).outcome τ)
    change releasedWinnerProbability ((subtractedRule C).outcome σ) S ≤ _
    rw [he]
    have hp := Lottery.eventProbability_nonneg ((subtractedRule C).outcome τ) S
    have he1 := Real.one_le_exp (mul_nonneg hB hrate)
    exact (le_mul_of_one_le_left hp he1).trans (le_add_of_nonneg_right (by positivity))

end
end MetricVoting.Proposed


