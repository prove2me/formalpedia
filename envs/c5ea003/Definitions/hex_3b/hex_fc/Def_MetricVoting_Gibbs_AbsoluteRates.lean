-- Prove2me | Definitions.hex_3b.hex_fc.Def_MetricVoting_Gibbs_AbsoluteRates
-- name    : MetricVoting_Gibbs_AbsoluteRates
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:50:37.708483+00:00
-- url     : https://prove2.me/theorems/3bfc2bc0-e708-5e57-9ef8-36cd03636713
-- title:
--   Absolute rate constants for the final Gibbs rules
-- statement:
--   Once bounded randomness fixes one list length and one positive ratio gap, the
--   manuscript's `O`-bounds have explicit constants.  This file defines those
--   constants and proves the elementary absorption inequalities used by the
--   paper-facing absolute corollaries.

import Definitions.hex_a7.hex_49.Def_MetricVoting_Gibbs_Absolute
import Definitions.hex_0f.hex_13.Def_MetricVoting_Privacy_Main

/-!
# Absolute rate constants for the final Gibbs rules

Once bounded randomness fixes one list length and one positive ratio gap, the
manuscript's `O`-bounds have explicit constants.  This file defines those
constants and proves the elementary absorption inequalities used by the
paper-facing absolute corollaries.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

noncomputable section

universe u v

/-- An explicit absolute constant for the sensitivity rates.  The factor two
absorbs the two additive units at `u = 1` and also the `Q_delta` temperature. -/
def AbsoluteGoodListData.sensitivityRateConstant
    (data : AbsoluteGoodListData.{u, v}) : Real :=
  2 * sensitivityConstant data.listLength data.ratioGap * data.listLength

/-- An explicit absolute constant for the released-winner privacy exponent. -/
def AbsoluteGoodListData.privacyRateConstant
    (data : AbsoluteGoodListData.{u, v}) : Real :=
  2 * ((16 / data.ratioGap) *
      BiasedMetric.ratioChangeCoefficient data.listLength
        (1 - data.ratioGap / 2)) * data.listLength

/-- The absolute lower threshold on the number of voters in the privacy
theorem. -/
def AbsoluteGoodListData.privacySizeConstant
    (data : AbsoluteGoodListData.{u, v}) : Real :=
  listPrivacySizeThreshold data.listLength data.ratioGap

theorem sensitivityConstant_pos_of_gap
    (data : AbsoluteGoodListData.{u, v}) :
    0 < sensitivityConstant data.listLength data.ratioGap := by
  have hfactor : 0 < 32 / data.ratioGap := by
    exact div_pos (by norm_num) data.ratioGap_mem.1
  have hweighted :
      0 < weightedStabilityConstant data.listLength (1 - data.ratioGap) :=
    weightedStabilityConstant_pos _ _
  have hsmall :
      0 < smallSensitivityConstant data.listLength data.ratioGap := by
    unfold smallSensitivityConstant
    positivity
  exact hsmall.trans_le (le_max_left _ _)

theorem AbsoluteGoodListData.sensitivityRateConstant_pos
    (data : AbsoluteGoodListData.{u, v}) :
    0 < data.sensitivityRateConstant := by
  have hK : 0 < (data.listLength : Real) := by
    exact_mod_cast data.listLength_pos
  have hsens := sensitivityConstant_pos_of_gap data
  unfold sensitivityRateConstant
  exact mul_pos (mul_pos (by norm_num) hsens) hK

theorem AbsoluteGoodListData.privacyRateConstant_pos
    (data : AbsoluteGoodListData.{u, v}) :
    0 < data.privacyRateConstant := by
  have hK : 0 < (data.listLength : Real) := by
    exact_mod_cast data.listLength_pos
  have henergy : 0 ≤ 1 - data.ratioGap / 2 := by
    linarith [data.ratioGap_mem.2]
  have hcoefficient :
      0 < BiasedMetric.ratioChangeCoefficient data.listLength
        (1 - data.ratioGap / 2) := by
    unfold BiasedMetric.ratioChangeCoefficient
    positivity
  have hfactor : 0 < 16 / data.ratioGap :=
    div_pos (by norm_num) data.ratioGap_mem.1
  unfold privacyRateConstant
  exact mul_pos (mul_pos (by norm_num) (mul_pos hfactor hcoefficient)) hK

theorem AbsoluteGoodListData.privacySizeConstant_pos
    (data : AbsoluteGoodListData.{u, v}) :
    0 < data.privacySizeConstant := by
  have henergy : 0 ≤ 1 - data.ratioGap / 2 := by
    linarith [data.ratioGap_mem.2]
  have hcoefficient :
      0 < BiasedMetric.ratioChangeCoefficient data.listLength
        (1 - data.ratioGap / 2) := by
    unfold BiasedMetric.ratioChangeCoefficient
    positivity
  have hfactor : 0 < 8 / data.ratioGap :=
    div_pos (by norm_num) data.ratioGap_mem.1
  unfold privacySizeConstant listPrivacySizeThreshold
  exact mul_pos hfactor hcoefficient

/-- At `u = 1`, the exact list rate is bounded by an absolute multiple of
`log m + 1`. -/
theorem AbsoluteGoodListData.listSensitivityRate_one_le
    (data : AbsoluteGoodListData.{u, v}) (m : Nat) :
    listSensitivityRate data.listLength m 1 ≤
      2 * data.listLength * (Real.log m + 1) := by
  have hK : (1 : Real) ≤ data.listLength := by
    exact_mod_cast data.listLength_pos
  have hlog : 0 ≤ Real.log (m : Real) := Real.log_natCast_nonneg _
  unfold listSensitivityRate
  nlinarith

/-- For `u_delta = max {1, log (1/delta)}`, the exact list rate is bounded by
an absolute multiple of `log m + log (1/delta) + 1`. -/
theorem AbsoluteGoodListData.listSensitivityRate_delta_le
    (data : AbsoluteGoodListData.{u, v}) (m : Nat)
    (δ : Real) (hδ : δ ∈ Set.Ioo (0 : Real) 1) :
    listSensitivityRate data.listLength m (deltaTemperatureParameter δ) ≤
      2 * data.listLength *
        (Real.log m + Real.log (1 / δ) + 1) := by
  have hK : (1 : Real) ≤ data.listLength := by
    exact_mod_cast data.listLength_pos
  have hlogm : 0 ≤ Real.log (m : Real) := Real.log_natCast_nonneg _
  have honeDiv : 1 < 1 / δ := by
    rw [lt_div_iff₀ hδ.1]
    simpa using hδ.2
  have hlogδ : 0 ≤ Real.log (1 / δ) :=
    (Real.log_nonneg honeDiv.le)
  have hu : deltaTemperatureParameter δ ≤ Real.log (1 / δ) + 1 := by
    unfold deltaTemperatureParameter
    exact max_le (by linarith) (by linarith)
  unfold listSensitivityRate
  nlinarith

theorem AbsoluteGoodListData.sensitivityCoefficient_one_le
    (data : AbsoluteGoodListData.{u, v}) (m n : Nat) (hn : 0 < n) :
    sensitivityConstant data.listLength data.ratioGap *
          listSensitivityRate data.listLength m 1 / n ≤
      data.sensitivityRateConstant * (Real.log m + 1) / n := by
  have hnReal : (0 : Real) < n := by exact_mod_cast hn
  rw [div_le_div_iff_of_pos_right hnReal]
  have hsens := (sensitivityConstant_pos_of_gap data).le
  have hrate := data.listSensitivityRate_one_le m
  unfold sensitivityRateConstant
  nlinarith

theorem AbsoluteGoodListData.sensitivityCoefficient_delta_le
    (data : AbsoluteGoodListData.{u, v}) (m n : Nat) (hn : 0 < n)
    (δ : Real) (hδ : δ ∈ Set.Ioo (0 : Real) 1) :
    sensitivityConstant data.listLength data.ratioGap *
          listSensitivityRate data.listLength m
            (deltaTemperatureParameter δ) / n ≤
      data.sensitivityRateConstant *
        (Real.log m + Real.log (1 / δ) + 1) / n := by
  have hnReal : (0 : Real) < n := by exact_mod_cast hn
  rw [div_le_div_iff_of_pos_right hnReal]
  have hsens := (sensitivityConstant_pos_of_gap data).le
  have hrate := data.listSensitivityRate_delta_le m δ hδ
  unfold sensitivityRateConstant
  nlinarith

theorem AbsoluteGoodListData.privacyEpsilon_delta_le
    (data : AbsoluteGoodListData.{u, v}) (m n : Nat) (hn : 0 < n)
    (δ : Real) (hδ : δ ∈ Set.Ioo (0 : Real) 1) :
    listPrivacyEpsilon data.listLength m n data.ratioGap
          (deltaTemperatureParameter δ) ≤
      data.privacyRateConstant *
        (Real.log m + Real.log (1 / δ) + 1) / n := by
  have hnReal : (0 : Real) < n := by exact_mod_cast hn
  have henergy : 0 ≤ 1 - data.ratioGap / 2 := by
    linarith [data.ratioGap_mem.2]
  have hbase : 0 ≤ (16 / data.ratioGap) *
      BiasedMetric.ratioChangeCoefficient data.listLength
        (1 - data.ratioGap / 2) := by
    exact mul_nonneg (div_nonneg (by norm_num) data.ratioGap_mem.1.le)
      (BiasedMetric.ratioChangeCoefficient_nonnegative _ henergy)
  unfold listPrivacyEpsilon
  rw [div_le_div_iff_of_pos_right hnReal]
  have hrate := data.listSensitivityRate_delta_le m δ hδ
  unfold privacyRateConstant
  unfold listSensitivityRate at hrate
  nlinarith

end

end MetricVoting.Gibbs


