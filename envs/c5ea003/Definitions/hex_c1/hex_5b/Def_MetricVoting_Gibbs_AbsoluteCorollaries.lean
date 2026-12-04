-- Prove2me | Definitions.hex_c1.hex_5b.Def_MetricVoting_Gibbs_AbsoluteCorollaries
-- name    : MetricVoting_Gibbs_AbsoluteCorollaries
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:00:39.676743+00:00
-- url     : https://prove2.me/theorems/c15bb941-76ca-5189-b624-acaa4812c032
-- title:
--   Gibbs corollaries from absolute good-list data
-- statement:
--   This file packages the generic distortion, sensitivity, and privacy theorems
--   using one universe-uniform `AbsoluteGoodListData` witness.  No paper-facing
--   claim depends on this module's theorem names.

import Definitions.hex_3b.hex_fc.Def_MetricVoting_Gibbs_AbsoluteRates
import Definitions.hex_25.hex_f5.Def_MetricVoting_Sensitivity_KDeletionGibbs

/-!
# Gibbs corollaries from absolute good-list data

This file packages the generic distortion, sensitivity, and privacy theorems
using one universe-uniform `AbsoluteGoodListData` witness.  No paper-facing
claim depends on this module's theorem names.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped ENNReal

noncomputable section

universe u v

/-- Restrict universe-uniform good-list data to the size-indexed rule families
used by the sensitivity and privacy definitions. -/
def AbsoluteGoodListData.finGoodLists
    (data : AbsoluteGoodListData.{u, v})
    (C : Type v) [Fintype C] [Nonempty C] :
    UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := by
  intro V _ _ _ _ sigma
  let e : ULift.{u} V ≃ V := Equiv.ulift
  let lifted : Profile (ULift.{u} V) C := Profile.relabelVoters e sigma
  obtain ⟨L, hfinite, hbound⟩ := data.guarantee C lifted
  have hinvariant :
      BiasedMetric.listLambda lifted L data.listLength_pos =
        BiasedMetric.listLambda sigma L data.listLength_pos := by
    exact BiasedMetric.listLambda_relabelVoters_of_characterization
      e sigma (BiasedMetric.characterizationAt sigma)
        (BiasedMetric.characterizationAt lifted) L data.listLength_pos
  refine ⟨L, ?_, ?_⟩
  · simpa [hinvariant] using hfinite
  · simpa [hinvariant] using hbound

/-- At inverse-temperature parameter `u = 1`, the absolute good-list witness
gives the manuscript distortion bound and one common absolute upper bound for
both worst-case and average sensitivity. -/
theorem AbsoluteGoodListData.gibbsOneGuarantees
    (data : AbsoluteGoodListData.{u, v})
    {C : Type v} [Fintype C] [Nonempty C]
    (n : Nat) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
      data.ratioGap 1 hgood
    ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
        ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
      Sensitivity.worstCaseSensitivity F n hn ≤
        ENNReal.ofReal
          (data.sensitivityRateConstant *
            (Real.log (Fintype.card C) + 1) / n) ∧
      Sensitivity.averageSensitivity F n hn ≤
        ENNReal.ofReal
          (data.sensitivityRateConstant *
            (Real.log (Fintype.card C) + 1) / n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
  let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
    data.ratioGap 1 hgood
  have hK : 1 ≤ data.listLength := data.listLength_pos
  have hworst := worstCaseSensitivity_biasedMetricGibbsFamily_le
    data.listLength hK data.ratioGap 1 data.ratioGap_mem (by norm_num)
      hgood (BiasedMetric.uniformCharacterization C) n hn
  have haverage := averageSensitivity_biasedMetricGibbsFamily_le
    data.listLength hK data.ratioGap 1 data.ratioGap_mem (by norm_num)
      hgood (BiasedMetric.uniformCharacterization C) n hn
  have hrate := data.sensitivityCoefficient_one_le
    (Fintype.card C) n (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa [F] using
      (ruleDistortion_biasedMetricGibbsFamily_le
        data.listLength data.listLength_pos data.ratioGap 1
          data.ratioGap_mem (by norm_num) hgood
            (BiasedMetric.uniformCharacterization C) (V := Fin n))
  · simpa [F] using hworst.trans (ENNReal.ofReal_le_ofReal hrate)
  · simpa [F] using haverage.trans (ENNReal.ofReal_le_ofReal hrate)

/-- For `u_delta = max {1, log (1/delta)}`, the same absolute witness gives
distortion, worst-case sensitivity, and replacement approximate-DP.  The
exact sensitivity coefficient and privacy epsilon are both bounded by the
explicit absolute rates defined in `AbsoluteRates`. -/
theorem AbsoluteGoodListData.gibbsDeltaGuarantees
    (data : AbsoluteGoodListData.{u, v})
    {C : Type v} [Fintype C] [Nonempty C]
    (delta : Real) (hdelta : delta ∈ Set.Ioo (0 : Real) 1)
    (n : Nat) (hn : 2 ≤ n)
    (hsize : data.privacySizeConstant ≤ (n : Real)) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
      data.ratioGap (deltaTemperatureParameter delta) hgood
    let sensitivityRate := data.sensitivityRateConstant *
      (Real.log (Fintype.card C) + Real.log (1 / delta) + 1) / n
    let privacyRate := data.privacyRateConstant *
      (Real.log (Fintype.card C) + Real.log (1 / delta) + 1) / n
    ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
        ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
      Sensitivity.worstCaseSensitivity F n hn ≤
        ENNReal.ofReal sensitivityRate ∧
      listPrivacyEpsilon data.listLength (Fintype.card C) n
          data.ratioGap (deltaTemperatureParameter delta) ≤ privacyRate ∧
      ApproxDifferentiallyPrivate
        (RuleFamily.fixed (V := Fin n) F)
        (listPrivacyEpsilon data.listLength (Fintype.card C) n
          data.ratioGap (deltaTemperatureParameter delta)) delta := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
  let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
    data.ratioGap (deltaTemperatureParameter delta) hgood
  let sensitivityRate := data.sensitivityRateConstant *
    (Real.log (Fintype.card C) + Real.log (1 / delta) + 1) / n
  let privacyRate := data.privacyRateConstant *
    (Real.log (Fintype.card C) + Real.log (1 / delta) + 1) / n
  have hK : 1 ≤ data.listLength := data.listLength_pos
  have hsensExact := worstCaseSensitivity_biasedMetricGibbsFamily_delta_le
    data.listLength hK data.ratioGap delta data.ratioGap_mem hdelta hgood
      (BiasedMetric.uniformCharacterization C) n hn
  have hsensRate := data.sensitivityCoefficient_delta_le
    (Fintype.card C) n (by omega) delta hdelta
  have hprivacyRate := data.privacyEpsilon_delta_le
    (Fintype.card C) n (by omega) delta hdelta
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [F] using
      (ruleDistortion_biasedMetricGibbsFamily_le
        data.listLength data.listLength_pos data.ratioGap
          (deltaTemperatureParameter delta) data.ratioGap_mem
            (one_le_deltaTemperatureParameter delta) hgood
              (BiasedMetric.uniformCharacterization C) (V := Fin n))
  · simpa [F, sensitivityRate] using
      hsensExact.trans (ENNReal.ofReal_le_ofReal hsensRate)
  · simpa [privacyRate] using hprivacyRate
  · simpa [F, AbsoluteGoodListData.privacySizeConstant] using
      (approximateDifferentialPrivacy_biasedMetricGibbsFamily_delta
        data.listLength data.listLength_pos data.ratioGap delta
          data.ratioGap_mem hdelta hgood n (by omega) hsize)

/-- The commonly used specialization `delta = 1/n`, with the two absolute
rates simplified to `log m + log n + 1`. -/
theorem AbsoluteGoodListData.gibbsInverseVoterCountGuarantees
    (data : AbsoluteGoodListData.{u, v})
    {C : Type v} [Fintype C] [Nonempty C]
    (n : Nat) (hn : 2 ≤ n)
    (hsize : data.privacySizeConstant ≤ (n : Real)) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let delta : Real := 1 / n
    let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
      data.ratioGap (deltaTemperatureParameter delta) hgood
    let sensitivityRate := data.sensitivityRateConstant *
      (Real.log (Fintype.card C) + Real.log n + 1) / n
    let privacyRate := data.privacyRateConstant *
      (Real.log (Fintype.card C) + Real.log n + 1) / n
    ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
        ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
      Sensitivity.worstCaseSensitivity F n hn ≤
        ENNReal.ofReal sensitivityRate ∧
      listPrivacyEpsilon data.listLength (Fintype.card C) n
          data.ratioGap (deltaTemperatureParameter delta) ≤ privacyRate ∧
      ApproxDifferentiallyPrivate
        (RuleFamily.fixed (V := Fin n) F)
        (listPrivacyEpsilon data.listLength (Fintype.card C) n
          data.ratioGap (deltaTemperatureParameter delta)) delta := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let delta : Real := 1 / n
  have hnReal : (1 : Real) < n := by exact_mod_cast hn
  have hnNe : (n : Real) ≠ 0 := by positivity
  have hdelta : delta ∈ Set.Ioo (0 : Real) 1 := by
    dsimp [delta]
    constructor
    · positivity
    · rw [div_lt_one (by positivity : (0 : Real) < n)]
      exact hnReal
  have hbase := data.gibbsDeltaGuarantees
    (C := C) delta hdelta n hn hsize
  simpa [delta, hnNe] using hbase

/-- The exact telescoping and `4k/n` bounds for multiple deletions, specialized
to the rule supplied by absolute good-list data. -/
theorem AbsoluteGoodListData.gibbsKDeletionGuarantees
    (data : AbsoluteGoodListData.{u, v})
    {C : Type v} [Fintype C] [Nonempty C]
    (uParam : Real) (hu : 1 ≤ uParam)
    (n k : Nat) (hkpos : 0 < k) (hk : k < n) :
    let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
      data.ratioGap uParam hgood
    Sensitivity.kDeletionSensitivity F n k hk ≤
        ENNReal.ofReal
          ((sensitivityConstant data.listLength data.ratioGap *
              listSensitivityRate data.listLength (Fintype.card C) uParam) *
            Sensitivity.deletionTelescopingWeight n k) ∧
      (k ≤ n / 2 →
        Sensitivity.kDeletionSensitivity F n k hk ≤
          ENNReal.ofReal
            (4 * (sensitivityConstant data.listLength data.ratioGap *
              listSensitivityRate data.listLength (Fintype.card C) uParam) *
                k / n)) := by
  let hgood : UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
  let F := biasedMetricGibbsFamily C data.listLength data.listLength_pos
    data.ratioGap uParam hgood
  have hK : 1 ≤ data.listLength := data.listLength_pos
  constructor
  · simpa [F] using
      (kDeletionSensitivity_biasedMetricGibbsFamily_le
        data.listLength hK data.ratioGap uParam data.ratioGap_mem hu hgood
          (BiasedMetric.uniformCharacterization C) n k hk)
  · intro hkhalf
    simpa [F] using
      (kDeletionSensitivity_biasedMetricGibbsFamily_le_four_mul_div
        data.listLength hK data.ratioGap uParam data.ratioGap_mem hu hgood
          (BiasedMetric.uniformCharacterization C) n k hkpos hkhalf)

end

end MetricVoting.Gibbs


