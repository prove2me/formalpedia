-- Prove2me | Definitions.hex_25.hex_f5.Def_MetricVoting_Sensitivity_KDeletionGibbs
-- name    : MetricVoting_Sensitivity_KDeletionGibbs
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:41:21.974737+00:00
-- url     : https://prove2.me/theorems/25f5df35-f4a7-5b07-a90a-d6bf7530b97b
-- title:
--   The multiple-deletion corollary for the manuscript Gibbs family
-- statement:
--   This file discharges the two generic hypotheses in `Sensitivity.KDeletion`
--   using the pointwise Gibbs deletion theorem and voter equivariance.

import Definitions.hex_b1.hex_c8.Def_MetricVoting_Sensitivity_KDeletion
import Definitions.hex_65.hex_50.Def_MetricVoting_Sensitivity_Main
import Definitions.hex_0c.hex_84.Def_MetricVoting_Gibbs_Equivariance

/-!
# The multiple-deletion corollary for the manuscript Gibbs family

This file discharges the two generic hypotheses in `Sensitivity.KDeletion`
using the pointwise Gibbs deletion theorem and voter equivariance.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped ENNReal Classical

noncomputable section

universe u v

/-- The manuscript Gibbs family is anonymous under arbitrary equivalences of
finite nonempty voter types. -/
theorem biasedMetricGibbsFamily_voterAnonymous
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 0 < K) (gamma uParam : ℝ)
    (hgood : UniformGoodListHypothesis.{u, v} C K hK gamma) :
    Sensitivity.VoterAnonymous
      (biasedMetricGibbsFamily C K hK gamma uParam hgood) := by
  intro V W _instV _nonemptyV _instW _nonemptyW equiv sigma
  let hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda sigma L hK ≠ ⊤ :=
    exists_finite_listEnergy_of_good sigma K hK gamma (hgood sigma)
  have h := MetricVoting.gibbsRule_anonymous equiv sigma
    (listInverseTemperature K (Fintype.card C) gamma uParam)
    hK hfinite
  simpa only [biasedMetricGibbsFamily, biasedMetricGibbsOutcome,
    listEnergy] using h

/-- The arbitrary-voter-type theorem in `Sensitivity.Main` is exactly the
uniform one-deletion rate needed by the generic telescoping result. -/
theorem biasedMetricGibbsFamily_oneDeletionRateBound
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (gamma uParam : ℝ)
    (hgamma : gamma ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{u, v} C K
      (Nat.zero_lt_of_lt hK) gamma)
    (hchar : UniformCharacterizationHypothesis.{u, v} C) :
    Sensitivity.OneDeletionRateBound
      (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
        gamma uParam hgood)
      (sensitivityConstant K gamma *
        listSensitivityRate K (Fintype.card C) uParam) := by
  intro V _instV _nonemptyV sigma d voter hV
  letI : Fintype {w : V // w ≠ voter} := Fintype.ofFinite _
  letI : Nonempty {w : V // w ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  simpa only [biasedMetricGibbsFamily] using
    (candidateEMD_biasedMetricGibbsOutcome_delete_le
      K hK gamma uParam hgamma hu hgood hchar sigma d voter hV)

/-- `cor:k-deletion-average-sensitivity`, exact summation form. -/
theorem kDeletionSensitivity_biasedMetricGibbsFamily_le
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (gamma uParam : ℝ)
    (hgamma : gamma ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K
      (Nat.zero_lt_of_lt hK) gamma)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n k : ℕ) (hk : k < n) :
    Sensitivity.kDeletionSensitivity
        (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
          gamma uParam hgood) n k hk ≤
      ENNReal.ofReal
        ((sensitivityConstant K gamma *
            listSensitivityRate K (Fintype.card C) uParam) *
          Sensitivity.deletionTelescopingWeight n k) := by
  apply Sensitivity.kDeletionSensitivity_le_telescopingWeight
  · have hsmall : 0 ≤ smallSensitivityConstant K gamma := by
      unfold smallSensitivityConstant
      exact mul_nonneg (div_nonneg (by norm_num) hgamma.1.le)
        (weightedStabilityConstant_pos K (1 - gamma)).le
    have hsens : 0 ≤ sensitivityConstant K gamma :=
      hsmall.trans (le_max_left _ _)
    have hrate : 0 ≤ listSensitivityRate K (Fintype.card C) uParam :=
      (listSensitivityRate_pos K uParam hu).le
    positivity
  · exact biasedMetricGibbsFamily_voterAnonymous
      K (Nat.zero_lt_of_lt hK) gamma uParam hgood
  · exact biasedMetricGibbsFamily_oneDeletionRateBound
      K hK gamma uParam hgamma hu hgood hchar

/-- `cor:k-deletion-average-sensitivity`, simplified form for `k ≤ n/2`. -/
theorem kDeletionSensitivity_biasedMetricGibbsFamily_le_four_mul_div
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (gamma uParam : ℝ)
    (hgamma : gamma ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K
      (Nat.zero_lt_of_lt hK) gamma)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n k : ℕ) (hkpos : 0 < k) (hkhalf : k ≤ n / 2) :
    Sensitivity.kDeletionSensitivity
        (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
          gamma uParam hgood) n k (by omega) ≤
      ENNReal.ofReal
        (4 * (sensitivityConstant K gamma *
          listSensitivityRate K (Fintype.card C) uParam) * k / n) := by
  apply Sensitivity.kDeletionSensitivity_le_four_mul_div
  · have hsmall : 0 ≤ smallSensitivityConstant K gamma := by
      unfold smallSensitivityConstant
      exact mul_nonneg (div_nonneg (by norm_num) hgamma.1.le)
        (weightedStabilityConstant_pos K (1 - gamma)).le
    have hsens : 0 ≤ sensitivityConstant K gamma :=
      hsmall.trans (le_max_left _ _)
    have hrate : 0 ≤ listSensitivityRate K (Fintype.card C) uParam :=
      (listSensitivityRate_pos K uParam hu).le
    positivity
  · exact biasedMetricGibbsFamily_voterAnonymous
      K (Nat.zero_lt_of_lt hK) gamma uParam hgood
  · exact biasedMetricGibbsFamily_oneDeletionRateBound
      K hK gamma uParam hgamma hu hgood hchar
  · exact hkpos
  · exact hkhalf

/-- The same Gibbs corollary in `O(k/(n-k))` form. -/
theorem kDeletionSensitivity_biasedMetricGibbsFamily_le_two_mul_div_sub
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (gamma uParam : ℝ)
    (hgamma : gamma ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K
      (Nat.zero_lt_of_lt hK) gamma)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n k : ℕ) (hn : 0 < n) (hkhalf : k ≤ n / 2) :
    Sensitivity.kDeletionSensitivity
        (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
          gamma uParam hgood) n k (by omega) ≤
      ENNReal.ofReal
        (2 * (sensitivityConstant K gamma *
          listSensitivityRate K (Fintype.card C) uParam) * k /
            (n - k : ℕ)) := by
  apply Sensitivity.kDeletionSensitivity_le_two_mul_div_sub
  · have hsmall : 0 ≤ smallSensitivityConstant K gamma := by
      unfold smallSensitivityConstant
      exact mul_nonneg (div_nonneg (by norm_num) hgamma.1.le)
        (weightedStabilityConstant_pos K (1 - gamma)).le
    have hsens : 0 ≤ sensitivityConstant K gamma :=
      hsmall.trans (le_max_left _ _)
    have hrate : 0 ≤ listSensitivityRate K (Fintype.card C) uParam :=
      (listSensitivityRate_pos K uParam hu).le
    positivity
  · exact biasedMetricGibbsFamily_voterAnonymous
      K (Nat.zero_lt_of_lt hK) gamma uParam hgood
  · exact biasedMetricGibbsFamily_oneDeletionRateBound
      K hK gamma uParam hgamma hu hgood hchar
  · exact hn
  · exact hkhalf

end

end MetricVoting.Gibbs


