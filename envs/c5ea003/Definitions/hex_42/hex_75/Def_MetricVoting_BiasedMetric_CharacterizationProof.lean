-- Prove2me | Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
-- name    : MetricVoting_BiasedMetric_CharacterizationProof
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:01:57.995479+00:00
-- url     : https://prove2.me/theorems/42752088-536d-531b-854a-8557af31add2
-- title:
--   Proof of the biased-metric ratio characterization
-- statement:
--   This file closes the previously explicit `CharacterizationAt` input.  The
--   lower bound uses the shortest-path biased metric constructed from a normalized
--   vector.  The upper bound associates to an arbitrary consistent pseudometric
--   the vector of candidate distances from an optimal candidate and proves the two
--   pointwise inequalities behind the biased-metric domination argument.

import Definitions.hex_79.hex_eb.Def_MetricVoting_BiasedMetric_Characterization
import Definitions.hex_a4.hex_4b.Def_MetricVoting_BiasedMetric_MetricConstruction

/-!
# Proof of the biased-metric ratio characterization

This file closes the previously explicit `CharacterizationAt` input.  The
lower bound uses the shortest-path biased metric constructed from a normalized
vector.  The upper bound associates to an arbitrary consistent pseudometric
the vector of candidate distances from an optimal candidate and proves the two
pointwise inequalities behind the biased-metric domination argument.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped BigOperators ENNReal

noncomputable section

universe u v

variable {V : Type u} {C : Type v} {sigma : Profile V C}

/-- Average cutoff of one candidate over the voters. -/
def candidateCutoffAverage [Fintype V] [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (candidate : C) : ℝ :=
  finiteAverage fun voter ↦ ellCutoff sigma x voter candidate

theorem candidateCutoffAverage_nonnegative
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (candidate : C) :
    0 ≤ candidateCutoffAverage sigma x candidate := by
  unfold candidateCutoffAverage finiteAverage
  exact div_nonneg
    (Finset.sum_nonneg fun voter _ ↦
      ellCutoff_nonnegative sigma x voter candidate)
    (Nat.cast_nonneg _)

theorem candidateCutoffAverage_eq_zero_of_coordinate_eq_zero
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (candidate : C)
    (hc : x candidate = 0) :
    candidateCutoffAverage sigma x candidate = 0 := by
  unfold candidateCutoffAverage finiteAverage
  have hzero : ∀ voter : V, ellCutoff sigma x voter candidate = 0 := by
    intro voter
    apply le_antisymm
    · exact (ellCutoff_le_coordinate sigma x voter candidate).trans_eq hc
    · exact ellCutoff_nonnegative sigma x voter candidate
  simp_rw [hzero]
  simp

/-- Candidate social cost in the biased metric splits into the common base
`R/2` and the candidate's average cutoff. -/
theorem candidateSocialCost_biasedConsistentPseudoMetric
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (candidate : C) :
    candidateSocialCost (biasedConsistentPseudoMetric sigma x) candidate =
      biasedDenominator sigma x / 2 +
        candidateCutoffAverage sigma x candidate := by
  rw [biasedDenominator_eq_finiteAverage_voterGap]
  unfold candidateSocialCost candidateCutoffAverage finiteAverage
  simp_rw [biasedConsistentPseudoMetric_voterCandidateDistance,
    biasedEdgeLength, voterBase]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  field_simp [hcard]
  simp_rw [add_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  rw [← Finset.mul_sum]
  ring

/-- Averaging the candidate cutoffs under `p` gives exactly the public
integral numerator. -/
theorem expectation_candidateCutoffAverage_eq_biasedNumerator
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    Lottery.expectation p (candidateCutoffAverage sigma x) =
      biasedNumerator sigma p x := by
  rw [biasedNumerator_eq_finiteThresholdSum]
  unfold Lottery.expectation candidateCutoffAverage finiteBiasedNumerator finiteAverage
  simp_rw [mul_div]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro voter _
  rw [Finset.mul_sum]

/-- Lottery social cost in the biased metric is `R/2 + L`. -/
theorem lotterySocialCost_biasedConsistentPseudoMetric
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    lotterySocialCost (biasedConsistentPseudoMetric sigma x) p =
      biasedDenominator sigma x / 2 + biasedNumerator sigma p x := by
  change Lottery.expectation p
      (candidateSocialCost (biasedConsistentPseudoMetric sigma x)) = _
  rw [show candidateSocialCost (biasedConsistentPseudoMetric sigma x) =
      fun candidate ↦ biasedDenominator sigma x / 2 +
        candidateCutoffAverage sigma x candidate by
      funext candidate
      exact candidateSocialCost_biasedConsistentPseudoMetric sigma x candidate]
  rw [Lottery.expectation_add, Lottery.expectation_const,
    expectation_candidateCutoffAverage_eq_biasedNumerator]

/-- The reference candidate of coordinate zero is optimal in the biased
metric, and its social cost is `R/2`. -/
theorem optimalSocialCost_biasedConsistentPseudoMetric
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    optimalSocialCost (biasedConsistentPseudoMetric sigma x) =
      biasedDenominator sigma x / 2 := by
  obtain ⟨reference, href⟩ := x.exists_zero
  apply le_antisymm
  · calc
      optimalSocialCost (biasedConsistentPseudoMetric sigma x) ≤
          candidateSocialCost (biasedConsistentPseudoMetric sigma x) reference :=
        optimalSocialCost_le _ reference
      _ = biasedDenominator sigma x / 2 := by
        rw [candidateSocialCost_biasedConsistentPseudoMetric,
          candidateCutoffAverage_eq_zero_of_coordinate_eq_zero sigma x reference href,
          add_zero]
  · obtain ⟨candidate, hc⟩ :=
      exists_optimalCandidate (biasedConsistentPseudoMetric sigma x)
    rw [← hc, candidateSocialCost_biasedConsistentPseudoMetric]
    exact le_add_of_nonneg_right
      (candidateCutoffAverage_nonnegative sigma x candidate)

/-- A constant voter--candidate distance of one supplies the baseline
distortion ratio one, including profiles for which a particular biased metric
has `0/0`. -/
def baselineConsistentPseudoMetric
    (sigma : Profile V C) : ConsistentPseudoMetric sigma where
  space := PseudoMetricSpace.induced
    (fun z : V ⊕ C ↦ z.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) inferInstance
  consistent := by
    intro voter a b _hab
    change dist (0 : ℝ) 1 ≤ dist (0 : ℝ) 1
    exact le_rfl

@[simp]
theorem baseline_voterCandidateDistance
    (sigma : Profile V C) (voter : V) (candidate : C) :
    (baselineConsistentPseudoMetric sigma).voterCandidateDistance voter candidate = 1 := by
  change dist (0 : ℝ) 1 = 1
  norm_num

theorem baseline_candidateSocialCost
    [Fintype V] [Nonempty V]
    (sigma : Profile V C) (candidate : C) :
    candidateSocialCost (baselineConsistentPseudoMetric sigma) candidate = 1 := by
  unfold candidateSocialCost
  simp

theorem baseline_lotterySocialCost
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) :
    lotterySocialCost (baselineConsistentPseudoMetric sigma) p = 1 := by
  unfold lotterySocialCost
  rw [show candidateSocialCost (baselineConsistentPseudoMetric sigma) =
      fun _ ↦ (1 : ℝ) by
      funext candidate
      exact baseline_candidateSocialCost sigma candidate]
  exact Lottery.expectation_const p 1

theorem baseline_optimalSocialCost
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    optimalSocialCost (baselineConsistentPseudoMetric sigma) = 1 := by
  obtain ⟨candidate, hc⟩ :=
    exists_optimalCandidate (baselineConsistentPseudoMetric sigma)
  rw [← hc, baseline_candidateSocialCost]

theorem one_le_profileDistortion
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) :
    1 ≤ profileDistortion sigma p := by
  calc
    1 = distortionRatio (baselineConsistentPseudoMetric sigma) p := by
      simp [distortionRatio, baseline_lotterySocialCost,
        baseline_optimalSocialCost, extendedRatio]
    _ ≤ profileDistortion sigma p :=
      le_iSup (fun d : ConsistentPseudoMetric sigma ↦ distortionRatio d p)
        (baselineConsistentPseudoMetric sigma)

/-- With positive denominator, the biased metric realizes the fixed-vector
ratio exactly. -/
theorem distortionRatio_biasedConsistentPseudoMetric_of_pos_denominator
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (hR : 0 < biasedDenominator sigma x) :
    distortionRatio (biasedConsistentPseudoMetric sigma x) p =
      1 + 2 * fixedVectorLambda sigma p x := by
  rw [distortionRatio, lotterySocialCost_biasedConsistentPseudoMetric,
    optimalSocialCost_biasedConsistentPseudoMetric,
    extendedRatio_of_pos_denominator (half_pos hR),
    fixedVectorLambda_of_pos_denominator sigma p x hR]
  have hreal :
      (biasedDenominator sigma x / 2 + biasedNumerator sigma p x) /
          (biasedDenominator sigma x / 2) =
        1 + 2 * (biasedNumerator sigma p x / biasedDenominator sigma x) := by
    field_simp [hR.ne']
  rw [hreal,
    ENNReal.ofReal_add zero_le_one
      (mul_nonneg (by norm_num)
        (div_nonneg (biasedNumerator_nonnegative sigma p x) hR.le)),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- Every fixed normalized vector gives a lower bound on profile distortion. -/
theorem one_add_two_fixedVectorLambda_le_profileDistortion
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    1 + 2 * fixedVectorLambda sigma p x ≤ profileDistortion sigma p := by
  by_cases hRzero : biasedDenominator sigma x = 0
  · by_cases hLzero : biasedNumerator sigma p x = 0
    · rw [fixedVectorLambda_zero_zero sigma p x hLzero hRzero]
      simpa using one_le_profileDistortion sigma p
    · have hLpos : 0 < biasedNumerator sigma p x :=
        lt_of_le_of_ne (biasedNumerator_nonnegative sigma p x) (Ne.symm hLzero)
      have hfixed : fixedVectorLambda sigma p x = ⊤ :=
        fixedVectorLambda_eq_top sigma p x hLpos hRzero
      have hcost :
          lotterySocialCost (biasedConsistentPseudoMetric sigma x) p =
            biasedNumerator sigma p x := by
        rw [lotterySocialCost_biasedConsistentPseudoMetric, hRzero]
        norm_num
      have hopt :
          optimalSocialCost (biasedConsistentPseudoMetric sigma x) = 0 := by
        rw [optimalSocialCost_biasedConsistentPseudoMetric, hRzero]
        norm_num
      have hratio :
          distortionRatio (biasedConsistentPseudoMetric sigma x) p = ⊤ := by
        rw [distortionRatio, hcost, hopt]
        exact extendedRatio_pos_zero hLpos
      have htop : profileDistortion sigma p = ⊤ := by
        apply top_unique
        rw [← hratio]
        exact le_iSup
          (fun d : ConsistentPseudoMetric sigma ↦ distortionRatio d p)
          (biasedConsistentPseudoMetric sigma x)
      simp [hfixed, htop]
  · have hRpos : 0 < biasedDenominator sigma x :=
      lt_of_le_of_ne (biasedDenominator_nonnegative sigma x) (Ne.symm hRzero)
    rw [← distortionRatio_biasedConsistentPseudoMetric_of_pos_denominator
      sigma p x hRpos]
    exact le_iSup
      (fun d : ConsistentPseudoMetric sigma ↦ distortionRatio d p)
      (biasedConsistentPseudoMetric sigma x)

/-- Two distinct candidates produce a normalized zero--one vector. -/
noncomputable def normalizedVectorOfDistinct {C : Type v}
    (zeroCandidate oneCandidate : C) (hne : zeroCandidate ≠ oneCandidate) :
    NormalizedVector C := by
  classical
  exact
    { toFun := fun candidate ↦ if candidate = oneCandidate then 1 else 0
      nonnegative := fun candidate ↦ by split_ifs <;> norm_num
      le_one := fun candidate ↦ by split_ifs <;> norm_num
      exists_zero := ⟨zeroCandidate, by simp [hne]⟩
      exists_one := ⟨oneCandidate, by simp⟩ }

/-- Candidate types of cardinality at least two have a normalized vector. -/
theorem normalizedVector_nonempty [Fintype C] [Nonempty C]
    (hcard : 2 ≤ Fintype.card C) : Nonempty (NormalizedVector C) := by
  let zeroCandidate : C := Classical.choice inferInstance
  obtain ⟨oneCandidate, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card C) zeroCandidate
  exact ⟨normalizedVectorOfDistinct zeroCandidate oneCandidate hne.symm⟩

/-- Lower half of the ratio characterization. -/
theorem one_add_two_lambda_le_profileDistortion
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hcard : 2 ≤ Fintype.card C) (sigma : Profile V C) (p : Lottery C) :
    1 + 2 * lambda sigma p ≤ profileDistortion sigma p := by
  letI : Nonempty (NormalizedVector C) := normalizedVector_nonempty hcard
  rw [lambda, ENNReal.mul_iSup, ENNReal.add_iSup]
  exact iSup_le fun x ↦
    one_add_two_fixedVectorLambda_le_profileDistortion sigma p x

/-! ## Domination of an arbitrary consistent pseudometric -/

/-- Largest candidate distance from a chosen reference candidate. -/
def candidateRadius [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (d.candidateDistance reference)

theorem candidateDistance_le_radius [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference candidate : C) :
    d.candidateDistance reference candidate ≤ candidateRadius d reference := by
  unfold candidateRadius
  exact Finset.le_sup' (d.candidateDistance reference) (Finset.mem_univ candidate)

theorem candidateRadius_nonnegative [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C) :
    0 ≤ candidateRadius d reference := by
  exact (d.candidateDistance_nonneg reference reference).trans
    (candidateDistance_le_radius d reference reference)

theorem exists_candidateDistance_eq_radius [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C) :
    ∃ candidate : C,
      d.candidateDistance reference candidate = candidateRadius d reference := by
  obtain ⟨candidate, _hc, hmax⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset C).Nonempty)
    (d.candidateDistance reference)
  exact ⟨candidate, hmax.symm⟩

/-- Candidate distances from `reference`, normalized by their positive
maximum. -/
def normalizedDistanceVector [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference) : NormalizedVector C where
  toFun candidate :=
    d.candidateDistance reference candidate / candidateRadius d reference
  nonnegative candidate := div_nonneg
    (d.candidateDistance_nonneg reference candidate) hradius.le
  le_one candidate := (div_le_one hradius).2
    (candidateDistance_le_radius d reference candidate)
  exists_zero := ⟨reference, by simp⟩
  exists_one := by
    obtain ⟨candidate, hc⟩ := exists_candidateDistance_eq_radius d reference
    exact ⟨candidate, by rw [hc]; exact div_self hradius.ne'⟩

@[simp]
theorem normalizedDistanceVector_apply [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference) (candidate : C) :
    normalizedDistanceVector d reference hradius candidate =
      d.candidateDistance reference candidate / candidateRadius d reference :=
  rfl

/-- In an arbitrary consistent pseudometric, the excess distance to candidate
`j` is bounded by the scaled cutoff of the normalized distance vector. -/
theorem voterCandidateDistance_sub_reference_le_scaled_ellCutoff
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference)
    (voter : V) (candidate : C) :
    d.voterCandidateDistance voter candidate -
        d.voterCandidateDistance voter reference ≤
      candidateRadius d reference *
        ellCutoff sigma (normalizedDistanceVector d reference hradius)
          voter candidate := by
  classical
  let x := normalizedDistanceVector d reference hradius
  obtain ⟨k, hkBad, hk⟩ :=
    exists_badCandidate_eq_ellCutoff sigma x voter candidate
  have hmetric :
      d.voterCandidateDistance voter candidate ≤
        d.voterCandidateDistance voter reference +
          d.candidateDistance reference k := by
    have htriangle :
        d.voterCandidateDistance voter k ≤
          d.voterCandidateDistance voter reference +
            d.candidateDistance reference k :=
      d.distance_triangle (Sum.inl voter) (Sum.inr reference) (Sum.inr k)
    by_cases hck : candidate = k
    · subst k
      exact htriangle
    · letI : LinearOrder C := sigma voter
      have hnot : ¬k < candidate :=
        (mem_badCandidates_iff sigma voter candidate k).mp hkBad
      have hle : candidate ≤ k := le_of_not_gt hnot
      have hlt : candidate < k := lt_of_le_of_ne hle hck
      exact (d.ordinal_consistency
        (show Profile.RanksAbove sigma voter candidate k from hlt)).trans htriangle
  have hscale :
      candidateRadius d reference * x k =
        d.candidateDistance reference k := by
    dsimp [x, normalizedDistanceVector]
    field_simp [hradius.ne']
  rw [hk, hscale]
  linarith

/-- Candidate-cost form of the excess cutoff bound. -/
theorem candidateSocialCost_sub_reference_le_scaled_cutoffAverage
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference) (candidate : C) :
    candidateSocialCost d candidate - candidateSocialCost d reference ≤
      candidateRadius d reference *
        candidateCutoffAverage sigma
          (normalizedDistanceVector d reference hradius) candidate := by
  unfold candidateSocialCost candidateCutoffAverage finiteAverage
  rw [div_sub_div_same, ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_le_sum fun voter (_hv : voter ∈ (Finset.univ : Finset V)) ↦
    voterCandidateDistance_sub_reference_le_scaled_ellCutoff
      d reference hradius voter candidate
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  calc
    (∑ voter : V,
        (d.voterCandidateDistance voter candidate -
          d.voterCandidateDistance voter reference)) /
          (Fintype.card V : ℝ) ≤
        (∑ voter : V, candidateRadius d reference *
          ellCutoff sigma (normalizedDistanceVector d reference hradius)
            voter candidate) / (Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right hsum hcard.le
    _ = candidateRadius d reference *
        ((∑ voter : V,
          ellCutoff sigma (normalizedDistanceVector d reference hradius)
            voter candidate) / (Fintype.card V : ℝ)) := by
      rw [← Finset.mul_sum]
      ring

/-- Lottery-cost form of biased-metric domination. -/
theorem lotterySocialCost_sub_reference_le_scaled_biasedNumerator
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (p : Lottery C) (reference : C)
    (hradius : 0 < candidateRadius d reference) :
    lotterySocialCost d p - candidateSocialCost d reference ≤
      candidateRadius d reference *
        biasedNumerator sigma p
          (normalizedDistanceVector d reference hradius) := by
  have hsum := Finset.sum_le_sum fun candidate
      (_hc : candidate ∈ (Finset.univ : Finset C)) ↦
    mul_le_mul_of_nonneg_left
      (candidateSocialCost_sub_reference_le_scaled_cutoffAverage
        d reference hradius candidate)
      (Lottery.realMass_nonneg p candidate)
  rw [← expectation_candidateCutoffAverage_eq_biasedNumerator
    sigma p (normalizedDistanceVector d reference hradius)]
  unfold lotterySocialCost Lottery.expectation
  have hmass := Lottery.sum_realMass_eq_one p
  calc
    (∑ candidate : C,
        Lottery.realMass p candidate * candidateSocialCost d candidate) -
        candidateSocialCost d reference =
      ∑ candidate : C, Lottery.realMass p candidate *
        (candidateSocialCost d candidate - candidateSocialCost d reference) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    _ ≤ ∑ candidate : C, Lottery.realMass p candidate *
        (candidateRadius d reference *
          candidateCutoffAverage sigma
            (normalizedDistanceVector d reference hradius) candidate) := hsum
    _ = candidateRadius d reference *
        (∑ candidate : C, Lottery.realMass p candidate *
          candidateCutoffAverage sigma
            (normalizedDistanceVector d reference hradius) candidate) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro candidate _
      ring

/-- Each ordinal gap of the normalized candidate-distance vector is paid for
by twice the reference distance of that voter. -/
theorem radius_mul_pairGap_le_two_voterReferenceDistance
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference)
    (voter : V) (a b : C) :
    candidateRadius d reference *
        pairGap sigma (normalizedDistanceVector d reference hradius) voter (a, b) ≤
      2 * d.voterCandidateDistance voter reference := by
  by_cases hab : Profile.RanksAbove sigma voter a b
  · let x := normalizedDistanceVector d reference hradius
    have hdistance :
        d.candidateDistance reference a - d.candidateDistance reference b ≤
          2 * d.voterCandidateDistance voter reference := by
      have h₁ : d.candidateDistance reference a ≤
          d.voterCandidateDistance voter reference +
            d.voterCandidateDistance voter a := by
        simpa [ConsistentPseudoMetric.candidateDistance,
          ConsistentPseudoMetric.voterCandidateDistance,
          d.distance_comm (Sum.inr reference) (Sum.inl voter)] using
            d.distance_triangle (Sum.inr reference) (Sum.inl voter) (Sum.inr a)
      have h₂ : d.voterCandidateDistance voter a ≤
          d.voterCandidateDistance voter b := d.ordinal_consistency hab
      have h₃ : d.voterCandidateDistance voter b ≤
          d.voterCandidateDistance voter reference +
            d.candidateDistance reference b :=
        d.distance_triangle (Sum.inl voter) (Sum.inr reference) (Sum.inr b)
      linarith
    by_cases hxab : x a ≤ x b
    · rw [pairGap, if_pos hab, max_eq_right (sub_nonpos.mpr hxab)]
      nlinarith [d.voterCandidateDistance_nonneg voter reference]
    · have hxdiff : 0 ≤ x a - x b := sub_nonneg.mpr (le_of_not_ge hxab)
      rw [pairGap, if_pos hab, max_eq_left hxdiff]
      change candidateRadius d reference *
          (d.candidateDistance reference a / candidateRadius d reference -
            d.candidateDistance reference b / candidateRadius d reference) ≤ _
      have hscale :
          candidateRadius d reference *
              (d.candidateDistance reference a / candidateRadius d reference -
                d.candidateDistance reference b / candidateRadius d reference) =
            d.candidateDistance reference a - d.candidateDistance reference b := by
        field_simp [hradius.ne']
      rw [hscale]
      exact hdistance
  · rw [pairGap, if_neg hab, mul_zero]
    exact mul_nonneg (by norm_num)
      (d.voterCandidateDistance_nonneg voter reference)

/-- Voter-gap form of the preceding pairwise inequality. -/
theorem radius_mul_voterGap_le_two_voterReferenceDistance
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference) (voter : V) :
    candidateRadius d reference *
        voterGap sigma (normalizedDistanceVector d reference hradius) voter ≤
      2 * d.voterCandidateDistance voter reference := by
  obtain ⟨a, b, hgap⟩ := exists_pair_eq_voterGap sigma
    (normalizedDistanceVector d reference hradius) voter
  rw [hgap]
  exact radius_mul_pairGap_le_two_voterReferenceDistance
    d reference hradius voter a b

/-- Denominator domination: scaled `R` is at most twice the reference social
cost. -/
theorem radius_mul_biasedDenominator_le_two_candidateSocialCost
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference : C)
    (hradius : 0 < candidateRadius d reference) :
    candidateRadius d reference *
        biasedDenominator sigma (normalizedDistanceVector d reference hradius) ≤
      2 * candidateSocialCost d reference := by
  rw [biasedDenominator_eq_finiteAverage_voterGap]
  unfold finiteAverage candidateSocialCost
  have hsum := Finset.sum_le_sum fun voter (_hv : voter ∈ (Finset.univ : Finset V)) ↦
    radius_mul_voterGap_le_two_voterReferenceDistance
      d reference hradius voter
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  calc
    candidateRadius d reference *
        ((∑ voter : V,
          voterGap sigma (normalizedDistanceVector d reference hradius) voter) /
            (Fintype.card V : ℝ)) =
      (∑ voter : V, candidateRadius d reference *
        voterGap sigma (normalizedDistanceVector d reference hradius) voter) /
          (Fintype.card V : ℝ) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (∑ voter : V, 2 * d.voterCandidateDistance voter reference) /
          (Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right hsum hcard.le
    _ = 2 * ((∑ voter : V, d.voterCandidateDistance voter reference) /
          (Fintype.card V : ℝ)) := by
      rw [← Finset.mul_sum]
      ring

/-- A finite upper bound on the fixed-vector extended ratio is equivalent to
the corresponding real cross-multiplied inequality. -/
theorem biasedNumerator_le_toReal_mul_biasedDenominator_of_fixed_le
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (Λ : ENNReal) (hΛ : Λ ≠ ⊤)
    (hle : fixedVectorLambda sigma p x ≤ Λ) :
    biasedNumerator sigma p x ≤
      Λ.toReal * biasedDenominator sigma x := by
  by_cases hRzero : biasedDenominator sigma x = 0
  · by_cases hLzero : biasedNumerator sigma p x = 0
    · simp [hLzero, hRzero]
    · have hLpos : 0 < biasedNumerator sigma p x :=
        lt_of_le_of_ne (biasedNumerator_nonnegative sigma p x) (Ne.symm hLzero)
      have hfixed : fixedVectorLambda sigma p x = ⊤ :=
        fixedVectorLambda_eq_top sigma p x hLpos hRzero
      have htop : Λ = ⊤ := top_unique (hfixed ▸ hle)
      exact (hΛ htop).elim
  · have hRpos : 0 < biasedDenominator sigma x :=
      lt_of_le_of_ne (biasedDenominator_nonnegative sigma x) (Ne.symm hRzero)
    rw [fixedVectorLambda_of_pos_denominator sigma p x hRpos] at hle
    have hreal := ENNReal.toReal_mono hΛ hle
    rw [ENNReal.toReal_ofReal
      (div_nonneg (biasedNumerator_nonnegative sigma p x) hRpos.le)] at hreal
    exact (div_le_iff₀ hRpos).mp hreal

/-- If all candidates have radius zero from `reference`, every candidate has
the same social cost. -/
theorem candidateSocialCost_eq_reference_of_radius_eq_zero
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (reference candidate : C)
    (hradius : candidateRadius d reference = 0) :
    candidateSocialCost d candidate = candidateSocialCost d reference := by
  have hcandidate : d.candidateDistance reference candidate = 0 := by
    apply le_antisymm
    · exact (candidateDistance_le_radius d reference candidate).trans_eq hradius
    · exact d.candidateDistance_nonneg reference candidate
  have hvoter : ∀ voter : V,
      d.voterCandidateDistance voter candidate =
        d.voterCandidateDistance voter reference := by
    intro voter
    apply le_antisymm
    · have h := d.distance_triangle
          (Sum.inl voter) (Sum.inr reference) (Sum.inr candidate)
      have hcandidate' :
          d.distance (Sum.inr reference) (Sum.inr candidate) = 0 := hcandidate
      rw [hcandidate', add_zero] at h
      exact h
    · have h := d.distance_triangle
          (Sum.inl voter) (Sum.inr candidate) (Sum.inr reference)
      have hreverse : d.candidateDistance candidate reference = 0 := by
        rw [d.candidateDistance_comm]
        exact hcandidate
      have hreverse' :
          d.distance (Sum.inr candidate) (Sum.inr reference) = 0 := hreverse
      rw [hreverse', add_zero] at h
      exact h
  unfold candidateSocialCost
  simp_rw [hvoter]

theorem lotterySocialCost_eq_reference_of_radius_eq_zero
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (p : Lottery C) (reference : C)
    (hradius : candidateRadius d reference = 0) :
    lotterySocialCost d p = candidateSocialCost d reference := by
  unfold lotterySocialCost
  rw [show candidateSocialCost d = fun _ ↦ candidateSocialCost d reference by
    funext candidate
    exact candidateSocialCost_eq_reference_of_radius_eq_zero
      d reference candidate hradius]
  exact Lottery.expectation_const p (candidateSocialCost d reference)

/-- Upper half of the characterization for one arbitrary consistent
pseudometric. -/
theorem distortionRatio_le_one_add_two_lambda
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (d : ConsistentPseudoMetric sigma) :
    distortionRatio d p ≤ 1 + 2 * lambda sigma p := by
  by_cases hΛtop : lambda sigma p = ⊤
  · simp [hΛtop]
  · obtain ⟨reference, href⟩ := exists_optimalCandidate d
    by_cases hradiusZero : candidateRadius d reference = 0
    · have hcost : lotterySocialCost d p = optimalSocialCost d := by
        rw [lotterySocialCost_eq_reference_of_radius_eq_zero
          d p reference hradiusZero, href]
      by_cases hoptZero : optimalSocialCost d = 0
      · rw [distortionRatio, hcost, hoptZero]
        simp [extendedRatio]
      · have hoptPos : 0 < optimalSocialCost d :=
          lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptZero)
        rw [distortionRatio, hcost, extendedRatio_of_pos_denominator hoptPos]
        calc
          ENNReal.ofReal (optimalSocialCost d / optimalSocialCost d) = 1 := by
            rw [div_self hoptZero]
            norm_num
          _ ≤ 1 + 2 * lambda sigma p :=
            le_add_of_nonneg_right (mul_nonneg (by norm_num) bot_le)
    · have hradiusPos : 0 < candidateRadius d reference :=
        lt_of_le_of_ne (candidateRadius_nonnegative d reference)
          (Ne.symm hradiusZero)
      let x := normalizedDistanceVector d reference hradiusPos
      let Λ := lambda sigma p
      have hΛfinite : Λ ≠ ⊤ := by simpa [Λ] using hΛtop
      have hfixed : fixedVectorLambda sigma p x ≤ Λ :=
        le_iSup (fun y : NormalizedVector C ↦ fixedVectorLambda sigma p y) x
      have hLR : biasedNumerator sigma p x ≤
          Λ.toReal * biasedDenominator sigma x :=
        biasedNumerator_le_toReal_mul_biasedDenominator_of_fixed_le
          sigma p x Λ hΛfinite hfixed
      have hcostExcess : lotterySocialCost d p - optimalSocialCost d ≤
          candidateRadius d reference * biasedNumerator sigma p x := by
        simpa [x, href] using
          lotterySocialCost_sub_reference_le_scaled_biasedNumerator
            d p reference hradiusPos
      have hden : candidateRadius d reference * biasedDenominator sigma x ≤
          2 * optimalSocialCost d := by
        simpa [x, href] using
          radius_mul_biasedDenominator_le_two_candidateSocialCost
            d reference hradiusPos
      have hΛnonneg : 0 ≤ Λ.toReal := ENNReal.toReal_nonneg
      have hrnonneg : 0 ≤ candidateRadius d reference := hradiusPos.le
      have hscaledNumerator :
          candidateRadius d reference * biasedNumerator sigma p x ≤
            2 * Λ.toReal * optimalSocialCost d := by
        calc
          candidateRadius d reference * biasedNumerator sigma p x ≤
              candidateRadius d reference *
                (Λ.toReal * biasedDenominator sigma x) :=
            mul_le_mul_of_nonneg_left hLR hrnonneg
          _ = Λ.toReal *
              (candidateRadius d reference * biasedDenominator sigma x) := by ring
          _ ≤ Λ.toReal * (2 * optimalSocialCost d) :=
            mul_le_mul_of_nonneg_left hden hΛnonneg
          _ = 2 * Λ.toReal * optimalSocialCost d := by ring
      have hcostBound : lotterySocialCost d p ≤
          (1 + 2 * Λ.toReal) * optimalSocialCost d := by
        have := hcostExcess.trans hscaledNumerator
        linarith
      by_cases hoptZero : optimalSocialCost d = 0
      · have hcostZero : lotterySocialCost d p = 0 := by
          apply le_antisymm
          · simpa [hoptZero] using hcostBound
          · exact lotterySocialCost_nonneg d p
        rw [distortionRatio, hcostZero, hoptZero]
        simp [extendedRatio]
      · have hoptPos : 0 < optimalSocialCost d :=
          lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptZero)
        rw [distortionRatio, extendedRatio_of_pos_denominator hoptPos]
        calc
          ENNReal.ofReal (lotterySocialCost d p / optimalSocialCost d) ≤
              ENNReal.ofReal (1 + 2 * Λ.toReal) := by
            apply ENNReal.ofReal_le_ofReal
            exact (div_le_iff₀ hoptPos).2 hcostBound
          _ = 1 + 2 * Λ := by
            rw [ENNReal.ofReal_add zero_le_one
              (mul_nonneg (by norm_num) hΛnonneg),
              ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
              ENNReal.ofReal_toReal hΛfinite]
            norm_num
          _ = 1 + 2 * lambda sigma p := by simp [Λ]

/-- Upper half of the ratio characterization after taking the supremum over
all consistent pseudometrics. -/
theorem profileDistortion_le_one_add_two_lambda
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) :
    profileDistortion sigma p ≤ 1 + 2 * lambda sigma p := by
  exact iSup_le fun d ↦ distortionRatio_le_one_add_two_lambda sigma p d

/-- Full proof of `prop:biased-ratio`, with no theorem argument or project
axiom. -/
theorem profileDistortion_eq_one_add_two_lambda
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hcard : 2 ≤ Fintype.card C) (sigma : Profile V C) (p : Lottery C) :
    profileDistortion sigma p = 1 + 2 * lambda sigma p := by
  apply le_antisymm
  · exact profileDistortion_le_one_add_two_lambda sigma p
  · exact one_add_two_lambda_le_profileDistortion hcard sigma p

/-- The unconditional fixed-profile interface used by the rest of the
formalization. -/
theorem characterizationAt_of_two_le_card
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hcard : 2 ≤ Fintype.card C) (sigma : Profile V C) :
    CharacterizationAt sigma := by
  intro p
  exact profileDistortion_eq_one_add_two_lambda hcard sigma p

/-! ## Singleton candidate boundary -/

/-- A singleton candidate type admits no vector whose minimum is zero and
maximum is one. -/
@[reducible]
def normalizedVectorIsEmptyOfSubsingleton [Subsingleton C] :
    IsEmpty (NormalizedVector C) where
  false x := by
    obtain ⟨zeroCandidate, hzero⟩ := x.exists_zero
    obtain ⟨oneCandidate, hone⟩ := x.exists_one
    have heq : oneCandidate = zeroCandidate := Subsingleton.elim _ _
    rw [heq, hzero] at hone
    norm_num at hone

theorem lambda_eq_zero_of_subsingleton
    [Fintype V] [Fintype C] [Nonempty C] [Subsingleton C]
    (sigma : Profile V C) (p : Lottery C) :
    lambda sigma p = 0 := by
  letI : IsEmpty (NormalizedVector C) := normalizedVectorIsEmptyOfSubsingleton
  simp [lambda]

/-- With a singleton candidate type, lottery cost and optimal cost coincide
for every consistent pseudometric, including the zero-cost case. -/
theorem lotterySocialCost_eq_optimal_of_subsingleton
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] [Subsingleton C]
    (d : ConsistentPseudoMetric sigma) (p : Lottery C) :
    lotterySocialCost d p = optimalSocialCost d := by
  let candidate : C := Classical.choice inferInstance
  have hcandidate : candidateSocialCost d = fun _ ↦ candidateSocialCost d candidate := by
    funext c
    rw [Subsingleton.elim c candidate]
  have hlott : lotterySocialCost d p = candidateSocialCost d candidate := by
    unfold lotterySocialCost
    rw [hcandidate]
    exact Lottery.expectation_const p _
  obtain ⟨optimal, hoptimal⟩ := exists_optimalCandidate d
  rw [hlott, ← hoptimal, Subsingleton.elim candidate optimal]

theorem distortionRatio_le_one_of_subsingleton
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] [Subsingleton C]
    (d : ConsistentPseudoMetric sigma) (p : Lottery C) :
    distortionRatio d p ≤ 1 := by
  have hcost := lotterySocialCost_eq_optimal_of_subsingleton d p
  by_cases hoptZero : optimalSocialCost d = 0
  · rw [distortionRatio, hcost, hoptZero]
    simp [extendedRatio]
  · have hoptPos : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptZero)
    rw [distortionRatio, hcost, extendedRatio_of_pos_denominator hoptPos,
      div_self hoptZero]
    norm_num

theorem profileDistortion_eq_one_of_subsingleton
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] [Subsingleton C]
    (sigma : Profile V C) (p : Lottery C) :
    profileDistortion sigma p = 1 := by
  apply le_antisymm
  · exact iSup_le fun d ↦ distortionRatio_le_one_of_subsingleton d p
  · exact one_le_profileDistortion sigma p

theorem characterizationAt_of_subsingleton
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] [Subsingleton C]
    (sigma : Profile V C) : CharacterizationAt sigma := by
  intro p
  rw [profileDistortion_eq_one_of_subsingleton,
    lambda_eq_zero_of_subsingleton]
  norm_num

/-- Unconditional biased-metric characterization for every finite nonempty
candidate type.  The two-candidate-or-more theorem and the singleton convention
are combined here, so downstream code no longer needs a characterization
argument. -/
theorem characterizationAt
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) : CharacterizationAt sigma := by
  by_cases hcard : Fintype.card C = 1
  · letI : Subsingleton C :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact characterizationAt_of_subsingleton sigma
  · have htwo : 2 ≤ Fintype.card C := by
      have hpos : 0 < Fintype.card C := Fintype.card_pos
      omega
    exact characterizationAt_of_two_le_card htwo sigma

/-- Unconditional arbitrary-parameter form of the characterization.  Its
type is the exact source-translation statement: a distortion bound
`1 + 2Λ` is equivalent to all inequalities
`L_σ(p;x) ≤ Λ R_σ(x)`. -/
theorem characterizationAt_arbitraryParameter
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    profileDistortion sigma p ≤ ENNReal.ofReal (1 + 2 * Λ) ↔
      ∀ x : NormalizedVector C,
        biasedNumerator sigma p x ≤ Λ * biasedDenominator sigma x := by
  exact profileDistortion_le_one_add_two_iff_crossMultiplication
    (characterizationAt sigma) p Λ hΛ

/-- Universe-polymorphic uniform form used to discharge
`Gibbs.UniformCharacterizationHypothesis`. -/
theorem uniformCharacterization (C : Type v) :
    ∀ {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C],
      ∀ sigma : Profile V C, CharacterizationAt sigma := by
  intro V _ _ _ _ sigma
  exact characterizationAt sigma

end

end MetricVoting.BiasedMetric


