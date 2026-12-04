-- Prove2me | Definitions.hex_cc.hex_a7.Def_MetricVoting_Upstream_TwoHopMetric
-- name    : MetricVoting_Upstream_TwoHopMetric
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:09:40.088835+00:00
-- url     : https://prove2.me/theorems/cca72f74-7f30-55b9-803b-00d84a4d6567
-- title:
--   Two-hop metric comparison
-- statement:
--   This file proves the two-edge social-cost comparison used after quasi-kernel
--   pruning.  The proof is the two-hop specialization of CRTW25, Corollary 4.4.
--   It is written as a finite-average charging argument: the cutoff of the target
--   candidate is charged to the reverse edge of the three-candidate cycle, while
--   the two forward edges are simultaneously paid for by the voter gap.

import Definitions.hex_61.hex_53.Def_MetricVoting_Upstream_PairwiseMetric
import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof

/-!
# Two-hop metric comparison

This file proves the two-edge social-cost comparison used after quasi-kernel
pruning.  The proof is the two-hop specialization of CRTW25, Corollary 4.4.
It is written as a finite-average charging argument: the cutoff of the target
candidate is charged to the reverse edge of the three-candidate cycle, while
the two forward edges are simultaneously paid for by the voter gap.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal
open MetricVoting.BiasedMetric

noncomputable section

universe u v

private theorem finiteAverage_le_of_forall
    {V : Type u} [Fintype V] [Nonempty V]
    {f g : V → ℝ} (h : ∀ voter, f voter ≤ g voter) :
    finiteAverage f ≤ finiteAverage g := by
  unfold finiteAverage
  have hsum : (∑ voter : V, f voter) ≤ ∑ voter : V, g voter :=
    Finset.sum_le_sum fun voter _ ↦ h voter
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-- Three strict comparisons forming a directed cycle cannot all hold for one
voter. -/
private theorem pairwiseVote_cycle_le_two
    {V : Type u} {C : Type v} (sigma : Profile V C)
    (voter : V) (o j k : C) :
    pairwiseVote sigma voter o j + pairwiseVote sigma voter j k +
        pairwiseVote sigma voter k o ≤ 2 := by
  by_cases hoj : Profile.RanksAbove sigma voter o j
  · by_cases hjk : Profile.RanksAbove sigma voter j k
    · have hnko : ¬Profile.RanksAbove sigma voter k o :=
        Preference.ranksAbove_asymm (sigma voter)
          (Preference.ranksAbove_trans (sigma voter) hoj hjk)
      norm_num [pairwiseVote, hoj, hjk, hnko]
    · by_cases hko : Profile.RanksAbove sigma voter k o <;>
        norm_num [pairwiseVote, hoj, hjk, hko]
  · by_cases hjk : Profile.RanksAbove sigma voter j k <;>
      by_cases hko : Profile.RanksAbove sigma voter k o <;>
        norm_num [pairwiseVote, hoj, hjk, hko]

/-- Aggregate form of the preceding cycle inequality. -/
theorem pairwiseFraction_cycle_le_two
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    (sigma : Profile V C) (o j k : C)
    (hoj : o ≠ j) (hjk : j ≠ k) (hko : k ≠ o) :
    pairwiseFraction sigma o j + pairwiseFraction sigma j k +
        pairwiseFraction sigma k o ≤ 2 := by
  rw [pairwiseFraction, if_neg hoj, pairwiseFraction, if_neg hjk,
    pairwiseFraction, if_neg hko]
  calc
    finiteAverage (pairwiseVote sigma · o j) +
          finiteAverage (pairwiseVote sigma · j k) +
          finiteAverage (pairwiseVote sigma · k o) =
        finiteAverage (fun voter ↦
          pairwiseVote sigma voter o j + pairwiseVote sigma voter j k +
            pairwiseVote sigma voter k o) := by
      unfold finiteAverage
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    _ ≤ finiteAverage (fun _ : V ↦ (2 : ℝ)) :=
      finiteAverage_le_of_forall fun voter ↦
        pairwiseVote_cycle_le_two sigma voter o j k
    _ = 2 := by
      unfold finiteAverage
      simp [Fintype.card_ne_zero]

/-- The reverse edge of the cycle is bounded by either forward edge after
choosing `lambda = 2 / theta - 2`. -/
private theorem reverseFraction_le_twoHopCoefficient_mul
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    (sigma : Profile V C) (o j k : C) (theta : ℝ)
    (htheta : 0 < theta) (htheta_one : theta ≤ 1)
    (hoj : o ≠ j) (hjk : j ≠ k) (hko : k ≠ o)
    (hjkVote : theta ≤ pairwiseFraction sigma j k)
    (hkoVote : theta ≤ pairwiseFraction sigma k o) :
    pairwiseFraction sigma o j ≤
        (2 / theta - 2) * pairwiseFraction sigma k o ∧
      pairwiseFraction sigma o j ≤
        (2 / theta - 2) * pairwiseFraction sigma j k := by
  have hcycle := pairwiseFraction_cycle_le_two sigma o j k hoj hjk hko
  have hlambda : 0 ≤ 2 / theta - 2 := by
    have htwo : (2 : ℝ) ≤ 2 / theta :=
      (le_div_iff₀ htheta).2 (by nlinarith)
    linarith
  have hreverse :
      pairwiseFraction sigma o j ≤ 2 - 2 * theta := by
    linarith
  have hidentity : 2 - 2 * theta = (2 / theta - 2) * theta := by
    field_simp [htheta.ne']
  rw [hidentity] at hreverse
  exact ⟨
    hreverse.trans
      (mul_le_mul_of_nonneg_left hkoVote hlambda),
    hreverse.trans
      (mul_le_mul_of_nonneg_left hjkVote hlambda)⟩

/-- If `o` is the zero coordinate, the average cutoff of `j` is bounded by
the two-hop coefficient times the biased denominator. -/
private theorem candidateCutoffAverage_le_twoHopCoefficient_mul_denominator
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (o j k : C)
    (theta : ℝ) (htheta : 0 < theta) (htheta_one : theta ≤ 1)
    (hoj : o ≠ j) (hjk : j ≠ k) (hko : k ≠ o)
    (hxo : x o = 0)
    (hjkVote : theta ≤ pairwiseFraction sigma j k)
    (hkoVote : theta ≤ pairwiseFraction sigma k o) :
    candidateCutoffAverage sigma x j ≤
      (2 / theta - 2) * biasedDenominator sigma x := by
  let t : ℝ := x k
  let delta : ℝ := max (x j - x k) 0
  let lambda : ℝ := 2 / theta - 2
  have ht : 0 ≤ t := x.nonnegative k
  have hdelta : 0 ≤ delta := le_max_right _ _
  have hlambda : 0 ≤ lambda := by
    dsimp [lambda]
    have htwo : (2 : ℝ) ≤ 2 / theta :=
      (le_div_iff₀ htheta).2 (by nlinarith)
    linarith
  have hxj_le : x j ≤ t + delta := by
    dsimp [t, delta]
    linarith [le_max_left (x j - x k) 0]
  have hcutoffPointwise : ∀ voter : V,
      ellCutoff sigma x voter j ≤
        (t + delta) * pairwiseVote sigma voter o j := by
    intro voter
    by_cases hrank : Profile.RanksAbove sigma voter o j
    · rw [pairwiseVote, if_pos hrank, mul_one]
      exact (ellCutoff_le_coordinate sigma x voter j).trans hxj_le
    · have hobad : o ∈ badCandidates sigma voter j :=
        (mem_badCandidates_iff sigma voter j o).2 hrank
      have hcutZero : ellCutoff sigma x voter j = 0 := by
        apply le_antisymm
        · exact (Finset.inf'_le x hobad).trans_eq hxo
        · exact ellCutoff_nonnegative sigma x voter j
      simp [pairwiseVote, hrank, hcutZero]
  have hcutoffAverage :
      candidateCutoffAverage sigma x j ≤
        (t + delta) * pairwiseFraction sigma o j := by
    rw [pairwiseFraction, if_neg hoj]
    unfold candidateCutoffAverage
    calc
      finiteAverage (fun voter ↦ ellCutoff sigma x voter j) ≤
          finiteAverage (fun voter ↦
            (t + delta) * pairwiseVote sigma voter o j) :=
        finiteAverage_le_of_forall hcutoffPointwise
      _ = (t + delta) *
          finiteAverage (pairwiseVote sigma · o j) := by
        unfold finiteAverage
        rw [← Finset.mul_sum]
        ring
  have hgapPointwise : ∀ voter : V,
      t * pairwiseVote sigma voter k o +
          delta * pairwiseVote sigma voter j k ≤
        voterGap sigma x voter := by
    intro voter
    by_cases hkoRank : Profile.RanksAbove sigma voter k o
    · have hgapKO := pairGap_le_voterGap sigma x voter k o
      have htGap : t ≤ voterGap sigma x voter := by
        simpa [t, pairGap, hkoRank, hxo, max_eq_left ht] using hgapKO
      by_cases hjkRank : Profile.RanksAbove sigma voter j k
      · have hjoRank : Profile.RanksAbove sigma voter j o :=
          Preference.ranksAbove_trans (sigma voter) hjkRank hkoRank
        have hgapJO := pairGap_le_voterGap sigma x voter j o
        have hxjGap : x j ≤ voterGap sigma x voter := by
          simpa [pairGap, hjoRank, hxo, max_eq_left (x.nonnegative j)] using hgapJO
        simp only [pairwiseVote, if_pos hkoRank, if_pos hjkRank, mul_one]
        dsimp [delta]
        by_cases hxt : x j ≤ t
        · rw [max_eq_right (sub_nonpos.mpr hxt), add_zero]
          exact htGap
        · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hxt))]
          linarith
      · simp only [pairwiseVote, if_pos hkoRank, if_neg hjkRank, mul_one,
          mul_zero, add_zero]
        exact htGap
    · by_cases hjkRank : Profile.RanksAbove sigma voter j k
      · have hgapJK := pairGap_le_voterGap sigma x voter j k
        simp only [pairwiseVote, if_neg hkoRank, if_pos hjkRank, mul_zero,
          zero_add, mul_one]
        simpa [delta, pairGap, hjkRank] using hgapJK
      · simp only [pairwiseVote, if_neg hkoRank, if_neg hjkRank, mul_zero,
          zero_add]
        exact voterGap_nonnegative sigma x voter
  have hgapAverage :
      t * pairwiseFraction sigma k o +
          delta * pairwiseFraction sigma j k ≤
        biasedDenominator sigma x := by
    rw [pairwiseFraction, if_neg hko, pairwiseFraction, if_neg hjk,
      biasedDenominator_eq_finiteAverage_voterGap]
    calc
      t * finiteAverage (pairwiseVote sigma · k o) +
          delta * finiteAverage (pairwiseVote sigma · j k) =
        finiteAverage (fun voter ↦
          t * pairwiseVote sigma voter k o +
            delta * pairwiseVote sigma voter j k) := by
        unfold finiteAverage
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      _ ≤ finiteAverage (voterGap sigma x) :=
        finiteAverage_le_of_forall hgapPointwise
  obtain ⟨hreverseKO, hreverseJK⟩ :=
    reverseFraction_le_twoHopCoefficient_mul sigma o j k theta
      htheta htheta_one hoj hjk hko hjkVote hkoVote
  have hweighted :
      (t + delta) * pairwiseFraction sigma o j ≤
        lambda *
          (t * pairwiseFraction sigma k o +
            delta * pairwiseFraction sigma j k) := by
    have hfirst := mul_le_mul_of_nonneg_left hreverseKO ht
    have hsecond := mul_le_mul_of_nonneg_left hreverseJK hdelta
    dsimp [lambda]
    nlinarith
  calc
    candidateCutoffAverage sigma x j ≤
        (t + delta) * pairwiseFraction sigma o j := hcutoffAverage
    _ ≤ lambda *
        (t * pairwiseFraction sigma k o +
          delta * pairwiseFraction sigma j k) := hweighted
    _ ≤ lambda * biasedDenominator sigma x :=
      mul_le_mul_of_nonneg_left hgapAverage hlambda
    _ = (2 / theta - 2) * biasedDenominator sigma x := rfl

/-- CRTW25/Cai et al. two-hop social-cost estimate.  The reference candidate
`o` need not already be known to be optimal. -/
theorem twoHop_socialCost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (j k o : C) (theta : ℝ)
    (htheta : 0 < theta) (htheta_one : theta ≤ 1)
    (hjkVote : theta ≤ pairwiseFraction sigma j k)
    (hkoVote : theta ≤ pairwiseFraction sigma k o) :
    candidateSocialCost d j ≤
      (4 / theta - 3) * candidateSocialCost d o := by
  have hcoefficient : 1 ≤ 4 / theta - 3 := by
    have hfour : (4 : ℝ) ≤ 4 / theta :=
      (le_div_iff₀ htheta).2 (by nlinarith)
    linarith
  by_cases hjo : j = o
  · subst o
    exact le_mul_of_one_le_left (candidateSocialCost_nonneg d j) hcoefficient
  by_cases hjk : j = k
  · subst k
    have honeHop := oneHop_socialCost_le d j o theta htheta htheta_one hkoVote
    have hfactor : 2 / theta - 1 ≤ 4 / theta - 3 := by
      have htwo : (2 : ℝ) ≤ 2 / theta :=
        (le_div_iff₀ htheta).2 (by nlinarith)
      have hsplit : 4 / theta = 2 / theta + 2 / theta := by ring
      rw [hsplit]
      linarith
    exact honeHop.trans
      (mul_le_mul_of_nonneg_right hfactor (candidateSocialCost_nonneg d o))
  by_cases hko : k = o
  · subst o
    have honeHop := oneHop_socialCost_le d j k theta htheta htheta_one hjkVote
    have hfactor : 2 / theta - 1 ≤ 4 / theta - 3 := by
      have htwo : (2 : ℝ) ≤ 2 / theta :=
        (le_div_iff₀ htheta).2 (by nlinarith)
      have hsplit : 4 / theta = 2 / theta + 2 / theta := by ring
      rw [hsplit]
      linarith
    exact honeHop.trans
      (mul_le_mul_of_nonneg_right hfactor (candidateSocialCost_nonneg d k))
  have hoj : o ≠ j := Ne.symm hjo
  by_cases hradiusZero : candidateRadius d o = 0
  · rw [candidateSocialCost_eq_reference_of_radius_eq_zero
      d o j hradiusZero]
    exact le_mul_of_one_le_left (candidateSocialCost_nonneg d o) hcoefficient
  · have hradius : 0 < candidateRadius d o :=
      lt_of_le_of_ne (candidateRadius_nonnegative d o) (Ne.symm hradiusZero)
    let x := normalizedDistanceVector d o hradius
    have hxo : x o = 0 := by simp [x]
    have hcutoff :=
      candidateCutoffAverage_le_twoHopCoefficient_mul_denominator
        sigma x o j k theta htheta htheta_one hoj hjk hko hxo hjkVote hkoVote
    have hlambda : 0 ≤ 2 / theta - 2 := by
      have htwo : (2 : ℝ) ≤ 2 / theta :=
        (le_div_iff₀ htheta).2 (by nlinarith)
      linarith
    have hcostExcess :=
      candidateSocialCost_sub_reference_le_scaled_cutoffAverage
        d o hradius j
    have hdenominator :=
      radius_mul_biasedDenominator_le_two_candidateSocialCost
        d o hradius
    have hscaledCutoff :
        candidateRadius d o * candidateCutoffAverage sigma x j ≤
          2 * (2 / theta - 2) * candidateSocialCost d o := by
      calc
        candidateRadius d o * candidateCutoffAverage sigma x j ≤
            candidateRadius d o *
              ((2 / theta - 2) * biasedDenominator sigma x) :=
          mul_le_mul_of_nonneg_left hcutoff hradius.le
        _ = (2 / theta - 2) *
            (candidateRadius d o * biasedDenominator sigma x) := by ring
        _ ≤ (2 / theta - 2) * (2 * candidateSocialCost d o) :=
          mul_le_mul_of_nonneg_left hdenominator hlambda
        _ = 2 * (2 / theta - 2) * candidateSocialCost d o := by ring
    have hcost :
        candidateSocialCost d j ≤
          (1 + 2 * (2 / theta - 2)) * candidateSocialCost d o := by
      have := hcostExcess.trans hscaledCutoff
      linarith
    have hfactor : 1 + 2 * (2 / theta - 2) = 4 / theta - 3 := by
      field_simp [htheta.ne']
      ring
    rw [hfactor] at hcost
    exact hcost

end

end MetricVoting.Upstream


