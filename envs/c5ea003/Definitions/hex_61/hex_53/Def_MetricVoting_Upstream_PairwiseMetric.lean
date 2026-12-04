-- Prove2me | Definitions.hex_61.hex_53.Def_MetricVoting_Upstream_PairwiseMetric
-- name    : MetricVoting_Upstream_PairwiseMetric
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:43:09.846515+00:00
-- url     : https://prove2.me/theorems/615331b0-eca1-5f0e-ae63-2b6c02735564
-- title:
--   Pairwise support and metric social cost
-- statement:
--   These are the one-hop estimates used by the pruning part of the
--   bounded-randomness construction.  They are proved directly from ordinal
--   consistency and the triangle inequality.

import Definitions.hex_52.hex_cd.Def_MetricVoting_Upstream_FiniteGame
import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Pairwise support and metric social cost

These are the one-hop estimates used by the pruning part of the
bounded-randomness construction.  They are proved directly from ordinal
consistency and the triangle inequality.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

theorem pairwiseFraction_eq_sum_pairwiseVote_div
    {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (j o : C) (hjo : j ≠ o) :
    pairwiseFraction sigma j o =
      (∑ voter : V, pairwiseVote sigma voter j o) /
        (Fintype.card V : Real) := by
  rw [pairwiseFraction, if_neg hjo]
  rfl

/-- A voter supporting `j` against `o` pays enough cost at `o` to cover half
the candidate distance. -/
theorem pairwiseVote_mul_candidateDistance_le_two_voterCost
    {V : Type u} {C : Type v} {sigma : Profile V C}
    (d : ConsistentPseudoMetric sigma) (voter : V) (j o : C) :
    pairwiseVote sigma voter j o * d.candidateDistance j o ≤
      2 * d.voterCandidateDistance voter o := by
  by_cases hrank : Profile.RanksAbove sigma voter j o
  · rw [pairwiseVote, if_pos hrank, one_mul]
    calc
      d.candidateDistance j o ≤
          d.distance (Sum.inr j) (Sum.inl voter) +
            d.voterCandidateDistance voter o :=
        d.distance_triangle _ _ _
      _ = d.voterCandidateDistance voter j +
            d.voterCandidateDistance voter o := by
        rw [d.distance_comm (Sum.inr j) (Sum.inl voter)]
        rfl
      _ ≤ d.voterCandidateDistance voter o +
            d.voterCandidateDistance voter o :=
        add_le_add (d.ordinal_consistency hrank) le_rfl
      _ = 2 * d.voterCandidateDistance voter o := by ring
  · rw [pairwiseVote, if_neg hrank, zero_mul]
    exact mul_nonneg (by norm_num)
      (d.voterCandidateDistance_nonneg voter o)

/-- Sum form of the supporter distance estimate. -/
theorem sum_pairwiseVote_mul_candidateDistance_le_two_sum_voterCost
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] (d : ConsistentPseudoMetric sigma) (j o : C) :
    (∑ voter : V, pairwiseVote sigma voter j o) *
        d.candidateDistance j o ≤
      2 * ∑ voter : V, d.voterCandidateDistance voter o := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun voter _ ↦
    pairwiseVote_mul_candidateDistance_le_two_voterCost d voter j o

/-- If a positive fraction `theta` of voters ranks `j` above `o`, then the
candidate distance is at most `(2 / theta) * SC(o)`. -/
theorem oneHop_candidateDistance_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric sigma) (j o : C) (theta : Real)
    (htheta : 0 < theta)
    (hvote : theta ≤ pairwiseFraction sigma j o) :
    d.candidateDistance j o ≤
      (2 / theta) * candidateSocialCost d o := by
  by_cases hjo : j = o
  · subst o
    rw [d.candidateDistance_self]
    exact mul_nonneg (div_nonneg (by norm_num) htheta.le)
      (candidateSocialCost_nonneg d j)
  · have hn : (0 : Real) < Fintype.card V := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
    have hdistance :=
      sum_pairwiseVote_mul_candidateDistance_le_two_sum_voterCost d j o
    have hsupport :
        theta * (Fintype.card V : Real) ≤
          ∑ voter : V, pairwiseVote sigma voter j o := by
      rw [pairwiseFraction_eq_sum_pairwiseVote_div sigma j o hjo] at hvote
      exact (le_div_iff₀ hn).mp hvote
    have hcandidate : 0 ≤ d.candidateDistance j o :=
      d.candidateDistance_nonneg j o
    have hscaled :
        theta * (Fintype.card V : Real) * d.candidateDistance j o ≤
          2 * ∑ voter : V, d.voterCandidateDistance voter o := by
      exact (mul_le_mul_of_nonneg_right hsupport hcandidate).trans hdistance
    unfold candidateSocialCost
    have hthetaN : 0 < theta * (Fintype.card V : Real) :=
      mul_pos htheta hn
    calc
      d.candidateDistance j o ≤
          (2 * ∑ voter : V, d.voterCandidateDistance voter o) /
            (theta * (Fintype.card V : Real)) :=
        (le_div_iff₀ hthetaN).2 (by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hscaled)
      _ = (2 / theta) *
          ((∑ voter : V, d.voterCandidateDistance voter o) /
            (Fintype.card V : Real)) := by
        field_simp [ne_of_gt htheta, ne_of_gt hn]

/-- Pointwise cost comparison, charging the candidate distance only to voters
who do not support `j` against `o`. -/
theorem voterCost_le_add_one_sub_pairwiseVote_mul_candidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    (d : ConsistentPseudoMetric sigma) (voter : V) (j o : C) :
    d.voterCandidateDistance voter j ≤
      d.voterCandidateDistance voter o +
        (1 - pairwiseVote sigma voter j o) *
          d.candidateDistance j o := by
  by_cases hrank : Profile.RanksAbove sigma voter j o
  · rw [pairwiseVote, if_pos hrank, sub_self, zero_mul, add_zero]
    exact d.ordinal_consistency hrank
  · rw [pairwiseVote, if_neg hrank, sub_zero, one_mul]
    calc
      d.voterCandidateDistance voter j ≤
          d.voterCandidateDistance voter o +
            d.candidateDistance o j :=
        d.distance_triangle _ _ _
      _ = d.voterCandidateDistance voter o +
            d.candidateDistance j o := by
        rw [d.candidateDistance_comm]

/-- Unnormalized one-hop cost comparison. -/
theorem sum_voterCost_le_add_nonSupport_mul_candidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] (d : ConsistentPseudoMetric sigma) (j o : C) :
    (∑ voter : V, d.voterCandidateDistance voter j) ≤
      (∑ voter : V, d.voterCandidateDistance voter o) +
        ((Fintype.card V : Real) -
          ∑ voter : V, pairwiseVote sigma voter j o) *
            d.candidateDistance j o := by
  calc
    (∑ voter : V, d.voterCandidateDistance voter j) ≤
        ∑ voter : V,
          (d.voterCandidateDistance voter o +
            (1 - pairwiseVote sigma voter j o) *
              d.candidateDistance j o) :=
      Finset.sum_le_sum fun voter _ ↦
        voterCost_le_add_one_sub_pairwiseVote_mul_candidateDistance
          d voter j o
    _ = (∑ voter : V, d.voterCandidateDistance voter o) +
        ((Fintype.card V : Real) -
          ∑ voter : V, pairwiseVote sigma voter j o) *
            d.candidateDistance j o := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib]
      simp

/-- Averaged one-hop comparison before applying the supporter distance
estimate. -/
theorem candidateSocialCost_le_add_one_sub_pairwise_mul_distance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V]
    (d : ConsistentPseudoMetric sigma) (j o : C) (hjo : j ≠ o) :
    candidateSocialCost d j ≤ candidateSocialCost d o +
      (1 - pairwiseFraction sigma j o) * d.candidateDistance j o := by
  have hn : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hraw :=
    sum_voterCost_le_add_nonSupport_mul_candidateDistance d j o
  have hsum :
      (∑ voter : V, pairwiseVote sigma voter j o) =
        pairwiseFraction sigma j o * (Fintype.card V : Real) := by
    rw [pairwiseFraction_eq_sum_pairwiseVote_div sigma j o hjo]
    field_simp [ne_of_gt hn]
  rw [hsum] at hraw
  unfold candidateSocialCost
  calc
    (∑ voter : V, d.voterCandidateDistance voter j) /
          (Fintype.card V : Real) ≤
        ((∑ voter : V, d.voterCandidateDistance voter o) +
          ((Fintype.card V : Real) -
            pairwiseFraction sigma j o * (Fintype.card V : Real)) *
              d.candidateDistance j o) /
            (Fintype.card V : Real) :=
      (div_le_div_iff_of_pos_right hn).2 hraw
    _ = (∑ voter : V, d.voterCandidateDistance voter o) /
          (Fintype.card V : Real) +
        (1 - pairwiseFraction sigma j o) *
          d.candidateDistance j o := by
      field_simp [ne_of_gt hn]

/-- Cai et al.'s one-hop social-cost estimate. -/
theorem oneHop_socialCost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric sigma) (j o : C) (theta : Real)
    (htheta : 0 < theta) (htheta_one : theta ≤ 1)
    (hvote : theta ≤ pairwiseFraction sigma j o) :
    candidateSocialCost d j ≤
      (2 / theta - 1) * candidateSocialCost d o := by
  by_cases hjo : j = o
  · subst o
    have htwo : (2 : Real) ≤ 2 / theta := by
      exact (le_div_iff₀ htheta).2 (by nlinarith)
    have hcoefficient : 1 ≤ 2 / theta - 1 := by linarith
    exact le_mul_of_one_le_left (candidateSocialCost_nonneg d j) hcoefficient
  · have hbase :=
      candidateSocialCost_le_add_one_sub_pairwise_mul_distance d j o hjo
    have hfrac_one := pairwiseFraction_le_one sigma j o
    have hdist := oneHop_candidateDistance_le d j o theta htheta hvote
    have hdistance_nonneg := d.candidateDistance_nonneg j o
    have hcost_nonneg := candidateSocialCost_nonneg d o
    have hone_sub_frac : 0 ≤ 1 - pairwiseFraction sigma j o := by linarith
    have hone_sub_theta : 0 ≤ 1 - theta := by linarith
    calc
      candidateSocialCost d j ≤
          candidateSocialCost d o +
            (1 - pairwiseFraction sigma j o) *
              d.candidateDistance j o := hbase
      _ ≤ candidateSocialCost d o +
            (1 - theta) * d.candidateDistance j o := by
        gcongr
      _ ≤ candidateSocialCost d o +
            (1 - theta) *
              ((2 / theta) * candidateSocialCost d o) := by
        gcongr
      _ = (2 / theta - 1) * candidateSocialCost d o := by
        field_simp [ne_of_gt htheta]
        ring

end

end MetricVoting.Upstream


