-- Prove2me | Definitions.hex_ec.hex_00.Def_MetricVoting_Upstream_PrunedStable
-- name    : MetricVoting_Upstream_PrunedStable
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:38:49.954519+00:00
-- url     : https://prove2.me/theorems/ec00a92b-31d1-508d-ae97-70fc3e216c73
-- title:
--   Quasi-kernel pruning with a representative Stable list
-- statement:
--   This file combines candidate-subtype restriction, the regular-profile Stable
--   bound, and the one-hop and two-hop metric estimates.  It proves both component bounds
--   used by the final bounded-randomness mixture.

import Definitions.hex_a7.hex_98.Def_MetricVoting_Upstream_CandidateRestriction
import Definitions.hex_df.hex_2c.Def_MetricVoting_Upstream_RegularStable
import Definitions.hex_cc.hex_a7.Def_MetricVoting_Upstream_TwoHopMetric
import Definitions.hex_42.hex_93.Def_MetricVoting_Upstream_Mixing

/-!
# Quasi-kernel pruning with a representative Stable list

This file combines candidate-subtype restriction, the regular-profile Stable
bound, and the one-hop and two-hop metric estimates.  It proves both component bounds
used by the final bounded-randomness mixture.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- The source's fixed strong-consistency radius parameter at `k = 11`. -/
def boundedStableAlpha : Real := boundedRandomnessL / 24

/-- A metric-level consequence of strong biased-metric consistency.  It is
stated with `2 * alpha * OPT`, which is the bound obtained from
`radius * R ≤ 2 * OPT`. -/
def IsStronglyConsistentMetric
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (alpha theta : Real) : Prop :=
  ∃ o : C, candidateSocialCost d o = optimalSocialCost d ∧
    ∀ a b : C, theta ≤ pairwiseFraction sigma a b →
      d.candidateDistance o a - d.candidateDistance o b ≤
        2 * alpha * candidateSocialCost d o

theorem boundedStableAlpha_nonneg : 0 ≤ boundedStableAlpha := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableAlpha
  norm_num at hL ⊢
  linarith

theorem boundedStableFactor_nonneg :
    0 ≤ 3 - boundedRandomnessL + boundedRandomnessL ^ 2 := by
  have hL := boundedRandomnessL_mem
  norm_num at hL ⊢
  nlinarith [sq_nonneg boundedRandomnessL]

theorem boundedStableFactor_le_three :
    3 - boundedRandomnessL + boundedRandomnessL ^ 2 ≤ 3 := by
  have hL := boundedRandomnessL_mem
  norm_num at hL ⊢
  nlinarith [mul_nonneg (show 0 ≤ boundedRandomnessL by linarith)
    (show 0 ≤ 1 - boundedRandomnessL by linarith)]

theorem boundedStable_hopFactor_nonneg :
    0 ≤ 4 / boundedStableTheta - 3 := by
  have htheta := boundedStableTheta_le_one
  have htheta0 := boundedStableTheta_pos
  have hfour : (4 : Real) ≤ 4 / boundedStableTheta :=
    (le_div_iff₀ htheta0).2 (by nlinarith)
  linarith

theorem one_le_boundedStable_hopFactor :
    1 ≤ 4 / boundedStableTheta - 3 := by
  have htheta := boundedStableTheta_le_one
  have htheta0 := boundedStableTheta_pos
  have hfour : (4 : Real) ≤ 4 / boundedStableTheta :=
    (le_div_iff₀ htheta0).2 (by nlinarith)
  linarith

theorem boundedStable_oneHopFactor_le_hopFactor :
    2 / boundedStableTheta - 1 ≤ 4 / boundedStableTheta - 3 := by
  have htheta := boundedStableTheta_le_one
  have htheta0 := boundedStableTheta_pos
  have htwo : (2 : Real) ≤ 2 / boundedStableTheta :=
    (le_div_iff₀ htheta0).2 (by nlinarith)
  have hsplit : 4 / boundedStableTheta =
      2 / boundedStableTheta + 2 / boundedStableTheta := by ring
  rw [hsplit]
  linarith

theorem boundedStable_hopFactor_le_five :
    4 / boundedStableTheta - 3 ≤ 5 := by
  have hL := boundedRandomnessL_mem
  have htheta0 := boundedStableTheta_pos
  have hhalf : (1 : Real) / 2 ≤ boundedStableTheta := by
    unfold boundedStableTheta
    norm_num at hL ⊢
    linarith
  have hdiv : 4 / boundedStableTheta ≤ (8 : Real) := by
    exact (div_le_iff₀ htheta0).2 (by nlinarith)
  linarith

/-- The universal pruned component is bounded by `15`. -/
theorem boundedStable_universal_product_le_fifteen :
    (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        (4 / boundedStableTheta - 3) ≤ 15 := by
  exact (mul_le_mul boundedStableFactor_le_three
    boundedStable_hopFactor_le_five boundedStable_hopFactor_nonneg
    (by norm_num)).trans_eq (by norm_num)

/-- The strong-consistency pruned component has exactly the conservative
factor used in the mixing calculation. -/
theorem boundedStable_strong_product_le :
    (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        (1 + 4 * boundedStableAlpha) ≤ strongPrunedBound := by
  have halpha := boundedStableAlpha_nonneg
  have hmul :
      4 * boundedStableAlpha *
          (3 - boundedRandomnessL + boundedRandomnessL ^ 2) ≤
        4 * boundedStableAlpha * 3 :=
    mul_le_mul_of_nonneg_left boundedStableFactor_le_three (by positivity)
  calc
    (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
          (1 + 4 * boundedStableAlpha) =
        (3 - boundedRandomnessL + boundedRandomnessL ^ 2) +
          4 * boundedStableAlpha *
            (3 - boundedRandomnessL + boundedRandomnessL ^ 2) := by ring
    _ ≤ (3 - boundedRandomnessL + boundedRandomnessL ^ 2) +
        4 * boundedStableAlpha * 3 := add_le_add le_rfl hmul
    _ = strongPrunedBound := by
      unfold boundedStableAlpha strongPrunedBound boundedRandomnessC
      ring

/-- Candidate social cost changes by at most the candidate-candidate
distance. -/
theorem candidateSocialCost_le_add_candidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V]
    (d : ConsistentPseudoMetric sigma) (a b : C) :
    candidateSocialCost d a ≤
      candidateSocialCost d b + d.candidateDistance b a := by
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  unfold candidateSocialCost
  calc
    (∑ voter : V, d.voterCandidateDistance voter a) /
          (Fintype.card V : Real) ≤
        (∑ voter : V,
          (d.voterCandidateDistance voter b + d.candidateDistance b a)) /
            (Fintype.card V : Real) := by
      apply div_le_div_of_nonneg_right _ hcard.le
      exact Finset.sum_le_sum fun voter _ ↦ d.distance_triangle _ _ _
    _ = (∑ voter : V, d.voterCandidateDistance voter b) /
          (Fintype.card V : Real) + d.candidateDistance b a := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard.ne']

/-- The regular-profile theorem, transported from the retained candidate
subtype back to the ambient election. -/
theorem prunedStable_cost_le_candidate
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (S : Finset C) (hSnonempty : S.Nonempty)
    (hregular : IsThetaRegularOn sigma boundedStableTheta S)
    {K : Nat} (hK : 0 < K) (L : KList K {c : C // c ∈ S})
    (hp : IsRepresentativeApproxStable
      (restrictProfile sigma S) 11 (1 / 11) (L.toLottery hK))
    (d : ConsistentPseudoMetric sigma) (j : C) (hj : j ∈ S) :
    lotterySocialCost d ((includeList L).toLottery hK) ≤
      (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        candidateSocialCost d j := by
  letI : Nonempty {c : C // c ∈ S} :=
    ⟨⟨hSnonempty.choose, hSnonempty.choose_spec⟩⟩
  have hregular' : IsThetaRegularOn (restrictProfile sigma S)
      boundedStableTheta Finset.univ := by
    exact restrictProfile_regular sigma boundedStableTheta S hregular
  have hcost := regularStable_lotterySocialCost_le
    (restrictProfile sigma S) (L.toLottery hK) hp hregular' (restrictMetric S d)
  rw [lotterySocialCost_includeList S d L hK]
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (optimalSocialCost_le (restrictMetric S d) ⟨j, hj⟩)
    boundedStableFactor_nonneg)

/-- A quasi-kernel always contains a candidate within the two-hop social-cost
factor of an ambient optimum. -/
theorem exists_quasiKernel_candidate_cost_le_hopFactor
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (S : Finset C)
    (hS : IsQuasiKernel (thresholdEdge sigma boundedStableTheta) S)
    (d : ConsistentPseudoMetric sigma) :
    ∃ j ∈ S, candidateSocialCost d j ≤
      (4 / boundedStableTheta - 3) * optimalSocialCost d := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  rcases thresholdQuasiKernel_cases sigma boundedStableTheta S hS o with
    hoS | hone | htwo
  · refine ⟨o, hoS, ?_⟩
    rw [ho]
    exact le_mul_of_one_le_left (optimalSocialCost_nonneg d)
      one_le_boundedStable_hopFactor
  · obtain ⟨j, hjS, _hjo, hjVote⟩ := hone
    refine ⟨j, hjS, ?_⟩
    have hjcost := oneHop_socialCost_le d j o boundedStableTheta
      boundedStableTheta_pos boundedStableTheta_le_one hjVote
    rw [ho] at hjcost
    exact hjcost.trans (mul_le_mul_of_nonneg_right
      boundedStable_oneHopFactor_le_hopFactor (optimalSocialCost_nonneg d))
  · obtain ⟨j, hjS, k, _hkS, _hjk, _hko, hjkVote, hkoVote⟩ := htwo
    refine ⟨j, hjS, ?_⟩
    have hjcost := twoHop_socialCost_le d j k o boundedStableTheta
      boundedStableTheta_pos boundedStableTheta_le_one hjkVote hkoVote
    simpa [ho] using hjcost

/-- Under the metric-level strong condition, a quasi-kernel contains a
candidate within factor `1 + 4 alpha` of the optimum. -/
theorem exists_quasiKernel_candidate_cost_le_strongFactor
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (S : Finset C)
    (hS : IsQuasiKernel (thresholdEdge sigma boundedStableTheta) S)
    (d : ConsistentPseudoMetric sigma)
    (hstrong : IsStronglyConsistentMetric d boundedStableAlpha
      boundedStableTheta) :
    ∃ j ∈ S, candidateSocialCost d j ≤
      (1 + 4 * boundedStableAlpha) * optimalSocialCost d := by
  obtain ⟨o, ho, hconsistent⟩ := hstrong
  have hfactor : 1 ≤ 1 + 4 * boundedStableAlpha := by
    linarith [boundedStableAlpha_nonneg]
  rcases thresholdQuasiKernel_cases sigma boundedStableTheta S hS o with
    hoS | hone | htwo
  · refine ⟨o, hoS, ?_⟩
    rw [ho]
    exact le_mul_of_one_le_left (optimalSocialCost_nonneg d) hfactor
  · obtain ⟨j, hjS, _hjo, hjVote⟩ := hone
    refine ⟨j, hjS, ?_⟩
    have hdist := hconsistent j o hjVote
    rw [d.candidateDistance_self] at hdist
    have htriangle := candidateSocialCost_le_add_candidateDistance d j o
    rw [ho] at htriangle hdist
    have hprod : 0 ≤ boundedStableAlpha * optimalSocialCost d :=
      mul_nonneg boundedStableAlpha_nonneg (optimalSocialCost_nonneg d)
    nlinarith
  · obtain ⟨j, hjS, k, _hkS, _hjk, _hko, hjkVote, hkoVote⟩ := htwo
    refine ⟨j, hjS, ?_⟩
    have hjk := hconsistent j k hjkVote
    have hko := hconsistent k o hkoVote
    rw [d.candidateDistance_self] at hko
    have htriangle := candidateSocialCost_le_add_candidateDistance d j o
    rw [ho] at hjk hko htriangle
    have hprod : 0 ≤ boundedStableAlpha * optimalSocialCost d :=
      mul_nonneg boundedStableAlpha_nonneg (optimalSocialCost_nonneg d)
    nlinarith

/-- Universal component bound for a retained representative Stable list. -/
theorem prunedStable_universal_cost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (S : Finset C) (hSnonempty : S.Nonempty)
    (hS : IsQuasiKernel (thresholdEdge sigma boundedStableTheta) S)
    (hregular : IsThetaRegularOn sigma boundedStableTheta S)
    {K : Nat} (hK : 0 < K) (L : KList K {c : C // c ∈ S})
    (hp : IsRepresentativeApproxStable
      (restrictProfile sigma S) 11 (1 / 11) (L.toLottery hK))
    (d : ConsistentPseudoMetric sigma) :
    lotterySocialCost d ((includeList L).toLottery hK) ≤
      inconsistentPrunedBound * optimalSocialCost d := by
  obtain ⟨j, hjS, hjcost⟩ :=
    exists_quasiKernel_candidate_cost_le_hopFactor S hS d
  have hlist := prunedStable_cost_le_candidate
    S hSnonempty hregular hK L hp d j hjS
  unfold inconsistentPrunedBound
  calc
    lotterySocialCost d ((includeList L).toLottery hK) ≤
        (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
          candidateSocialCost d j := hlist
    _ ≤ (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        ((4 / boundedStableTheta - 3) * optimalSocialCost d) :=
      mul_le_mul_of_nonneg_left hjcost boundedStableFactor_nonneg
    _ = ((3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        (4 / boundedStableTheta - 3)) * optimalSocialCost d := by ring
    _ ≤ 15 * optimalSocialCost d :=
      mul_le_mul_of_nonneg_right
        boundedStable_universal_product_le_fifteen
        (optimalSocialCost_nonneg d)

/-- Strong-consistency component bound for the same retained list. -/
theorem prunedStable_strong_cost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (S : Finset C) (hSnonempty : S.Nonempty)
    (hS : IsQuasiKernel (thresholdEdge sigma boundedStableTheta) S)
    (hregular : IsThetaRegularOn sigma boundedStableTheta S)
    {K : Nat} (hK : 0 < K) (L : KList K {c : C // c ∈ S})
    (hp : IsRepresentativeApproxStable
      (restrictProfile sigma S) 11 (1 / 11) (L.toLottery hK))
    (d : ConsistentPseudoMetric sigma)
    (hstrong : IsStronglyConsistentMetric d boundedStableAlpha
      boundedStableTheta) :
    lotterySocialCost d ((includeList L).toLottery hK) ≤
      strongPrunedBound * optimalSocialCost d := by
  obtain ⟨j, hjS, hjcost⟩ :=
    exists_quasiKernel_candidate_cost_le_strongFactor S hS d hstrong
  have hlist := prunedStable_cost_le_candidate
    S hSnonempty hregular hK L hp d j hjS
  calc
    lotterySocialCost d ((includeList L).toLottery hK) ≤
        (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
          candidateSocialCost d j := hlist
    _ ≤ (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        ((1 + 4 * boundedStableAlpha) * optimalSocialCost d) :=
      mul_le_mul_of_nonneg_left hjcost boundedStableFactor_nonneg
    _ = ((3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        (1 + 4 * boundedStableAlpha)) * optimalSocialCost d := by ring
    _ ≤ strongPrunedBound * optimalSocialCost d :=
      mul_le_mul_of_nonneg_right boundedStable_strong_product_le
        (optimalSocialCost_nonneg d)

end

end MetricVoting.Upstream


